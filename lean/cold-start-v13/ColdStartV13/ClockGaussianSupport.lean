import ColdStartV13.ClockSkewCoefficient
import ColdStartV13.ClockAxisEndpoint
import ColdStartV13.ClockCoefficientAssembly

/-! Exact noisy two-block extension of the physical clock matrix
and all its spatial derivatives: any derivative in the spare block
is zero, and non-spare words preserve the native M bound. -/
namespace ColdStartV13.ClockGaussianSupport
open Finset ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.ClockProductRows ColdStartV13.ClockMatrixEndpoint ColdStartV13.ClockMatrixInverse
open ColdStartV13.ClockSkewCoefficient ColdStartV13.ClockCoefficientAssembly
open scoped ContDiff
open private ColdStartV13.ClockCoefficientAssembly.scaled_jet_neg from ColdStartV13.ClockCoefficientAssembly
open private ColdStartV13.GaussianSobolevGrowth.partial_const_mul
  ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth from ColdStartV13.GaussianSobolevGrowth
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "W" => V ι
local notation "X" => V (ι⊕ι)

def projectLeft : X→L[ℝ]W :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι=>ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi (fun i=>PiLp.proj (𝕜:=ℝ) 2 (fun _ : ι⊕ι=>ℝ) (Sum.inl i)))

omit [DecidableEq ι] in
private theorem projectLeft_apply (z : X) (i : ι) :
    projectLeft z i = z (Sum.inl i) := rfl

private theorem projectLeft_inl (i : ι) :
    projectLeft (basisDir (Sum.inl i) : X) = basisDir i := by
  apply PiLp.ext; intro j
  simp [projectLeft_apply,basisDir,EuclideanSpace.single]

private theorem projectLeft_inr (i : ι) :
    projectLeft (basisDir (Sum.inr i) : X) = 0 := by
  apply PiLp.ext; intro j
  simp [projectLeft_apply,basisDir,EuclideanSpace.single]

def inlWords (n : ℕ) : (Fin n→ι) ↪ (Fin n→ι⊕ι) where
  toFun d := Sum.inl ∘ d
  inj' := fun _d _e h=>funext (fun k=>Sum.inl_injective (congrFun h k))

private theorem outside_words {n : ℕ} (d : Fin n→ι⊕ι) (hd : d∉Set.range (inlWords n)) :
    ∃ i j, d i = Sum.inr j := by
  classical
  by_contra h
  have hL (i : Fin n) : ∃ j, d i = Sum.inl j := by
    cases hEq : d i with
    | inl j => exact ⟨j,rfl⟩
    | inr j => exact False.elim (h ⟨i,j,hEq⟩)
  apply hd
  refine ⟨fun i=>Classical.choose (hL i),funext fun i=>?_⟩
  exact (Classical.choose_spec (hL i)).symm

private theorem jet_eq_fderiv_smooth {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) (n : ℕ) (d : Fin n→ι) (f : V ι→ℝ)
    (hf : ContDiff ℝ ∞ f) (x : V ι) :
    jet ρ d f x = ρ^n*iteratedFDeriv ℝ n f x (fun l=>basisDir (d l)) := by
  induction n generalizing x with
  | zero => simp [jet,scaledDerivatives,iteratedFDeriv_zero_apply]
  | succ n ih =>
    unfold jet
    rw [List.ofFn_succ]
    change ρ*partialD (d 0) (jet ρ (Fin.tail d) f) x = _
    rw [funext (ih (Fin.tail d))]
    have hF : ContDiff ℝ 1 (iteratedFDeriv ℝ n f) := hf.iteratedFDeriv_right (m:=1) (by simp)
    let v := fun i : Fin n=>basisDir ((Fin.tail d) i)
    have hv : Differentiable ℝ (fun y=>iteratedFDeriv ℝ n f y v) :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n=>V ι) ℝ v).contDiff.comp hF).differentiable_one
    rw [ColdStartV13.GaussianSobolevGrowth.partial_const_mul (d 0) x (hv x) (ρ^n)]
    unfold partialD
    rw [pow_succ',mul_assoc, (hF.differentiable_one x).iteratedFDeriv_succ_apply_left']
    rfl

private theorem lifted_scalar_jet (ρ : ℝ) (n : ℕ) (d : Fin n→ι⊕ι) (f : W→ℝ)
    (hf : ContDiff ℝ ∞ f) (z : X) :
    jet ρ d (f ∘ projectLeft) z =
      ρ^n*iteratedFDeriv ℝ n f (projectLeft z) (fun l=>projectLeft (basisDir (d l))) := by
  rw [jet_eq_fderiv_smooth ρ n d _ (hf.comp (projectLeft (ι:=ι)).contDiff),
    projectLeft.iteratedFDeriv_comp_right hf z (by simp)]
  rfl

private theorem lifted_jet_inl (ρ : ℝ) (n : ℕ) (d : Fin n→ι) (f : W→ℝ)
    (hf : ContDiff ℝ ∞ f) (z : X) :
    jet ρ (inlWords n d) (f ∘ projectLeft) z=jet ρ d f (projectLeft z) := by
  rw [lifted_scalar_jet ρ n _ _ hf,jet_eq_fderiv_smooth ρ n d f hf]
  congr 2
  funext l
  exact projectLeft_inl (d l)

private theorem lifted_jet_outside (ρ : ℝ) (n : ℕ) (d : Fin n→ι⊕ι)
    (hOut : d∉Set.range (inlWords n)) (f : W→ℝ)
    (hf : ContDiff ℝ ∞ f) (z : X) :
    jet ρ d (f ∘ projectLeft) z=0 := by
  obtain ⟨i,j,hi⟩ := outside_words d hOut
  rw [lifted_scalar_jet ρ n d f hf]
  have hz := (iteratedFDeriv ℝ n f (projectLeft z)).map_coord_zero
    (m:=fun l=>projectLeft (basisDir (d l))) i (by rw [hi,projectLeft_inr])
  rw [hz,mul_zero]

def liftSkew (M : Mat ι) : Mat (ι⊕ι) :=
  fun i j z => skewBlock (fun (_ : Unit) i j=>M i j (projectLeft z)) () i j

omit [DecidableEq ι] in
theorem liftSkew_smooth {M : Mat ι} (hM : Smooth M) : Smooth (liftSkew M) := by
  intro i j
  cases i <;> cases j
  · exact contDiff_const
  · exact (hM _ _).comp (projectLeft (ι:=ι)).contDiff
  · exact ((hM _ _).comp (projectLeft (ι:=ι)).contDiff).neg
  · exact contDiff_const

theorem liftSkew_endpoints (ρ : ℝ) (z : X) (M : Mat ι) (n : ℕ)
    {c : ℝ} (hc : 0≤c) (hMS : Smooth M)
    (hM : Both (jetMatrix ρ (projectLeft z) M n) c) :
    Both (jetMatrix ρ z (liftSkew M) n) c := by
  have hSk := skewBlock_endpoints hc hM
  refine supported_extension (inlWords n) hc ?_ ?_ hSk
  · intro d i j
    cases i <;> cases j
    · change jet ρ _ (fun _ : X=>(0:ℝ)) z=0
      rw [jet_eq_fderiv_smooth ρ n _ _ contDiff_const]
      simp
    · exact lifted_jet_inl ρ n d _ (hMS _ _) z
    · rename_i i j
      let f := M j i
      have hf : ContDiff ℝ ∞ f := hMS j i
      change jet ρ (inlWords n d) (fun z => -f (projectLeft z)) z =
        -jet ρ d f (projectLeft z)
      have hh := congrFun (ColdStartV13.ClockCoefficientAssembly.scaled_jet_neg ρ
        (List.ofFn (inlWords n d)) (f ∘ projectLeft) (hf.comp (projectLeft (ι:=ι)).contDiff)) z
      exact hh.trans (congrArg Neg.neg (lifted_jet_inl ρ n d f hf z))
    · change jet ρ _ (fun _ : X=>(0:ℝ)) z=0
      rw [jet_eq_fderiv_smooth ρ n _ _ contDiff_const]
      simp
  · intro d hd i j
    cases i <;> cases j
    · change jet ρ _ (fun _ : X=>(0:ℝ)) z=0
      rw [jet_eq_fderiv_smooth ρ n _ _ contDiff_const]
      simp
    · exact lifted_jet_outside ρ n d hd _ (hMS _ _) z
    · rename_i i j
      let f := M j i
      have hf : ContDiff ℝ ∞ f := hMS j i
      change jet ρ d (fun z=>-f (projectLeft z)) z=0
      have hh := congrFun (ColdStartV13.ClockCoefficientAssembly.scaled_jet_neg ρ (List.ofFn d) (f ∘ projectLeft)
        (hf.comp (projectLeft (ι:=ι)).contDiff)) z
      change jet ρ d (fun y : X=>-f (projectLeft y)) z = -jet ρ d (f ∘ projectLeft) z at hh
      rw [hh,lifted_jet_outside ρ n d hd f hf,neg_zero]
    · change jet ρ _ (fun _ : X=>(0:ℝ)) z=0
      rw [jet_eq_fderiv_smooth ρ n _ _ contDiff_const]
      simp


private theorem jet_scale {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ c : ℝ) (l : List ι) (f : V ι→ℝ) (hf : ContDiff ℝ ∞ f) :
    scaledDerivatives ρ l (fun y=>c*f y) = fun y=>c*scaledDerivatives ρ l f y := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext y
    simp only [scaledDerivatives,ih]
    have hp := ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth ρ l hf
    rw [ColdStartV13.GaussianSobolevGrowth.partial_const_mul i y (hp.differentiable (by simp) y) c]
    ring

/-- Final scalar normalisation δ/ρ² costs precisely its absolute
value after the actual two-noise skew extension. -/
theorem liftSkew_scaled_endpoint (ρ k : ℝ) (z : X) (M : Mat ι) (n : ℕ)
    {c : ℝ} (hc : 0≤c) (hMS : Smooth M)
    (hM : Both (jetMatrix ρ (projectLeft z) M n) c) :
    Both (jetMatrix ρ z (fun i j y=>k*liftSkew M i j y) n) (|k| * c) := by
  have h := liftSkew_endpoints ρ z M n hc hMS hM
  have he : jetMatrix ρ z (fun i j y=>k*liftSkew M i j y) n =
      fun d i j=> k*jetMatrix ρ z (liftSkew M) n d i j := by
    funext d i j
    exact congrFun (jet_scale ρ k (List.ofFn d) _ (liftSkew_smooth hMS i j)) z
  rw [he]
  exact h.smul k

end
end ColdStartV13.ClockGaussianSupport
#print axioms ColdStartV13.ClockGaussianSupport.liftSkew_endpoints
#print axioms ColdStartV13.ClockGaussianSupport.liftSkew_scaled_endpoint
