import ColdStartV13.GainCenterField
import ColdStartV13.GainVariationAlgebra

/-! The projected variational equations in the initial observation and
in the external Gaussian center. -/

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped NNReal Topology

namespace ColdStartV13.GainCenterVariation

noncomputable section

section Blocks

variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace
private local instance : NormedAddCommGroup ((X×W)→L[ℝ](X×W)) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ ((X×W)→L[ℝ](X×W)) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup ((X×W)→L[ℝ]W) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ ((X×W)→L[ℝ]W) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup ((X×W)→L[ℝ]X) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ ((X×W)→L[ℝ]X) := ContinuousLinearMap.toNormedSpace

def spaceBlock (J : (X×W)→L[ℝ](X×W)) : W→L[ℝ]W :=
  (ContinuousLinearMap.snd ℝ X W).comp (J.comp (ContinuousLinearMap.inr ℝ X W))

def centerBlock (J : (X×W)→L[ℝ](X×W)) : X→L[ℝ]W :=
  (ContinuousLinearMap.snd ℝ X W).comp (J.comp (ContinuousLinearMap.inl ℝ X W))

theorem projected_variation_blocks {a b : ℝ} (hab : a ≤ b)
    (D J : ℝ → (X×W)→L[ℝ](X×W)) (A : ℝ → W→L[ℝ]W) (H : ℝ → X→L[ℝ]W)
    (hD : ∀ t ∈ Icc a b, ∀ p, D t p = (0,H t p.1+A t p.2))
    (hJ₀ : J a = ContinuousLinearMap.id ℝ (X×W))
    (hJ : ∀ t ∈ Icc a b, HasDerivWithinAt J ((D t).comp (J t)) (Icc a b) t) :
    spaceBlock (J a) = ContinuousLinearMap.id ℝ W ∧ centerBlock (J a) = 0 ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt (fun s => spaceBlock (J s))
        ((A t).comp (spaceBlock (J t))) (Icc a b) t) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => centerBlock (J s))
        ((A t).comp (centerBlock (J t))+H t) (Icc a b) t := by
  let P := ContinuousLinearMap.fst ℝ X W
  let Q := ContinuousLinearMap.snd ℝ X W
  let i := ContinuousLinearMap.inl ℝ X W
  let j := ContinuousLinearMap.inr ℝ X W
  have hP₀ (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun s => P.comp (J s)) 0 (Icc a b) t := by
    refine ((hasDerivWithinAt_const t (Icc a b) P).clm_comp (hJ t ht)).congr_deriv ?_
    apply ContinuousLinearMap.ext
    intro p
    simp [P,hD t ht]
  have hFront (t : ℝ) (ht : t ∈ Icc a b) (p : X×W) : (J t p).1 = p.1 := by
    have hv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hP₀
      (fun _ _ => by simp : ∀ t ∈ Icc a b, ‖(0:(X×W)→L[ℝ]X)‖ ≤ (0:ℝ))
      (convex_Icc a b) (left_mem_Icc.mpr hab) ht
    simp only [zero_mul,norm_le_zero_iff,sub_eq_zero,hJ₀,ContinuousLinearMap.comp_id] at hv
    exact congrFun (congrArg DFunLike.coe hv) p
  refine ⟨?_,?_,?_,?_⟩
  · rw [hJ₀]
    ext w
    simp [spaceBlock]
  · rw [hJ₀]
    ext x
    simp [centerBlock]
  · intro t ht
    have h1 := (hJ t ht).clm_comp (hasDerivWithinAt_const t (Icc a b) j)
    have h2 := (hasDerivWithinAt_const t (Icc a b) Q).clm_comp h1
    refine h2.congr_deriv ?_
    ext w
    simp [spaceBlock,Q,j,hD t ht,hFront t ht]
  · intro t ht
    have h1 := (hJ t ht).clm_comp (hasDerivWithinAt_const t (Icc a b) i)
    have h2 := (hasDerivWithinAt_const t (Icc a b) Q).clm_comp h1
    refine h2.congr_deriv ?_
    ext x
    simp [centerBlock,Q,i,hD t ht,hFront t ht,add_comm]

end Blocks

section Actual

open ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.GainPath ColdStartV13.GainFlow ColdStartV13.GainFieldLipschitz
open ColdStartV13.ObservationDerivatives ColdStartV13.ForceMixing ColdStartV13.ForceContinuity
open ColdStartV13.GainCenterField ColdStartV13.GainVariationAlgebra
open ColdStartV13.PosteriorHessianContinuity ColdStartV13.CurvatureBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace
private local instance : NormedAddCommGroup ((E×E)→L[ℝ](E×E)) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ ((E×E)→L[ℝ](E×E)) := ContinuousLinearMap.toNormedSpace

set_option maxHeartbeats 800000 in
/-- The actual gain flow's external-center and starting-observation
derivatives. For the manuscript notation J = (D_Z Y)^(-1), M = -J D_x Y,
this proves dM/dt = -J × (center derivative of the velocity); the latter
center derivative is -r dg H from the definition of centerJacobian. -/
theorem v13_gain_center_variation {U : E → ℝ} {κ a r : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (G : ℝ→Gain) (hG : ContDiff ℝ 1 G)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hg : ∀ t ∈ Icc t₀ t₁, G t ∈ disk)
    (x : E) (z : E×E) :
    let F := scaledPotential U a
    let μ := gibbs F
    let v := actualVelocity μ F r
    ∃ Y : State E → ℝ → E×E, ∃ B J : ℝ → (E×E) →L[ℝ] (E×E), ∃ C : ℝ → E→L[ℝ](E×E),
      (∀ p, Y p t₀ = p.2 ∧ ∀ t ∈ Icc t₀ t₁,
        HasDerivWithinAt (Y p) (v p.1 G t (Y p t)) (Icc t₀ t₁) t) ∧
      (∀ t ∈ Icc t₀ t₁,
        HasFDerivAt (fun u => Y (x,u) t) (B t) z ∧
        HasFDerivAt (fun u => Y (u,z) t) (C t) x ∧
        (J t).comp (B t) = ContinuousLinearMap.id ℝ (E×E) ∧
        HasDerivWithinAt (fun s => -((J s).comp (C s)))
          (-((J t).comp (centerJacobian μ r (G t) (deriv G t) (x,Y (x,z) t)))) (Icc t₀ t₁) t) := by
  intro F μ v
  obtain ⟨P,L,hP,hL₀,hL,hLD⟩ := v13_lifted_flow_variation hk ha hr hr1 hU hsc hLip x₀ hmode G hG ht hg
  let Y := fun p : State E => fun t => (P p t).2
  have hpf (p : State E) (t : ℝ) (ht' : t ∈ Icc t₀ t₁) : (P p t).1 = p.1 := by
    have hF (s : ℝ) (hs : s ∈ Icc t₀ t₁) :
        HasDerivWithinAt (fun u => (P p u).1) (0:E) (Icc t₀ t₁) s :=
      (ContinuousLinearMap.fst ℝ E (E×E)).hasFDerivAt.comp_hasDerivWithinAt s ((hP p).2 s hs)
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hF
      (fun _ _ => by simp : ∀ s ∈ Icc t₀ t₁, ‖(0:E)‖ ≤ (0:ℝ))
      (convex_Icc t₀ t₁) (left_mem_Icc.mpr ht.le) ht'
    simp only [zero_mul,norm_le_zero_iff,sub_eq_zero,(hP p).1] at h
    exact h
  have hY (p : State E) : Y p t₀ = p.2 ∧ ∀ t ∈ Icc t₀ t₁,
      HasDerivWithinAt (Y p) (v p.1 G t (Y p t)) (Icc t₀ t₁) t := by
    refine ⟨congrArg Prod.snd (hP p).1,fun t ht' => ?_⟩
    have h := (ContinuousLinearMap.snd ℝ E (E×E)).hasFDerivAt.comp_hasDerivWithinAt t ((hP p).2 t ht')
    exact h.congr_deriv (by change actualVelocity μ F r (P p t).1 G t (P p t).2 = _; rw [hpf p t ht'])
  let D := fun t => liftedJacobian μ r (G t) (deriv G t) (P (x,z) t)
  let H := fun t => centerJacobian μ r (G t) (deriv G t) (P (x,z) t)
  let A := fun t => (H t).comp (centerLinear (E:=E) r (G t))
  have hD (t : ℝ) (_ : t ∈ Icc t₀ t₁) (p : State E) :
      D t p = (0,H t p.1+A t p.2) := by
    change (0,H t (liftedCenter r (G t) p)) = _
    simp [A,liftedCenter,map_add]
  let B := fun t => spaceBlock (L (x,z) t)
  let C := fun t => centerBlock (L (x,z) t)
  obtain ⟨hB₀,_,hB,hC⟩ := projected_variation_blocks ht.le D (L (x,z)) A H hD
    (hL₀ (x,z)) (hL (x,z))
  have hk' : 0 < κ := zero_lt_one.trans_le hk
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr hk') hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  have hAc : ContinuousOn A (Icc t₀ t₁) := by
    let q := fun t => (t,P (x,z) t)
    have hq : ContinuousOn q (Icc t₀ t₁) := continuous_id.continuousOn.prodMk
      (fun t ht' => ((hP (x,z)).2 t ht').continuousWithinAt)
    have hDc : ContinuousOn D (Icc t₀ t₁) := by
      intro t ht'
      have hh := liftedJacobian_continuousAt μ hr G hG (q t) (hg t ht')
      exact hh.comp_continuousWithinAt (hq t ht')
    let Q := ContinuousLinearMap.snd ℝ E (E×E)
    let I := ContinuousLinearMap.inr ℝ E (E×E)
    have hEq (t : ℝ) (ht' : t ∈ Icc t₀ t₁) : A t = Q.comp ((D t).comp I) := by
      apply ContinuousLinearMap.ext
      intro w
      change A t w = (D t ((0:E),w)).2
      rw [hD t ht']
      simp
    have hh : ContinuousOn (fun t => Q.comp ((D t).comp I)) (Icc t₀ t₁) :=
      continuousOn_const.clm_comp (hDc.clm_comp continuousOn_const)
    exact hh.congr hEq
  have hne : (Icc t₀ t₁).Nonempty := ⟨t₀,left_mem_Icc.mpr ht.le⟩
  obtain ⟨tm,_,hm⟩ := isCompact_Icc.exists_isMaxOn hne hAc.nnnorm
  have hM (t : ℝ) (ht' : t ∈ Icc t₀ t₁) : ‖A t‖ ≤ ‖A tm‖₊ := by
    exact_mod_cast hm ht'
  obtain ⟨J,_,hJ,hInv⟩ := inverse_variation_ode ht A B ‖A tm‖₊ hAc hM hB₀ hB
  refine ⟨Y,B,J,C,hY,fun t ht' => ?_⟩
  have hZD : HasFDerivAt (fun u => Y (x,u) t) (B t) z :=
    (ContinuousLinearMap.snd ℝ E (E×E)).hasFDerivAt.comp z
      ((hLD t ht' (x,z)).comp z (hasFDerivAt_prodMk_right x z))
  have hXD : HasFDerivAt (fun u => Y (u,z) t) (C t) x := by
    let j : E → State E := fun u => (u,z)
    have hj : HasFDerivAt j (ContinuousLinearMap.inl ℝ E (E×E)) x :=
      hasFDerivAt_prodMk_left x z
    have hp : HasFDerivAt (fun p => P p t) (L (x,z) t) (j x) := hLD t ht' (x,z)
    exact (ContinuousLinearMap.snd ℝ E (E×E)).hasFDerivAt.comp x (hp.comp x hj)
  have hM' := center_variation_neg_inverse_product A J C H hJ hC t ht'
  have he : P (x,z) t = (x,Y (x,z) t) := Prod.ext (hpf (x,z) t ht') rfl
  exact ⟨hZD,hXD,hInv t ht',by simpa only [H,he] using hM'⟩

end Actual

end
end ColdStartV13.GainCenterVariation
