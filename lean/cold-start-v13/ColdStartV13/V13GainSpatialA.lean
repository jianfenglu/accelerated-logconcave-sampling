import ColdStartV13.V13ForceOutputRows
import ColdStartV13.V13ForceJetScale
import ColdStartV13.V13GainProductSobolev

/-!
# Exact Gaussian-coordinate derivative of the physical force readout

The unscaled slot is the full joint input of B=DQ. Every other
slot is an actual Gaussian direction, embedded with no rescaling.
-/
namespace ColdStartV13.V13GainSpatialA

open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.V13ForceOutputRows ColdStartV13.V13ForceJetScale
open ColdStartV13.V13GainProductSobolev
open scoped ContDiff

noncomputable section

variable {m z : Type*} [Fintype m] [DecidableEq m] [Fintype z] [DecidableEq z]

/-- Derivative with respect to the entire physical input, evaluated
on the affine slice with actual Gaussian variables. -/
def field (Q : V m→V m) (S : V z→L[ℝ]V m) (x : V m)
    (a r : ℝ) (i p : m) (y : V z) : ℝ :=
  (a*r)⁻¹ * fderiv ℝ Q (x+S y) (basisDir p) i

omit [DecidableEq z] in
theorem field_contDiff (Q : V m→V m) (hQ : ContDiff ℝ ω Q) (S : V z→L[ℝ] V m)
    (x : V m) (a r : ℝ) (i p : m) : ContDiff ℝ ω (field Q S x a r i p) := by
  let P := PiLp.proj (𝕜:=ℝ) 2 (fun _ : m=>ℝ) i
  have hQ' : ContDiff ℝ ω (fderiv ℝ Q) := hQ.fderiv_right (by simp)
  have hR : ContDiff ℝ ω (fun y : V z=>x+S y) := contDiff_const.add S.contDiff
  have h := P.contDiff.comp ((hQ'.comp hR).clm_apply (g:=fun _=>basisDir p) contDiff_const)
  exact contDiff_const.mul h

omit [DecidableEq z] in
set_option maxHeartbeats 750000 in
/-- The arbitrary-order value of the restricted coefficient is
the actual Gaussian-variable derivative of B/(ar). -/
theorem field_jet (Q : V m→V m) (hQ : ContDiff ℝ ω Q) (S : V z→L[ℝ] V m)
    (x : V m) (a r ρ : ℝ) (i p : m) (y : V z) (j : ℕ) (v : Fin j→V z) :
    ρ^j * iteratedFDeriv ℝ j (field Q S x a r i p) y v =
      ((ρ^j/(a*r)) • iteratedFDeriv ℝ (j+1) Q (x+S y))
        (Fin.snoc (fun k=>S (v k)) (basisDir p)) i := by
  let P := (a*r)⁻¹ • PiLp.proj (𝕜:=ℝ) 2 (fun _ : m=>ℝ) i
  let G : V m→V m := fun w=>fderiv ℝ Q w (basisDir p)
  let R : V m→ℝ := fun w=>P (G (x+w))
  have hQ' : ContDiff ℝ ω (fderiv ℝ Q) := hQ.fderiv_right (by simp)
  have hG : ContDiff ℝ ω G := hQ'.clm_apply contDiff_const
  have hR : ContDiff ℝ ω R := P.contDiff.comp (hG.comp (contDiff_const.add contDiff_id))
  have he : field Q S x a r i p=R ∘ S := rfl
  rw [he,S.iteratedFDeriv_comp_right hR y (by simp)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change ρ^j * iteratedFDeriv ℝ j (fun w=>(P ∘ G) (x+w)) (S y) (fun k=>S (v k)) = _
  rw [iteratedFDeriv_comp_add_left,
    P.iteratedFDeriv_comp_left hG.contDiffAt (by simp)]
  change ρ^j * P (iteratedFDeriv ℝ j G (x+S y) (fun k=>S (v k))) = _
  have hJ : iteratedFDeriv ℝ j G (x+S y) (fun k=>S (v k)) =
      iteratedFDeriv ℝ (j+1) Q (x+S y) (Fin.snoc (fun k=>S (v k)) (basisDir p)) := by
    rw [iteratedFDeriv_succ_apply_right,Fin.init_snoc,Fin.snoc_last]
    exact iteratedFDeriv_clm_apply_const_apply hQ' (by simp)
  rw [hJ]
  simp [P,div_eq_mul_inv,mul_assoc]

/-- A test on any smaller set of Gaussian indices is an injective
restriction, including the unreduced full input of B in the last slot. -/
def words (e : z ↪ m) (j : ℕ) : ((Fin j→z)×m) ↪ (Fin (j+1)→m) where
  toFun q := Fin.snoc (e ∘ q.1) q.2
  inj' := by
    intro q w H
    apply Prod.ext
    · funext k
      exact e.injective (by simpa using congrFun H k.castSucc)
    · simpa using congrFun H (Fin.last j)

set_option maxHeartbeats 750000 in
/-- All rows of the actual field from the source force-Q jet
certificate have the single L^36 squared-energy cap for j≤2.
No restriction is imposed on how the ambient coordinates depend
on the schedule; all quantities are evaluated at the same x+Sy. -/
theorem field_jet_row_cap (Q : V m→V m) (hQ : ContDiff ℝ ω Q)
    (e : z ↪ m) (S : V z→L[ℝ] V m) (hS : ∀ k,S (basisDir k)=basisDir (e k))
    (x : V m) (y : V z) {a r ρ L : ℝ}
    (ha : 0<a) (hr : 0<r) (hρ : 0<ρ) (hL : 2≤L) {j : ℕ} (hj : j≤2)
    (hs : allSplits (coeffTensor (jet Q (x+S y) (j+1))) (a*(32*r)^(j+1)*(r*ρ)/(r*ρ)^(j+1)))
    (ht : allTests (coeffTensor (jet Q (x+S y) (j+1))) (fun _ w=>Real.sqrt (energy w))
      (a*(32*r)^(j+1)*(r*ρ)/(r*ρ)^(j+1)))
    (i : m) {J : Type*} [Fintype J] (E : J ↪ (Fin j→z)×m) :
    energy (fun q=>ρ^j * iteratedFDeriv ℝ j (field Q S x a r i (E q).2) y
      (fun k=>basisDir ((E q).1 k)))≤(L^18)^2 := by
  let T := (ρ^j/(a*r)) • iteratedFDeriv ℝ (j+1) Q (x+S y)
  let K := (32:ℝ)^(j+1)*((j+1).factorial:ℝ)
  have h := force_jet_sobolev_scale Q (x+S y) ha hr hρ j hs ht
  have hB := output_row_restrict_le T h.2 i (E.trans (words e j))
  have he : (fun q=>ρ^j * iteratedFDeriv ℝ j (field Q S x a r i (E q).2) y
      (fun k=>basisDir ((E q).1 k))) =
      fun q=>T (fun k=>basisDir ((E.trans (words e j)) q k)) i := by
    funext q
    rw [field_jet Q hQ S x a r ρ i _ y j]
    show T (Fin.snoc (fun k=>S (basisDir ((E q).1 k))) (basisDir (E q).2)) i=_
    apply congrArg (fun v=>T v i)
    funext k
    change Fin.snoc (α:=fun _=>V m) (fun l=>S (basisDir ((E q).1 l))) (basisDir (E q).2) k =
      basisDir (Fin.snoc (α:=fun _=>m) (e ∘ (E q).1) (E q).2 k)
    refine Fin.lastCases ?_ (fun l=>?_) k
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc,Function.comp_apply,hS]
  rw [he]
  exact hB.trans (pow_le_pow_left₀ (show 0≤K by dsimp [K]; positivity)
    (first_three_scaled_coefficients_le hL hj) 2)

private theorem firstD_eq (f : V z→ℝ) (ρ : ℝ) (k : z) (y : V z) :
    D ρ k f y = ρ^1 * iteratedFDeriv ℝ 1 f y (fun _=>basisDir k) := by
  rw [pow_one,iteratedFDeriv_one_apply]
  rfl

private theorem secondD_eq (f : V z→ℝ) (hf : ContDiff ℝ ω f)
    (ρ : ℝ) (k l : z) (y : V z) :
    D ρ l (D ρ k f) y = ρ^2 * iteratedFDeriv ℝ 2 f y
      (Fin.snoc (fun _ : Fin 1=>basisDir l) (basisDir k)) := by
  let H := fun u=>fderiv ℝ f u (basisDir k)
  have hf' : ContDiff ℝ ω (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hh : ContDiff ℝ ω H := hf'.clm_apply contDiff_const
  change ρ * fderiv ℝ (fun u=>ρ*H u) y (basisDir l) = _
  rw [fderiv_const_mul (hh.differentiable (by simp) y),iteratedFDeriv_succ_apply_right,
    Fin.init_snoc,Fin.snoc_last,← iteratedFDeriv_clm_apply_const_apply hf' (by simp),
    iteratedFDeriv_one_apply,pow_two]
  simp [H,mul_assoc]

set_option maxHeartbeats 1050000 in
/-- Exactly the three A-row energy premises consumed by the checked
first gain-product estimate. The source input is the true scheduled
force coefficient bound, not an independent A-field certificate. -/
theorem gain_spatial_A_row_caps (Q : V m→V m) (hQ : ContDiff ℝ ω Q)
    (e : z ↪ m) (S : V z→L[ℝ] V m) (hS : ∀ k,S (basisDir k)=basisDir (e k))
    (x : V m) {a r ρ L : ℝ} (ha : 0<a) (hr : 0<r) (hρ : 0<ρ) (hL : 2≤L)
    (h : ∀ y (j : ℕ), let c := a*(32*r)^(j+1)*(r*ρ)/(r*ρ)^(j+1)
      allSplits (coeffTensor (jet Q (x+S y) (j+1))) c ∧
      allTests (coeffTensor (jet Q (x+S y) (j+1))) (fun _ w=>Real.sqrt (energy w)) c)
    (i : m) (y : V z) :
    energy (fun p=>field Q S x a r i p y)≤(L^18)^2 ∧
    energy (fun q : m×z=>D ρ q.2 (field Q S x a r i q.1) y)≤(L^18)^2 ∧
    energy (fun q : m×(z×z)=>D ρ q.2.2 (D ρ q.2.1 (field Q S x a r i q.1)) y)≤(L^18)^2 := by
  let e₀ : m ↪ (Fin 0→z)×m := ⟨fun p=>(Fin.elim0,p),fun _ _ h=>congrArg Prod.snd h⟩
  let e₁ : m×z ↪ (Fin 1→z)×m :=
    ⟨fun q=>(fun _=>q.2,q.1),fun _ _ h=>Prod.ext
      (congrArg Prod.snd h) (congrFun (congrArg Prod.fst h) 0)⟩
  let e₂ : m×(z×z) ↪ (Fin 2→z)×m :=
    { toFun := fun q=>(Fin.snoc (fun _ : Fin 1=>q.2.2) q.2.1,q.1)
      inj' := by
        intro q w h
        apply Prod.ext (congrArg Prod.snd h)
        apply Prod.ext
        · have hh := congrFun (congrArg Prod.fst h) (Fin.last 1)
          change Fin.snoc (α:=fun _=>z) (fun _ : Fin 1=>q.2.2) q.2.1 (Fin.last 1) =
            Fin.snoc (α:=fun _=>z) (fun _ : Fin 1=>w.2.2) w.2.1 (Fin.last 1) at hh
          simpa only [Fin.snoc_last] using hh
        · have hh := congrFun (congrArg Prod.fst h) (0 : Fin 1).castSucc
          change Fin.snoc (α:=fun _=>z) (fun _ : Fin 1=>q.2.2) q.2.1 (0 : Fin 1).castSucc =
            Fin.snoc (α:=fun _=>z) (fun _ : Fin 1=>w.2.2) w.2.1 (0 : Fin 1).castSucc at hh
          simpa only [Fin.snoc_castSucc] using hh }
  have H₀ := field_jet_row_cap Q hQ e S hS x y ha hr hρ hL (j:=0) (by decide)
    (h y 0).1 (h y 0).2 i e₀
  have H₁ := field_jet_row_cap Q hQ e S hS x y ha hr hρ hL (j:=1) (by decide)
    (h y 1).1 (h y 1).2 i e₁
  have H₂ := field_jet_row_cap Q hQ e S hS x y ha hr hρ hL (j:=2) (by decide)
    (h y 2).1 (h y 2).2 i e₂
  refine ⟨?_,?_,?_⟩
  · simp only [iteratedFDeriv_zero_apply,pow_zero,one_mul] at H₀
    exact H₀
  · simp_rw [firstD_eq]
    exact H₁
  · simp_rw [secondD_eq _ (field_contDiff Q hQ S x a r i _)]
    have he (u v : z) : (fun k : Fin 2=>basisDir (Fin.snoc (α:=fun _=>z) (fun _ : Fin 1=>v) u k)) =
        (Fin.snoc (fun _ : Fin 1=>basisDir v) (basisDir u) : Fin 2→V z) := by
      funext k
      refine Fin.lastCases ?_ (fun j=>?_) k
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]
    change energy (fun q : m×(z×z)=>ρ^2 * iteratedFDeriv ℝ 2
      (field Q S x a r i q.1) y (fun k=>basisDir (Fin.snoc (α:=fun _=>z) (fun _ : Fin 1=>q.2.2) q.2.1 k)))≤_ at H₂
    simpa only [he] using H₂


end
end ColdStartV13.V13GainSpatialA
