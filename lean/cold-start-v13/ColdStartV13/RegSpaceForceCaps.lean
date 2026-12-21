import ColdStartV13.RegSpaceForceIdentity
import ColdStartV13.ImplicitRowPhysicalScale

/-!
# Exact primitive force split and tested caps used by finite rows
-/

namespace ColdStartV13.RegSpaceForceCaps

open Finset MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.CumulantMajorant ColdStartV13.ForceCumulantPullback ColdStartV13.ForceTestedFrechet
open ColdStartV13.RegSpaceSplitLabels ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowPhysicalScale
open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open private ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm from ColdStartV13.ImplicitRowTestedSlots
open scoped ContDiff

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Canonical force split left side starts with the physical force
output. The remaining left slots and all right slots are derivative
inputs. -/
def canonicalLabels (m n : ℕ) :
    Fin (m+1) ⊕ Fin (n+1) ≃ PUnit.{1} ⊕ Fin (m+n+1) :=
  let L : Fin (m+1) ≃ PUnit.{1}⊕Fin m :=
    (finSuccEquiv m).trans ((Equiv.optionEquivSumPUnit _).trans (Equiv.sumComm _ _))
  (Equiv.sumCongr L (Equiv.refl _)).trans ((Equiv.sumAssoc _ _ _).trans
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv))

@[simp] theorem canonicalLabels_force (m n : ℕ) :
    canonicalLabels m n (.inl 0) = .inl PUnit.unit := by simp [canonicalLabels]

@[simp] theorem canonicalLabels_left (m n : ℕ) (j : Fin m) :
    canonicalLabels m n (.inl j.succ) = .inr (Fin.castAdd (n+1) j) := by
  simp [canonicalLabels]

@[simp] theorem canonicalLabels_right (m n : ℕ) (j : Fin (n+1)) :
    canonicalLabels m n (.inr j) = .inr (Fin.natAdd m j) := by
  simp [canonicalLabels]

/-- Canonically labelled primitive force split of the normalized
vector jet is the original physical force matrix divided by the
factorial, with no other rescaling. -/
theorem canonical_force_split (F : V ι→ℝ) {a : NNReal} (ha : 0<a)
    (hF : ContDiff ℝ 1 F) (hL : LipschitzWith a (fderiv ℝ F))
    (hZ : Integrable (fun z=>Real.exp (-F z)) volume) {r : ℝ} (hr : 0<r)
    (y : V ι) (m n : ℕ) :
    labelledSplit (canonicalLabels m n) (coeffTensor (jet (posteriorForce F r) y (m+n+1))) =
      fun u v=>((m+n+1).factorial:ℝ)⁻¹*physicalForceSplit (gibbs F) r F y m n u v := by
  funext u v
  unfold labelledSplit
  let e := canonicalLabels m n
  let w := Sum.elim u v ∘ e.symm
  have hO : w (.inl PUnit.unit)=u 0 := by
    dsimp [w]
    rw [show e.symm (.inl PUnit.unit)=.inl 0 from e.symm_apply_eq.mpr (by simp [e])]
    rfl
  have hL' (j : Fin m) : w (.inr (Fin.castAdd (n+1) j))=u j.succ := by
    dsimp [w]
    rw [show e.symm (.inr (Fin.castAdd (n+1) j))=.inl j.succ from e.symm_apply_eq.mpr (by simp [e])]
    rfl
  have hR (j : Fin (n+1)) : w (.inr (Fin.natAdd m j))=v j := by
    dsimp [w]
    rw [show e.symm (.inr (Fin.natAdd m j))=.inr j from e.symm_apply_eq.mpr (by simp [e])]
    rfl
  change coeffTensor (jet (posteriorForce F r) y (m+n+1)) w = _
  rw [posteriorForce_coeffTensor F ha hF hL hZ hr,hO]
  unfold testedPhysicalTensor physicalForceSplit
  congr 2
  funext j
  refine Fin.addCases (m:=m) (n:=n+1) (fun i=>?_) (fun i=>?_) j <;> simp [hL',hR]

private theorem splitBound_nonneg_scale {I J : Type*} [Fintype I] [Fintype J]
    {M : I→J→ℝ} {c u : ℝ} (hu : 0≤u) (h : splitBound M c) :
    splitBound (fun i j=>u*M i j) (u*c) := by
  intro x y
  have hS (i : I) : action (fun i j=>u*M i j) y i = u*action M y i := by
    unfold action
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [hS,mul_comm (x _),mul_assoc,← mul_sum,abs_mul,abs_of_nonneg hu]
  have hx : (∑ i,action M y i*x i)=∑ i,x i*action M y i := sum_congr rfl (fun _ _=>mul_comm _ _)
  rw [hx]
  exact (mul_le_mul_of_nonneg_left (h x y) hu).trans_eq (by ring)

/-- Primitive Euclidean force jet satisfies every split in the exact
row-coordinate tensor representation. -/
theorem posteriorForce_allSplits (F : V ι→ℝ) {a : NNReal} (ha : 0<a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ Set.univ F)
    (hL : LipschitzWith a (fderiv ℝ F)) (hZ : Integrable (fun z=>Real.exp (-F z)) volume)
    {r : ℝ} (hr : 0<r) (y : V ι) (k : ℕ) :
    allSplits (coeffTensor (jet (posteriorForce F r) y k)) ((a:ℝ)*(2:ℝ)^k*r/r^k) := by
  apply allSplits_of_labelledSizes _ (posteriorForce_coeffSymmetric F ha hF hL hZ hr y k)
  intro m n h
  have h' : k=m+n+1 := by
    simp only [Fintype.card_sum,Fintype.card_punit,Fintype.card_fin] at h
    omega
  subst k
  refine ⟨canonicalLabels m n,?_⟩
  rw [canonical_force_split F ha hF hL hZ hr]
  have hS := splitBound_nonneg_scale (u:=((m+n+1).factorial:ℝ)⁻¹) (by positivity)
    (v13_regSpace_split F ha hF hcv hL hZ hr y m n)
  convert hS using 1
  have hn : 0<((m+n+1).factorial:ℝ) := by positivity
  field_simp

/-- Relabel physical derivative input axes after the distinguished
force output has been tested. -/
def inputLabels (n : ℕ) : Fin n ≃ {s : PUnit.{1}⊕Fin n // s≠.inl PUnit.unit} where
  toFun j := ⟨.inr j,Sum.inr_ne_inl⟩
  invFun
    | ⟨.inl u,h⟩ => by cases u; exact False.elim (h rfl)
    | ⟨.inr j,_⟩ => j
  left_inv _ := rfl
  right_inv x := by obtain ⟨s,h⟩ := x; cases s with
    | inl u => cases u; exact False.elim (h rfl)
    | inr j => rfl

/-- Exact tested Hilbert--Schmidt norm on the ambient force output
slot, expressed with the physical test vector. -/
theorem posteriorForce_tested_output_norm (F : V ι→ℝ) {a : NNReal} (ha : 0<a)
    (hF : ContDiff ℝ 1 F) (hL : LipschitzWith a (fderiv ℝ F))
    (hZ : Integrable (fun z=>Real.exp (-F z)) volume) {r : ℝ} (hr : 0<r)
    (y : V ι) (n : ℕ) (w : ι→ℝ) :
    hsNorm (testAt (coeffTensor (jet (posteriorForce F r) y n)) (.inl PUnit.unit) w) =
      (n.factorial:ℝ)⁻¹*Real.sqrt (energy (testedPhysicalTensor (gibbs F) r F y (WithLp.toLp 2 w) n)) := by
  classical
  let T := coeffTensor (jet (posteriorForce F r) y n)
  let E := Equiv.arrowCongr (inputLabels n) (Equiv.refl ι)
  let W : V ι := WithLp.toLp 2 w
  let c : ℝ := (n.factorial:ℝ)⁻¹
  have he : testAt T (.inl PUnit.unit) w ∘ E =
      fun z=>c*testedPhysicalTensor (gibbs F) r F y W n z := by
    funext z
    let v := fun k=>basisDir (z k)
    have htest := posteriorForce_jet_test F ha hF hL hZ hr y W n v
    have hV (k : Fin n) : E z ⟨.inr k,Sum.inr_ne_inl⟩=z k := rfl
    unfold testAt T coeffTensor
    change (∑ i,w i*_) = _
    simp only [dite_eq_right Sum.inr_ne_inl,hV]
    change (∑ i,w i*jet (posteriorForce F r) y n v i)=_
    exact (by
      simpa only [PiLp.inner_apply,Real.inner_apply,W,WithLp.ofLp_toLp,mul_comm,
        testedPhysicalTensor,c,v] using htest)
  change hsNorm (testAt T (.inl PUnit.unit) w)=_
  rw [hsNorm,ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm,← energy_reindex E,he]
  simp only [energy,mul_pow,← mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq (by dsimp [c]; positivity)]

/-- Primitive exact tested force cap used by the physical row
interface, with the actual quadratic H_r/a and any tested slot. -/
theorem v13_posteriorForce_allTests {U : V ι→ℝ} {κ : ℝ} {a : NNReal} {r : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hd : Differentiable ℝ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x) (y : V ι) {n : ℕ} (hn : 0<n) :
    let F := scaledPotential U a
    allTests (coeffTensor (jet (posteriorForce F r) y n))
      (fun _ w=>Real.sqrt (V13PosteriorForce.observationHessian F r y (WithLp.toLp 2 w)/(a:ℝ)))
      ((a:ℝ)*(2:ℝ)^n*r/r^n) := by
  intro F s w
  have ha' : (0:ℝ)<a := ha
  have hLF := ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz hd a hLip
  have hdF : Differentiable ℝ F :=
    hd.comp (show Differentiable ℝ (fun x : V ι=>Real.sqrt (a:ℝ)•x) by fun_prop)
  have hF : ContDiff ℝ 1 F := contDiff_one_iff_fderiv.mpr ⟨hdF,hLF.continuous⟩
  have hZ := scaled_integrable ha' (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk))
    hsc hd.continuous x₀ hmode)
  rw [tested_out_eq _ (posteriorForce_coeffSymmetric F ha hF hLF hZ hr y n) (.inl PUnit.unit)]
  have hN := posteriorForce_tested_output_norm F ha hF hLF hZ hr y n w
  unfold hsNorm at hN ⊢
  rw [hN]
  let W : V ι := WithLp.toLp 2 w
  have ht := v13_regSpace_all_tested_slots hk ha hr hsc hd hLip x₀ hmode y W hn (Fin.last n)
  dsimp only at ht
  rw [testedRegSpaceTensor_eq_output F ha hF hLF hZ hr] at ht
  have haS : 0<Real.sqrt (a:ℝ) := Real.sqrt_pos.mpr ha'
  let H := V13PosteriorForce.observationHessian F r y W
  have hp : Real.sqrt (energy (testedPhysicalTensor (gibbs F) r F y W n)) ≤
      ((2:ℝ)^n*(n.factorial:ℝ)*(a:ℝ)*r/r^n)*Real.sqrt H/Real.sqrt (a:ℝ) :=
    (le_div_iff₀ haS).mpr (by simpa only [mul_comm (Real.sqrt (a:ℝ))] using ht)
  change (n.factorial:ℝ)⁻¹*Real.sqrt (energy (testedPhysicalTensor (gibbs F) r F y W n)) ≤
    ((a:ℝ)*(2:ℝ)^n*r/r^n)*Real.sqrt (H/(a:ℝ))
  refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq ?_
  rw [Real.sqrt_div' _ ha'.le]
  have hfac : 0<(n.factorial:ℝ) := by positivity
  field_simp

end
end ColdStartV13.RegSpaceForceCaps
