import ColdStartV13.V13GainCFirstCalculus
import ColdStartV13.ImplicitRowTaylor
import ColdStartV13.ImplicitRowStars

/-!
# Exact source bridge from a second force jet to the first C geometry

The wrapped force Hessian's two distinguished Hilbert cuts are
read directly from the real source second tensor. Precomposition
in the derivative slot is proved by an identity Kronecker factor,
not by a coordinate-by-coordinate comparison.
-/
namespace ColdStartV13.V13GainCFirstSource

open Finset ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowContractions ColdStartV13.ImplicitRowTensorSlots
open ColdStartV13.ImplicitRowTestedSlots ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowStars ColdStartV13.ImplicitRowLinearSplit
open ColdStartV13.V13GainCFirstTensor ColdStartV13.V13GainCFirstCalculus
open private ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm from ColdStartV13.ImplicitRowTestedSlots
open private ColdStartV13.ImplicitRowStarCML.basisDir_sum from ColdStartV13.ImplicitRowStarCML

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def sourceCoeff (T : RankThree I) : Tensor (PUnit.{1}⊕Fin 2) I :=
  fun q=>T (q (.inl PUnit.unit)) (q (.inr 1)) (q (.inr 0))

omit [DecidableEq I] in
private theorem outputSplit_of_allTests {T : RankThree I} {c : ℝ}
    (h : allTests (sourceCoeff T) (fun _ w=>Real.sqrt (energy w)) c) :
    splitBound (outputSplit T) c := by
  classical
  intro u v
  let s : PUnit.{1}⊕Fin 2 := .inl PUnit.unit
  let rest := {i : PUnit.{1}⊕Fin 2 // i≠s}
  let E : (I×I) ↪ (rest→I) :=
    { toFun := fun q i=>
        match i with
        | ⟨.inl t,h⟩ => False.elim (h (by cases t; rfl))
        | ⟨.inr k,_⟩ => (finTwoArrowEquiv I).symm q k
      inj' := by
        intro q w h
        apply (finTwoArrowEquiv I).symm.injective
        funext k
        exact congrFun h ⟨.inr k,Sum.inr_ne_inl⟩ }
  let _ : Fintype rest := Fintype.ofFinite _
  let M : (rest→I)→ℝ := testAt (sourceCoeff T) s u
  let g := M ∘ E
  have hg (q : I×I) : g q = ∑ i,u i*T i q.2 q.1 := by
    unfold g Function.comp M testAt sourceCoeff
    apply sum_congr rfl
    intro i _
    congr 1
    simp only [dite_eq_left (show (Sum.inl PUnit.unit : PUnit.{1}⊕Fin 2)=s from rfl),
      dite_eq_right (show (Sum.inr (1:Fin 2) : PUnit.{1}⊕Fin 2)≠s from Sum.inr_ne_inl),
      dite_eq_right (show (Sum.inr (0:Fin 2) : PUnit.{1}⊕Fin 2)≠s from Sum.inr_ne_inl)]
    rfl
  have ht : Real.sqrt (energy M) ≤ c*Real.sqrt (energy u) := by
    simpa only [M,hsNorm,ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm] using h s u
  have hr : energy g≤energy M := by
    calc
      _ = ∑ q ∈ (univ : Finset (I×I)).image E,(M q)^2 := by
        unfold energy
        rw [sum_image E.injective.injOn]
        rfl
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>sq_nonneg _)
  have he : (∑ i,u i*action (outputSplit T) v i) = ∑ q,g q*v q := by
    simp only [hg,action,outputSplit,mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro i _
    ring
  rw [he]
  have hc := Real.sqrt_le_sqrt
    (sum_mul_sq_le_sq_mul_sq (univ : Finset (I×I)) g v)
  change Real.sqrt ((∑ q,g q*v q)^2)≤Real.sqrt (energy g*energy v) at hc
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_mul (energy_nonneg g)] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt hr).trans ht) (Real.sqrt_nonneg _))

set_option maxHeartbeats 850000 in
omit [DecidableEq I] in
theorem twoCuts_of_allTests {T : RankThree I} {c : ℝ}
    (h : allTests (sourceCoeff T) (fun _ w=>Real.sqrt (energy w)) c) : twoCuts T c := by
  refine ⟨outputSplit_of_allTests h,?_⟩
  let e : Equiv.Perm (PUnit.{1}⊕Fin 2) := Equiv.swap (.inl PUnit.unit) (.inr 1)
  have he : sourceCoeff (swapEnds T)=rename e (sourceCoeff T) := by
    funext q
    have hn₁ : (Sum.inr (0:Fin 2) : PUnit.{1}⊕Fin 2) ≠ .inl PUnit.unit := by decide
    have hn₂ : (Sum.inr (0:Fin 2) : PUnit.{1}⊕Fin 2) ≠ .inr 1 := by decide
    unfold sourceCoeff swapEnds rename e
    simp only [Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hn₁ hn₂]
  have h' : allTests (rename e (sourceCoeff T)) (fun _ w=>Real.sqrt (energy w)) c :=
    allTests_rename e h
  have hi : allTests (sourceCoeff (swapEnds T)) (fun _ w=>Real.sqrt (energy w)) c := he.symm ▸ h'
  exact outputSplit_of_allTests hi

theorem sourceCoeff_second (Q : V I→V I) (ρ : ℝ) (x : V I) :
    sourceCoeff (jacobianCoeff (ρ • fderiv ℝ (fderiv ℝ Q) x)) =
      coeffTensor (ρ • iteratedFDeriv ℝ 2 Q x) := by
  funext q
  unfold sourceCoeff jacobianCoeff coeffTensor
  let v := fun k : Fin 2=>basisDir (q (Sum.inr k))
  have h : iteratedFDeriv ℝ 2 Q x v =
      fderiv ℝ (fderiv ℝ Q) x (basisDir (q (.inr 0))) (basisDir (q (.inr 1))) := by
    rw [iteratedFDeriv_succ_apply_right,iteratedFDeriv_one_apply]
    rfl
  simp only [smul_apply,PiLp.smul_apply,h,v]

theorem firstCuts_of_second_force (Q : V I→V I) (ρ : ℝ) (x : V I) {c : ℝ}
    (h : allTests (coeffTensor (ρ • iteratedFDeriv ℝ 2 Q x))
      (fun _ w=>Real.sqrt (energy w)) c) :
    firstCuts ρ (fderiv ℝ Q) x c :=
  twoCuts_of_allTests ((sourceCoeff_second Q ρ x).symm ▸ h)

/-- Apply a true linear map in the derivative slot, leaving the physical
input and output indices untouched. -/
def preDirection (T : RankThree I) (A : I→I→ℝ) : RankThree I :=
  fun i j k=>∑ s,T i j s*A s k

theorem twoCuts_preDirection {T : RankThree I} {A : I→I→ℝ} {a b : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hT : twoCuts T a) (hA : splitBound A b) :
    twoCuts (preDirection T A) (a*b) := by
  let P := kron A (delta (I:=I))
  have hp : splitBound P b := by
    simpa only [mul_one] using splitBound_kron hb zero_le_one hA splitBound_delta
  have h (M : RankThree I) (i : I) (q : I×I) :
      outputSplit (preDirection M A) i q = mm (outputSplit M) P i q := by
    simp only [outputSplit,preDirection,mm,Fintype.sum_prod_type,P,kron,delta]
    apply sum_congr rfl
    intro s _
    rw [sum_eq_single q.2]
    · simp
    · intro w _ hw
      simp [hw]
    · simp
  have hO : outputSplit (preDirection T A) = mm (outputSplit T) P :=
    funext fun i=>funext (h T i)
  have hI : inputSplit (preDirection T A) = mm (inputSplit T) P :=
    funext fun i=>funext (h (swapEnds T) i)
  constructor
  · rw [hO]
    exact splitBound_mm ha hb hT.1 hp
  · rw [hI]
    exact splitBound_mm ha hb hT.2 hp

theorem jacobianCoeff_preDirection (T : V I→L[ℝ]Endo I) (A : Endo I) :
    jacobianCoeff (T.comp A)=preDirection (jacobianCoeff T) (linearMatrix A) := by
  funext i j k
  let v := A (basisDir k)
  let L := (PiLp.proj (𝕜:=ℝ) 2 (fun _ : I=>ℝ) i).comp
    ((ContinuousLinearMap.apply ℝ (V I) (basisDir j)).comp T)
  have h := congrArg L (ColdStartV13.ImplicitRowStarCML.basisDir_sum v)
  simpa only [L,v,jacobianCoeff,linearMatrix,preDirection,comp_apply,map_sum,map_smul,
    ContinuousLinearMap.apply_apply,PiLp.proj_apply,smul_eq_mul,mul_comm] using h.symm

end
end ColdStartV13.V13GainCFirstSource
