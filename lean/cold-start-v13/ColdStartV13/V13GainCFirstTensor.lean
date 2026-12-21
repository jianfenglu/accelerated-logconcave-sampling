import ColdStartV13.ImplicitRowLinearSplit
import ColdStartV13.ImplicitRowContractions
import ColdStartV13.ImplicitRowTensorPadding
import ColdStartV13.ImplicitRowStars
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Two-cut first spatial tensor algebra for the gain C coefficient

A derivative tensor has output, matrix input, and Gaussian derivative
slots. The source C derivative needs the output versus both inputs,
and adjoints also need the input-versus (output, derivative) cut.
No estimate here sums directional operator norms or inserts a power
of the Gaussian dimension.
-/
namespace ColdStartV13.V13GainCFirstTensor

open Finset ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowContractions ColdStartV13.ImplicitRowTensorSlots
open ColdStartV13.ImplicitRowTestedSlots ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowStars ColdStartV13.ImplicitRowLinearSplit
open private ColdStartV13.ImplicitRowStarCML.basisDir_sum from ColdStartV13.ImplicitRowStarCML
open private ColdStartV13.ImplicitRowTensorSlots.splitBound_transpose from ColdStartV13.ImplicitRowTensorSlots

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev RankThree (I : Type*) := I→I→I→ℝ

def outputSplit (T : RankThree I) (i : I) (q : I×I) : ℝ :=
  T i q.2 q.1

def inputSplit (T : RankThree I) (j : I) (q : I×I) : ℝ :=
  T q.2 j q.1

def twoCuts (T : RankThree I) (c : ℝ) : Prop :=
  splitBound (outputSplit T) c ∧ splitBound (inputSplit T) c

def swapEnds (T : RankThree I) : RankThree I := fun i j k=>T j i k

omit [DecidableEq I] in
@[simp] theorem twoCuts_swapEnds {T : RankThree I} {c : ℝ} :
    twoCuts (swapEnds T) c ↔ twoCuts T c :=
  And.comm

def leftMul (A : I→I→ℝ) (T : RankThree I) : RankThree I :=
  fun i j k=>∑ q,A i q * T q j k

def rightMul (T : RankThree I) (A : I→I→ℝ) : RankThree I :=
  swapEnds (leftMul (fun i j=>A j i) (swapEnds T))

theorem twoCuts_leftMul {A : I→I→ℝ} {T : RankThree I} {a b : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hA : splitBound A a) (hT : twoCuts T b) :
    twoCuts (leftMul A T) (a*b) := by
  refine ⟨splitBound_mm ha hb hA hT.1,?_⟩
  let K := kron (delta (I:=I)) (fun i j=>A j i)
  have hK : splitBound K a := by
    simpa only [one_mul] using splitBound_kron zero_le_one ha splitBound_delta (ColdStartV13.ImplicitRowTensorSlots.splitBound_transpose hA)
  have he : inputSplit (leftMul A T)=mm (inputSplit T) K := by
    funext j q
    unfold inputSplit leftMul mm K
    rw [Fintype.sum_prod_type]
    symm
    rw [sum_eq_single q.1]
    · exact sum_congr rfl (fun i _=>by simp [kron,delta,mul_comm])
    · intro k _ hk
      simp [kron,delta,hk]
    · simp
  rw [he,mul_comm]
  exact splitBound_mm hb ha hT.2 hK

theorem twoCuts_rightMul {A : I→I→ℝ} {T : RankThree I} {a b : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hA : splitBound A a) (hT : twoCuts T b) :
    twoCuts (rightMul T A) (b*a) := by
  rw [rightMul,twoCuts_swapEnds,mul_comm]
  exact twoCuts_leftMul ha hb (ColdStartV13.ImplicitRowTensorSlots.splitBound_transpose hA) (twoCuts_swapEnds.mpr hT)

theorem twoCuts_sandwich {A C : I→I→ℝ} {T : RankThree I} {a b c : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hA : splitBound A a) (hC : splitBound C c) (hT : twoCuts T b) :
    twoCuts (rightMul (leftMul A T) C) (a*b*c) :=
  twoCuts_rightMul hc (mul_nonneg ha hb) hC (twoCuts_leftMul ha hb hA hT)

/-- Read the actual first Jacobian tensor into its source slot order. -/
def jacobianCoeff (D : V I→L[ℝ]V I→L[ℝ]V I) : RankThree I :=
  fun i j k=>D (basisDir k) (basisDir j) i

theorem jacobianCoeff_comp_left (A : V I→L[ℝ]V I) (D : V I→L[ℝ]V I→L[ℝ]V I)
    (E : V I→L[ℝ]V I→L[ℝ]V I) (he : ∀ v, E v=A.comp (D v)) :
    jacobianCoeff E = leftMul (linearMatrix A) (jacobianCoeff D) := by
  funext i j k
  unfold jacobianCoeff
  rw [he,ContinuousLinearMap.comp_apply]
  let v := D (basisDir k) (basisDir j)
  have hv := congrArg ((PiLp.proj (𝕜:=ℝ) 2 (fun _ : I=>ℝ) i).comp A)
    (ColdStartV13.ImplicitRowStarCML.basisDir_sum v)
  simpa only [v,ContinuousLinearMap.comp_apply,map_sum,map_smul,PiLp.proj_apply,
    smul_eq_mul,leftMul,linearMatrix,jacobianCoeff,mul_comm] using hv.symm

theorem jacobianCoeff_comp_right (A : V I→L[ℝ]V I) (D : V I→L[ℝ]V I→L[ℝ]V I)
    (E : V I→L[ℝ]V I→L[ℝ]V I) (he : ∀ v, E v=(D v).comp A) :
    jacobianCoeff E = rightMul (jacobianCoeff D) (linearMatrix A) := by
  funext i j k
  unfold jacobianCoeff
  rw [he,ContinuousLinearMap.comp_apply]
  let v := A (basisDir j)
  have hv := congrArg ((PiLp.proj (𝕜:=ℝ) 2 (fun _ : I=>ℝ) i).comp (D (basisDir k)))
    (ColdStartV13.ImplicitRowStarCML.basisDir_sum v)
  simpa only [v,ContinuousLinearMap.comp_apply,map_sum,map_smul,PiLp.proj_apply,
    smul_eq_mul,rightMul,swapEnds,leftMul,linearMatrix,jacobianCoeff] using hv.symm

omit [DecidableEq I] in
/-- Restrict the Gaussian derivative and true Gaussian matrix
columns at once, retaining the full joint output. -/
theorem twoCuts_restrict_output {Z : Type*} [Fintype Z] (e : Z ↪ I)
    {T : RankThree I} {c : ℝ} (h : twoCuts T c) :
    splitBound (fun i (q : Z×Z)=>T i (e q.2) (e q.1)) c :=
  ColdStartV13.ForceCumulantPullback.splitBound_compress h.1
    (Function.Embedding.refl I) (Function.Embedding.prodMap e e)

end
end ColdStartV13.V13GainCFirstTensor
