import ColdStartV13.V13GainCFirstTensor
import ColdStartV13.V13GainBoundedInverse
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Real first-Jacobian tensor rules for the actual C expression

Derivative directions are scaled by the frozen endpoint radius.
The first derivative of a composition costs the sum of the two
expected Leibniz contractions; transposing keeps the other
nonempty cut. The inverse rule uses the real bounded inverse,
not a separately postulated inverse derivative.
-/
namespace ColdStartV13.V13GainCFirstCalculus

open Finset ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowLinearSplit ColdStartV13.V13GainCFirstTensor
open ColdStartV13.V13GainBoundedInverse

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem split_add {J K : Type*} [Fintype J] [Fintype K]
    {A B : J→K→ℝ} {a b : ℝ} (hA : splitBound A a) (hB : splitBound B b) :
    splitBound (fun i j=>A i j+B i j) (a+b) := by
  intro u v
  simp only [action,add_mul,sum_add_distrib,mul_add]
  calc
    _ ≤ |∑ i,u i*∑ j,A i j*v j|+|∑ i,u i*∑ j,B i j*v j| := abs_add_le _ _
    _ ≤ _ := by simpa only [action,add_mul] using add_le_add (hA u v) (hB u v)

omit [DecidableEq I] in
theorem twoCuts_add {T U : RankThree I} {a b : ℝ} (hT : twoCuts T a) (hU : twoCuts U b) :
    twoCuts (fun i j k=>T i j k+U i j k) (a+b) :=
  ⟨split_add hT.1 hU.1,split_add hT.2 hU.2⟩

omit [DecidableEq I] in
theorem twoCuts_mono {T : RankThree I} {a b : ℝ} (ha : a≤b) (hT : twoCuts T a) :
    twoCuts T b := by
  constructor
  · intro u v
    exact (hT.1 u v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  · intro u v
    exact (hT.2 u v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

abbrev Endo (I : Type*) [Fintype I] := V I→L[ℝ]V I

def firstCuts (ρ : ℝ) (F : V I→Endo I) (x : V I) (c : ℝ) : Prop :=
  twoCuts (jacobianCoeff (ρ • fderiv ℝ F x)) c

theorem firstCuts_comp {F G : V I→Endo I} {x : V I} (ρ : ℝ)
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x)
    {a b a' b' : ℝ} (ha : 0≤a) (hb : 0≤b) (ha' : 0≤a') (hb' : 0≤b')
    (hF₀ : ‖F x‖≤a) (hG₀ : ‖G x‖≤b)
    (hF₁ : firstCuts ρ F x a') (hG₁ : firstCuts ρ G x b') :
    firstCuts ρ (fun y=>(F y).comp (G y)) x (a*b'+a'*b) := by
  let L := (compL ℝ (V I) (V I) (V I) (F x)).comp (ρ • fderiv ℝ G x)
  let R := ((compL ℝ (V I) (V I) (V I)).flip (G x)).comp (ρ • fderiv ℝ F x)
  have hF₀' : splitBound (linearMatrix (F x)) a := by
    intro u v
    exact (linearMatrix_splitBound (F x) u v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hF₀ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hG₀' : splitBound (linearMatrix (G x)) b := by
    intro u v
    exact (linearMatrix_splitBound (G x) u v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hG₀ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hl := jacobianCoeff_comp_left (F x) (ρ • fderiv ℝ G x) L (fun _=>rfl)
  have hr := jacobianCoeff_comp_right (G x) (ρ • fderiv ℝ F x) R (fun _=>rfl)
  have he : ρ • fderiv ℝ (fun y=>(F y).comp (G y)) x = L+R := by
    rw [fderiv_clm_comp hF hG,smul_add]
    ext1 w
    simp only [L,R,smul_apply,add_apply,comp_apply,map_smul,compL_apply,flip_apply]
  rw [firstCuts,he]
  change twoCuts (fun i j k=>jacobianCoeff L i j k+jacobianCoeff R i j k) _
  rw [hl,hr]
  exact twoCuts_add (twoCuts_leftMul ha hb' hF₀' hG₁) (twoCuts_rightMul hb ha' hG₀' hF₁)

/-- Neumann inverse on the actual prefix, scaled only in the
external derivative direction. This transports both cuts at once. -/
theorem firstCuts_inverse (U : V I→Endo I) (hU : Differentiable ℝ U)
    (hSmall : ∀ y,‖U y‖≤1/2) (ρ : ℝ) (x : V I) {c : ℝ} (hc : 0≤c)
    (hU₁ : firstCuts ρ U x c) :
    firstCuts ρ (J U) x (4*c) := by
  let j := J U x
  let A := ρ • fderiv ℝ U x
  let B := (compL ℝ (V I) (V I) (V I) j).comp A
  let C := ((compL ℝ (V I) (V I) (V I)).flip j).comp B
  have he : ρ • fderiv ℝ (J U) x = C := by
    ext1 w
    simp only [C,B,A,smul_apply,comp_apply,compL_apply,flip_apply,
      J_first U hU (fun y=>(hSmall y).trans_lt (by norm_num))]
    ext1 v
    change ρ • (j ((fderiv ℝ U x w) (j v))) = j (ρ • ((fderiv ℝ U x w) (j v)))
    rw [map_smul]
  have hJ := J_norm_le_two U x (hSmall x) norm_id_le
  have hJ' : splitBound (linearMatrix j) 2 := by
    intro u v
    exact (linearMatrix_splitBound j u v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hJ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hb := jacobianCoeff_comp_left j A B (fun _=>rfl)
  have hC := jacobianCoeff_comp_right j B C (fun _=>rfl)
  rw [firstCuts,he,hC,hb,show 4*c=2*c*2 by ring]
  exact twoCuts_sandwich (by norm_num) hc (by norm_num) hJ' hJ' hU₁

/-- Real operator adjoint as a bounded *linear* map. -/
def realAdjoint : Endo I→L[ℝ]Endo I :=
  ⟨{ toFun := ContinuousLinearMap.adjoint
     map_add' := fun A B=>map_add ContinuousLinearMap.adjoint A B
     map_smul' := fun c A=>by
       change (c • A).adjoint=c • A.adjoint
       rw [map_smulₛₗ]
       rfl },ContinuousLinearMap.adjoint.continuous⟩

private theorem coord_inner (i : I) (v : V I) : inner ℝ (basisDir i) v=v i := by
  rw [PiLp.inner_apply]
  simp [basisDir,EuclideanSpace.single]

theorem jacobianCoeff_adjoint (D : V I→L[ℝ]Endo I) :
    jacobianCoeff ((realAdjoint (I:=I)).comp D)=swapEnds (jacobianCoeff D) := by
  funext i j k
  change (D (basisDir k)).adjoint (basisDir j) i = D (basisDir k) (basisDir i) j
  rw [← coord_inner i,← coord_inner j,ContinuousLinearMap.adjoint_inner_right,real_inner_comm]

theorem firstCuts_adjoint {F : V I→Endo I} {x : V I} {ρ c : ℝ}
    (hF : DifferentiableAt ℝ F x) (h : firstCuts ρ F x c) :
    firstCuts ρ (fun y=>(F y).adjoint) x c := by
  have he : fderiv ℝ (fun y=>(F y).adjoint) x=(realAdjoint (I:=I)).comp (fderiv ℝ F x) :=
    ((realAdjoint (I:=I)).hasFDerivAt.comp x hF.hasFDerivAt).fderiv
  rw [firstCuts,he,show ρ • ((realAdjoint (I:=I)).comp (fderiv ℝ F x)) =
      (realAdjoint (I:=I)).comp (ρ • fderiv ℝ F x) by ext1 v; simp,
    jacobianCoeff_adjoint,twoCuts_swapEnds]
  exact h

end
end ColdStartV13.V13GainCFirstCalculus
