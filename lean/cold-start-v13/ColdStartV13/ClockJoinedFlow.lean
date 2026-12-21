import ColdStartV13.ClockJoinedDivergence
import ColdStartV13.ClockJoinedGaussian
import ColdStartV13.ClockAxisInverseMatrix
import ColdStartV13.GainClockSecond

/-! Passage between the true product-Gaussian skew flow and the
ordered coordinate Sobolev operators in the joined Gaussian space. -/
namespace ColdStartV13.ClockJoinedFlow
open MeasureTheory Set
open ColdStartV13.GaussianSobolev ColdStartV13.ClockJoinedGaussian
open ColdStartV13.GainClockSecond ColdStartV13.ClockJoinedDivergence
open ColdStartV13.ClockMatrixInverse ColdStartV13.ClockGaussianSupport
open ColdStartV13.ClockSkewCoefficient ColdStartV13.ClockAxisInverseMatrix
open ColdStartV13.GainClockSecondEnergy
open private ColdStartV13.ImplicitRowStarCML.basisDir_sum from ColdStartV13.ImplicitRowStarCML
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "W" => V ι
local notation "X" => V (ι⊕ι)

def splitL : X→L[ℝ](W×W) :=
  LinearMap.toContinuousLinearMap
    { toFun := split
      map_add' := fun _x _y=>Prod.ext
        (PiLp.ext fun _=>rfl) (PiLp.ext fun _=>rfl)
      map_smul' := fun _c _x=>Prod.ext
        (PiLp.ext fun _=>rfl) (PiLp.ext fun _=>rfl) }

def joinL : (W×W)→L[ℝ]X :=
  LinearMap.toContinuousLinearMap
    { toFun := (split (ι:=ι)).symm
      map_add' := fun x y=>PiLp.ext fun j=>by cases j <;> rfl
      map_smul' := fun c x=>PiLp.ext fun j=>by cases j <;> rfl }

def joined (f : W×W→W×W) : X→X := joinL ∘ f ∘ splitL

omit [DecidableEq ι] in
theorem joined_contDiff {n : WithTop ℕ∞} {f : W×W→W×W} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (joined f) := by
  unfold joined
  exact (joinL (ι:=ι)).contDiff.comp (hf.comp (splitL (ι:=ι)).contDiff)

omit [DecidableEq ι] in
theorem joined_derivative {P : ℝ→W×W→W×W} {S : W×W→W×W} {u : ℝ}
    (h : ∀ p,HasDerivAt (fun v=>P v p) (S (P u p)) u) (z : X) :
    HasDerivAt (fun v=>joined (P v) z) (joined S (joined (P u) z)) u := by
  have H := joinL.hasFDerivAt.comp_hasDerivAt u (h (splitL z))
  change HasDerivAt (fun v=>joinL (P v (splitL z))) (joinL (S (P u (splitL z)))) u at H
  have hval : joined S (joined (P u) z)=joinL (S (P u (splitL z))) := by
    change joinL (S (split ((split (ι:=ι)).symm (P u (splitL z))))) = _
    rw [MeasurableEquiv.apply_symm_apply]
  rw [hval]
  exact H

omit [DecidableEq ι] in
theorem joined_stationary {f : W×W→W×W}
    (hf : Measure.map f ((gaussian ι).prod (gaussian ι))=(gaussian ι).prod (gaussian ι)) :
    Measure.map (joined f) (gaussian (ι⊕ι))=gaussian (ι⊕ι) := by
  have hA : AEMeasurable f ((gaussian ι).prod (gaussian ι)) := by
    by_contra hz
    have H := Measure.map_of_not_aemeasurable_of_ne_zero hz
      (IsProbabilityMeasure.ne_zero ((gaussian ι).prod (gaussian ι)))
    rw [hf] at H
    rw [H] at hz
    exact hz aemeasurable_dirac
  change Measure.map ((split (ι:=ι)).symm ∘ f ∘ split) _ = _
  have hS := (split_preserving (ι:=ι)).map_eq
  have hJ := (join_preserving (ι:=ι)).map_eq
  have h : AEMeasurable f (Measure.map (split (ι:=ι)) (gaussian (ι⊕ι))) := hS ▸ hA
  have h' : AEMeasurable (f ∘ split (ι:=ι)) (gaussian (ι⊕ι)) :=
    h.comp_measurable (split (ι:=ι)).measurable
  rw [← AEMeasurable.map_map_of_aemeasurable
    (split (ι:=ι)).symm.measurable.aemeasurable h',
    ← AEMeasurable.map_map_of_aemeasurable h (split (ι:=ι)).measurable.aemeasurable,
    hS,hf,hJ]

theorem joined_skew_operator {ρ δ : ℝ} (hρ : ρ≠0)
    (M : W→W→L[ℝ]W) (B : W→W) (hM : Smooth (ofOp M))
    (hB : ∀ w j,B w j= -skewColDivergence (ofOp M) j w) (z : X) (i : ι⊕ι) :
    joined (skewVelocity δ M B) z i =
      ρ^2*divergence (fun j y=>(δ/ρ^2)*liftSkew (ofOp M) i j y) z := by
  let p := split z
  have hp₁ : p.1=projectLeft z := PiLp.ext fun _=>rfl
  cases i with
  | inl i =>
    rw [normalized_horizontal_divergence hρ _ hM]
    change δ*(M p.1 p.2) i = _
    have h (j : ι) : p.2 j=z (.inr j) := rfl
    nth_rw 1 [← ColdStartV13.ImplicitRowStarCML.basisDir_sum p.2]
    simp only [map_sum,map_smul,WithLp.ofLp_sum,WithLp.ofLp_smul,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,h,hp₁,ofOp,mul_comm]
  | inr j =>
    rw [normalized_vertical_divergence hρ _ hM]
    change δ*B p.1 j = _
    rw [hB,hp₁,mul_neg,neg_mul]

omit [DecidableEq ι] in
/-- Integrating along the actual product Gaussian is identically the
joined-Gaussian clock energy; this is equality for the same flow and test. -/
theorem joined_integral (P : ℝ→W×W→W×W) (q : W→ℝ) (n : ℕ) (u : ℝ) :
    (∫ p, (iteratedDerivWithin n (fun v=>q (P v p).1) (Icc 0 1) u)^2
      ∂((gaussian ι).prod (gaussian ι))) =
    ∫ z, (iteratedDerivWithin n (fun v=>q (projectLeft (joined (P v) z))) (Icc 0 1) u)^2
      ∂gaussian (ι⊕ι) := by
  symm
  let k := fun p : W×W=>(iteratedDerivWithin n (fun v=>q (P v p).1) (Icc 0 1) u)^2
  change _=(∫ p,k p ∂((gaussian ι).prod (gaussian ι)))
  rw [← (split_preserving (ι:=ι)).integral_comp' k]
  apply integral_congr_ae
  refine ae_of_all _ fun z=>?_
  have e (v : ℝ) : projectLeft (joined (P v) z)=(P v (split z)).1 := by
    change (split ((split (ι:=ι)).symm (P v (split z)))).1=_
    rw [MeasurableEquiv.apply_symm_apply]
  simp only [e,k]

end
end ColdStartV13.ClockJoinedFlow
#print axioms ColdStartV13.ClockJoinedFlow.joined_derivative
#print axioms ColdStartV13.ClockJoinedFlow.joined_stationary
#print axioms ColdStartV13.ClockJoinedFlow.joined_skew_operator
#print axioms ColdStartV13.ClockJoinedFlow.joined_integral
