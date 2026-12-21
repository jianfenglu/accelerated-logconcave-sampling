import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.FDeriv.Basic

namespace ColdStartV13.VisitTerminalBetaWeakVector
open MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace
noncomputable section
variable {A Z E I : Type*} [MeasurableSpace A] [Fintype I]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reassemble the exact scalar tested conditional weak velocity into
the rank-one vector derivative. In particular no factor dim(E) is
introduced in the native L² entropy pairing. -/
theorem actual (μ : Measure A) (b : OrthonormalBasis I ℝ E)
    (P : E→L[ℝ]Z) (T : A→Z) (φ : Z→ℝ) (V W : A→E)
    (hV : Integrable V μ) (hW : Integrable W μ) (K : ℝ)
    (hm : ∀ i, AEStronglyMeasurable (fun x=>fderiv ℝ φ (T x) (P (b i))) μ)
    (hK : ∀ i x,‖fderiv ℝ φ (T x) (P (b i))‖≤K)
    (hWeak : ∀ i,(∫ x,fderiv ℝ φ (T x) (P (b i))*inner ℝ (b i) (V x) ∂μ)=
      (∫ x,fderiv ℝ φ (T x) (P (b i))*inner ℝ (b i) (W x) ∂μ)) :
    (∫ x,fderiv ℝ φ (T x) (P (V x)) ∂μ)=
      (∫ x,fderiv ℝ φ (T x) (P (W x)) ∂μ) := by
  let F := fun (U : A→E) i x=>fderiv ℝ φ (T x) (P (b i))*inner ℝ (b i) (U x)
  have hI (U : A→E) (hU : Integrable U μ) (i : I) : Integrable (F U i) μ :=
    ((innerSL ℝ (b i)).integrable_comp hU).bdd_mul (hm i) (ae_of_all _ (hK i))
  have hEq (U : A→E) (x : A) :
      fderiv ℝ φ (T x) (P (U x))=∑ i,F U i x := by
    let M := (fderiv ℝ φ (T x)).comp P
    change M (U x)=_
    calc
      _ = M (∑ i,inner ℝ (b i) (U x) • b i) := congrArg M (b.sum_repr' (U x)).symm
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp [F,M,mul_comm]
  simp_rw [hEq]
  rw [integral_finsetSum _ (fun i _=>hI V hV i),integral_finsetSum _ (fun i _=>hI W hW i)]
  exact Finset.sum_congr rfl (fun i _=>hWeak i)

end
end ColdStartV13.VisitTerminalBetaWeakVector
#print axioms ColdStartV13.VisitTerminalBetaWeakVector.actual
