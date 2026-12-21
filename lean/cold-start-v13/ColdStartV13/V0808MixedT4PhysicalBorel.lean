import ColdStartV13.V0808MixedT4PhysicalBorelCore
import ColdStartV13.V0808MixedT4PhysicalConditionalBorel
import ColdStartV13.VisitPhysicalMomentumLower

/-! Average the exact physical matrix on its unchanged precision/Gaussian
product, then apply the original continuous matrix-to-operator map. -/
namespace ColdStartV13.V0808MixedT4PhysicalBorel
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitPhysicalMomentumMatrix (physicalClockMatrixKernel physicalClockT)
open ColdStartV13.VisitPhysicalMomentumLower (physicalClockOperator)
open ColdStartV13.VisitMatrixCoordinates (toOperator)
noncomputable section
variable {R : Type*} [MeasurableSpace R] {d : ℕ}
local notation "X" => Space d
local notation "Op" => X→L[ℝ]X
local notation "Mat" => EuclideanSpace ℝ (Fin d×Fin d)

theorem clock_matrix (K : Kernel R X) [IsMarkovKernel K] (χ : ℝ→ℝ) (hχ : Measurable χ)
    (c a u v : ℝ) :
    Measurable (fun q : R×X=>physicalClockT (K q.1) χ c a u v q.2) := by
  let ν : Measure (ℝ×X) := ((volume : Measure ℝ).restrict (Set.Icc a u)).prod (stdGaussian X)
  let C : ((R×X)×(ℝ×X))→R×(ℝ×(X×X)) :=
    fun q=>(q.1.1,(q.2.1,(q.1.2,q.2.2)))
  have hC : Measurable C := measurable_fst.fst.prodMk
    (measurable_snd.fst.prodMk (measurable_fst.snd.prodMk measurable_snd.snd))
  let M : R×(ℝ×(X×X))→Mat := fun q=>physicalClockMatrixKernel (K q.1) χ c v q.2
  have hM : Measurable M := matrix_kernel (R:=R) (d:=d) K χ hχ c v
  let F : (R×X)×(ℝ×X)→Mat := M ∘ C
  have hF : Measurable F := hM.comp hC
  have hInt : StronglyMeasurable (fun q : R×X=>∫ z : ℝ×X,F (q,z) ∂ν) :=
    hF.stronglyMeasurable.integral_prod_right' (ν:=ν)
  change Measurable (fun q : R×X=>∫ z : ℝ×X,F (q,z) ∂ν)
  exact hInt.measurable

theorem operator (K : Kernel R X) [IsMarkovKernel K] (χ : ℝ→ℝ) (hχ : Measurable χ)
    (c a u v : ℝ) [MeasurableSpace Op] [BorelSpace Op] :
    Measurable (fun q : R×X=>physicalClockOperator (K q.1) χ c a u v q.2) := by
  let M : R×X→Mat := fun q=>physicalClockT (K q.1) χ c a u v q.2
  have hM : Measurable M := clock_matrix (R:=R) (d:=d) K χ hχ c a u v
  let L : Mat→L[ℝ]Op := toOperator (I:=Fin d)
  have hL : Measurable L := L.continuous.measurable
  change Measurable (fun q : R×X=>L (M q))
  exact hL.comp hM

end
end ColdStartV13.V0808MixedT4PhysicalBorel
#assert_standard_axioms ColdStartV13.V0808MixedT4PhysicalBorel.clock_matrix
#assert_standard_axioms ColdStartV13.V0808MixedT4PhysicalBorel.operator
