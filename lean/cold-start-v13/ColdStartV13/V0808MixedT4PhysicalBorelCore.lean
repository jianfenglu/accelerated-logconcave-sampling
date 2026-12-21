import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitPhysicalMomentumMatrix
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Borel physical kernels with *varying* actual retained argument.
The scalar moments are the stock Gaussian tests, not new density
witnesses chosen separately for precision or for a retained point. -/
namespace ColdStartV13.V0808MixedT4PhysicalBorel
open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitParametricGaussianHessian
  (relativeKernel kernelTest parametricCovariance parametricHessian)
open ColdStartV13.VisitMomentumRegression (absoluteGain physicalNoiseVariance scaledPrior)
open ColdStartV13.VisitGaussianFibreClock (fibreQ)
open ColdStartV13.VisitPhysicalMomentumMatrix
  (physicalStd physicalStd_measurable absoluteGain_measurable physicalMatrixObserver
    physicalMatrixObserver_measurable physicalClockMatrixKernel physicalClockT)
noncomputable section
variable {R P : Type*} [MeasurableSpace R] [MeasurableSpace P] {d : ℕ}
local notation "X" => Space d
local notation "Mat" => EuclideanSpace ℝ (Fin d×Fin d)

theorem test (K : Kernel R X) [IsMarkovKernel K] {a s : P→ℝ}
    (ha : Measurable a) (hs : Measurable s) (h : X→ℝ) (hh : Measurable h) :
    Measurable (fun q : R×(P×X)=>kernelTest (K q.1) a s h q.2) := by
  let J : Kernel (R×(P×X)) X := K.comap Prod.fst measurable_fst
  let m := fun q : (R×(P×X))×X=>(q.1.2,q.2)
  have hm : Measurable m := measurable_fst.snd.prodMk measurable_snd
  have hW : Measurable (relativeKernel (E:=X) a s) := by
    unfold relativeKernel
    fun_prop
  have hH : Measurable (fun z : (P×X)×X=>h (a z.1.1 • z.2-z.1.2)) := by fun_prop
  have h₁ := (((hW.mul hH).comp hm).stronglyMeasurable.integral_kernel_prod_right'
    (κ:=J)).measurable
  have h₂ := ((hW.comp hm).stronglyMeasurable.integral_kernel_prod_right' (κ:=J)).measurable
  exact h₁.div h₂

theorem matrix (K : Kernel R X) [IsMarkovKernel K] {a s : P→ℝ}
    (ha : Measurable a) (hs : Measurable s) :
    Measurable (fun q : R×(P×X)=>fibreQ (K q.1) a s q.2) := by
  let B := EuclideanSpace.basisFun (Fin d) ℝ
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d×Fin d=>ℝ)
  have hCov (x y : X) : Measurable (fun q : R×(P×X)=>parametricCovariance (K q.1) a s x y q.2) :=
    (test K ha hs _ (by fun_prop)).sub
      ((test K ha hs _ (by fun_prop)).mul (test K ha hs _ (by fun_prop)))
  have hR : Measurable (fun q : R×(P×X)=>s q.2.1) := hs.comp measurable_snd.fst
  have hH (x y : X) :
      Measurable (fun q : R×(P×X)=>parametricHessian (K q.1) a s x y q.2) :=
    (((hR.pow_const 2).inv).mul_const _).sub (((hR.pow_const 4).inv).mul (hCov x y))
  have hE : Measurable (fun q : R×(P×X)=>fun ij : Fin d×Fin d=>
      ⟪B ij.1,B ij.2⟫-parametricHessian (K q.1) a s (B ij.1) (B ij.2) q.2) :=
    Measurable.of_eval (fun ij=>measurable_const.sub (hH (B ij.1) (B ij.2)))
  exact e.symm.continuous.measurable.comp hE

/-- The stock matrix integrand, before either averaging or Hilbert
matrix-to-operator conversion. -/
theorem matrix_kernel (K : Kernel R X) [IsMarkovKernel K]
    (χ : ℝ→ℝ) (hχ : Measurable χ) (c v : ℝ) :
    Measurable (fun q : R×(ℝ×(X×X))=>physicalClockMatrixKernel (K q.1) χ c v q.2) := by
  let O : ℝ×(X×X)→X := physicalMatrixObserver (I:=Fin d) c v
  have hO : Measurable O := physicalMatrixObserver_measurable (I:=Fin d) c v
  let C : (R×(ℝ×(X×X)))→R×(ℝ×X) := fun q=>(q.1,(q.2.1,O q.2))
  have hC : Measurable C := measurable_fst.prodMk
    (measurable_snd.fst.prodMk (hO.comp measurable_snd))
  let M : R×(ℝ×X)→Mat := fun q=>fibreQ (K q.1) (absoluteGain c) (physicalStd c) q.2
  have hM : Measurable M := matrix (R:=R) (P:=ℝ) (d:=d) K
    (absoluteGain_measurable c) (physicalStd_measurable c)
  have hχ' : Measurable (fun q : R×(ℝ×(X×X))=>χ q.2.1) :=
    hχ.comp measurable_snd.fst
  change Measurable (fun q : R×(ℝ×(X×X))=>χ q.2.1 • M (C q))
  exact hχ'.smul (hM.comp hC)

end
end ColdStartV13.V0808MixedT4PhysicalBorel
#assert_standard_axioms ColdStartV13.V0808MixedT4PhysicalBorel.test
#assert_standard_axioms ColdStartV13.V0808MixedT4PhysicalBorel.matrix
#assert_standard_axioms ColdStartV13.V0808MixedT4PhysicalBorel.matrix_kernel
