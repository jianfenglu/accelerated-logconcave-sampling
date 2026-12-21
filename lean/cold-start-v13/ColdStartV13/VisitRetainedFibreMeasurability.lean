import ColdStartV13.VisitGaussianFibreClock
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Joint measurability with a genuine varying retained conditional prior.
The old fixed-fibre Hessian law is unchanged, but the conditional
spectral estimate can now be integrated over the retained law. -/
namespace ColdStartV13.VisitRetainedFibreMeasurability
open Real MeasureTheory ProbabilityTheory InnerProductSpace WithLp
open ColdStartV13.VisitParametricGaussianHessian ColdStartV13.VisitGaussianFibreClock
open ColdStartV13.GaussianConvolution
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {A P E : Type*} [MeasurableSpace A] [MeasurableSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem retained_kernel_test_measurable (κ : Kernel A E) [IsMarkovKernel κ]
    {g r : P → ℝ} (hg : Measurable g) (hr : Measurable r) {h : E → ℝ} (hh : Measurable h) :
    Measurable (fun q : A×(P×E) => kernelTest (κ q.1) g r h q.2) := by
  let ι : Kernel (A×(P×E)) E := κ.comap Prod.fst measurable_fst
  have hM : Measurable (fun z : (A×(P×E))×E => relativeKernel g r (z.1.2,z.2)) := by
    unfold relativeKernel
    fun_prop
  have he : Measurable (fun z : (A×(P×E))×E => h (g z.1.2.1 • z.2-z.1.2.2)) := by fun_prop
  have hm : Measurable (fun z : (A×(P×E))×E =>
    relativeKernel g r (z.1.2,z.2) * h (g z.1.2.1 • z.2-z.1.2.2)) := by
    exact hM.mul he
  have hTop := hm.stronglyMeasurable.integral_kernel_prod_right' (κ:=ι)
  have hBot := hM.stronglyMeasurable.integral_kernel_prod_right' (κ:=ι)
  convert hTop.measurable.div hBot.measurable using 1
  funext q
  simp only [ι,Kernel.comap_apply,kernelTest,Pi.div_apply]

theorem retained_covariance_measurable (κ : Kernel A E) [IsMarkovKernel κ]
    {g r : P → ℝ} (hg : Measurable g) (hr : Measurable r) (v w : E) :
    Measurable (fun q : A×(P×E) => parametricCovariance (κ q.1) g r v w q.2) := by
  unfold parametricCovariance
  exact (retained_kernel_test_measurable κ hg hr (by fun_prop)).sub
    ((retained_kernel_test_measurable κ hg hr (by fun_prop)).mul
      (retained_kernel_test_measurable κ hg hr (by fun_prop)))

theorem retained_hessian_measurable (κ : Kernel A E) [IsMarkovKernel κ]
    {g r : P → ℝ} (hg : Measurable g) (hr : Measurable r) (v w : E) :
    Measurable (fun q : A×(P×E) => parametricHessian (κ q.1) g r v w q.2) := by
  unfold parametricHessian
  have hm : Measurable (fun q : A×(P×E) => r q.2.1) := (hr.comp measurable_fst).comp measurable_snd
  exact (((hm.pow_const 2).inv).mul (measurable_const (a:=⟪v,w⟫))).sub
    ((hm.pow_const 4).inv.mul (retained_covariance_measurable κ hg hr v w))

theorem retained_gaussian_potential_measurable (κ : Kernel A E) [IsMarkovKernel κ]
    {g r : P → ℝ} (hg : Measurable g) (hr : Measurable r) :
    Measurable (fun q : A×(P×E) => smoothedPotential (gainPrior (κ q.1) g q.2.1) (r q.2.1) q.2.2) := by
  let ι : Kernel (A×(P×E)) E := κ.comap Prod.fst measurable_fst
  let f := fun z : (A×(P×E))×E =>
    exp (-‖z.1.2.2-g z.1.2.1 • z.2‖^2/(2*(r z.1.2.1)^2))
  have hF : Measurable f := by unfold f; fun_prop
  have hI : Measurable (fun q => ∫ y, f (q,y) ∂ι q) :=
    (hF.stronglyMeasurable.integral_kernel_prod_right' (κ:=ι)).measurable
  have hB : Measurable (fun q : A×(P×E) => ((√(2*π*(r q.2.1)^2))⁻¹)^Module.finrank ℝ E) := by
    fun_prop
  have he (q : A×(P×E)) :
      smoothedPotential (gainPrior (κ q.1) g q.2.1) (r q.2.1) q.2.2 =
        -log (((√(2*π*(r q.2.1)^2))⁻¹)^Module.finrank ℝ E *
          ∫ y, f (q,y) ∂ι q) := by
    have hg' : Measurable (fun y : E => g q.2.1 • y) := by fun_prop
    have he' : Measurable (fun y : E => exp (-‖q.2.2-y‖^2/(2*(r q.2.1)^2))) := by fun_prop
    unfold smoothedPotential gainPrior
    rw [integral_map hg'.aemeasurable he'.aestronglyMeasurable]
    rfl
  simp_rw [he]
  exact (hB.mul hI).log.neg

variable {I : Type*} [Fintype I]

theorem retained_fibreQ_measurable (κ : Kernel A (EuclideanSpace ℝ I)) [IsMarkovKernel κ]
    {g r : P → ℝ} (hg : Measurable g) (hr : Measurable r) :
    Measurable (fun q : A×(P×EuclideanSpace ℝ I) => fibreQ (κ q.1) g r q.2) := by
  let b := EuclideanSpace.basisFun I ℝ
  let C := PiLp.continuousLinearEquiv 2 ℝ (fun _ : I×I => ℝ)
  have h : Measurable (fun q : A×(P×EuclideanSpace ℝ I) => fun ij : I×I =>
      ⟪b ij.1,b ij.2⟫-parametricHessian (κ q.1) g r (b ij.1) (b ij.2) q.2) :=
    Measurable.of_eval fun ij => measurable_const.sub (retained_hessian_measurable κ hg hr (b ij.1) (b ij.2))
  exact C.symm.continuous.measurable.comp h

end
end ColdStartV13.VisitRetainedFibreMeasurability
open ColdStartV13.VisitRetainedFibreMeasurability
#print axioms retained_gaussian_potential_measurable
#print axioms retained_fibreQ_measurable
