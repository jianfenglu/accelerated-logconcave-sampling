import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitGaussianHessianL1
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Uniform fourth control for the *unaveraged* Gaussian observation
curvature: the only eighth power is a standard Gaussian noise moment.
No latent moment or compact support of the input measure is required. -/
namespace ColdStartV13.V0808MixedT4RawPosteriorFourth
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace Real
open ColdStartV13.HeatTail (heatLaw)
open ColdStartV13.HeatEndpoint
open ColdStartV13.GaussianPosterior
open ColdStartV13.GaussianConvolution
open ColdStartV13.HeatPosteriorJointMoments
open private posterior_moments from ColdStartV13.HeatTail
open private cov_dom from ColdStartV13.VisitGaussianHessianL1
open scoped RealInnerProductSpace MeasureTheory
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def normalizedDisp (u : ℝ) (z : E×E) : ℝ := ‖z.2-z.1‖^2/u
def posteriorEnergy (ν : Measure E) (u : ℝ) (y : E) : ℝ :=
  ∫ x,normalizedDisp u (y,x) ∂posterior ν (Real.sqrt u) y

theorem posterior_energy (ν : Measure E) [IsProbabilityMeasure ν] {u : ℝ} (hu : 0<u) :
    let J := posteriorEnergy ν u
    Integrable (fun y=>J y^4) (heatLaw ν u) ∧
      (∫ y,J y^4 ∂heatLaw ν u)≤ ∫ g,‖g‖^8 ∂stdGaussian E := by
  intro J
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let s := Real.sqrt u
  let m := heatLaw ν u
  let κ := posteriorKernel ν s
  let f : E×E→ℝ := fun z=>(normalizedDisp u z)^4
  let : IsProbabilityMeasure m := isProbabilityMeasure_heatLaw ν u
  let : IsMarkovKernel κ := posteriorKernel_markov ν (Real.sqrt_pos.mpr hu)
  have mf : Measurable f := by unfold f normalizedDisp; fun_prop
  have nf (z : E×E) : 0≤f z := by unfold f; positivity
  have hGauss := (IsGaussian.memLp_id (stdGaussian E) 8 (by norm_num)).integrable_norm_pow
    (p:=8) (by norm_num)
  have hFn (z : E×E) : normalizedDisp u (z.1+s • z.2,z.1)=‖z.2‖^2 := by
    unfold normalizedDisp
    rw [show z.1-(z.1+s • z.2)=-(s • z.2) by abel,norm_neg,norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg u),mul_pow,show s^2=u from Real.sq_sqrt hu.le]
    field_simp [hu.ne']
  have hSource : (fun z : E×E=>f (z.1+s • z.2,z.1))=fun z=>‖z.2‖^8 := by
    funext z
    change (normalizedDisp u (z.1+s • z.2,z.1))^4=_
    simp only [hFn,←pow_mul,Nat.reduceMul]
  have hI : Integrable (fun z : E×E=>f (z.1+s • z.2,z.1)) (ν.prod (stdGaussian E)) := by
    rw [hSource]
    exact hGauss.comp_snd ν
  have hObs : m=(observationJoint ν s).fst := by
    unfold m heatLaw observationJoint Measure.fst
    rw [Measure.map_map measurable_fst (by fun_prop)]
    rfl
  have hLaw : observationJoint ν s=m ⊗ₘ κ := by
    rw [hObs]
    exact observationJoint_disintegrates_fst ν (Real.sqrt_pos.mpr hu)
  have hJoint : Integrable f (observationJoint ν s) := by
    unfold observationJoint
    exact (integrable_map_measure mf.aestronglyMeasurable (by fun_prop)).2 hI
  rw [hLaw] at hJoint
  have hFI : ∀ᵐ y ∂m,Integrable (fun x=>f (y,x)) (κ y) :=
    ((Measure.integrable_compProd_iff hJoint.aestronglyMeasurable).1 hJoint).1
  have hPost (y : E) : κ y=HeatEquation.posterior ν u y := by
    change posteriorKernel ν s y=_
    rw [posteriorKernel_apply ν s]
    unfold GaussianConvolution.posterior HeatEquation.posterior
    rw [show s^2=u from Real.sq_sqrt hu.le]
  have hJ8 : Integrable (fun y=>∫ x,f (y,x) ∂κ y) m := by
    change Integrable (fun y=>∫ x,f (y,x) ∂posteriorKernel ν s y) (heatLaw ν u)
    simp_rw [posteriorKernel_apply]
    exact gaussian_posterior_integral_joint_integrable ν hu mf nf hI
  have hDom : ∀ᵐ y ∂m,J y^4≤∫ x,f (y,x) ∂κ y := by
    filter_upwards [hFI] with y hy
    let : IsProbabilityMeasure (κ y) := inferInstance
    have hX : MemLp (fun x : E=>x) 2 (κ y) := by
      rw [hPost]
      exact (posterior_moments ν hu y).2.1
    have h2 : Integrable (fun x=>normalizedDisp u (y,x)) (κ y) :=
      ((hX.sub (memLp_const y)).integrable_norm_pow (p:=2) (by norm_num)).div_const u
    have hPos : ∀ᵐ x ∂κ y, normalizedDisp u (y,x)∈Ici (0:ℝ) :=
      ae_of_all _ (fun _=>div_nonneg (sq_nonneg _) hu.le)
    have h := (convexOn_pow (𝕜:=ℝ) 4).map_integral_le
      (f:=fun x=>normalizedDisp u (y,x)) (continuous_id.pow 4).continuousOn isClosed_Ici hPos h2 hy
    change (∫ x,normalizedDisp u (y,x) ∂κ y)^4≤∫ x,f (y,x) ∂κ y at h
    simpa only [J,posteriorEnergy,κ,posteriorKernel_apply] using h
  have hJm : Measurable J := by
    have hN : Measurable (normalizedDisp (E:=E) u) := by unfold normalizedDisp; fun_prop
    have hK := hN.stronglyMeasurable.integral_kernel_prod_right' (κ:=κ)
    have hEq : (fun x : E=>∫ z,normalizedDisp u (x,z) ∂κ x)=J := by
      funext x
      change (∫ z,normalizedDisp u (x,z) ∂posteriorKernel ν s x)=
        ∫ z,normalizedDisp u (x,z) ∂posterior ν s x
      rw [posteriorKernel_apply]
    exact hEq ▸ hK.measurable
  have hJ : Integrable (fun y=>J y^4) m := by
    refine hJ8.mono' (hJm.pow_const 4).aestronglyMeasurable (hDom.mono (fun y hy=>?_))
    rwa [Real.norm_of_nonneg (by positivity)]
  refine ⟨hJ,(integral_mono_ae hJ hJ8 hDom).trans_eq ?_⟩
  change (∫ y,∫ x,f (y,x) ∂posteriorKernel ν s y ∂heatLaw ν u)=_
  simp_rw [posteriorKernel_apply]
  rw [gaussian_posterior_integral_joint ν hu mf hI,hSource]
  simpa only [probReal_univ,one_smul] using
    (integral_fun_snd (μ:=ν) (ν:=stdGaussian E) (fun g : E=>‖g‖^8))

/-- All raw matrix entries share the same majorizing scalar: the
posterior displacement normalized by the actual lower noise variance. -/
theorem relative_entry_dom (ν : Measure E) [IsProbabilityMeasure ν] {u C : ℝ}
    (hu : 0<u) (hC : u⁻¹≤C) (y e g : E) (he : ‖e‖=1) (hg : ‖g‖=1) :
    |inner ℝ e g-fderiv ℝ (fderiv ℝ (smoothedPotential ν (Real.sqrt u))) y e g| ≤
      1+C+C*posteriorEnergy ν u y := by
  have hJ : 0≤posteriorEnergy ν u y := integral_nonneg (fun _=>div_nonneg (sq_nonneg _) hu.le)
  have hD : (∫ x,‖x-y‖^2 ∂posterior ν (Real.sqrt u) y) = u*posteriorEnergy ν u y := by
    unfold posteriorEnergy normalizedDisp
    rw [integral_div]
    field_simp [hu.ne']
  have hS : (Real.sqrt u)^4=u^2 := by
    rw [show (4:ℕ)=2*2 by norm_num,pow_mul,Real.sq_sqrt hu.le]
  have hE := (abs_real_inner_le_norm e g).trans_eq (by rw [he,hg,one_mul])
  rw [posterior_hessian_eq ν (Real.sqrt_pos.mpr hu),Real.sq_sqrt hu.le,hS]
  calc
    _ ≤ |inner ℝ e g|+(|u⁻¹*inner ℝ e g|+
        |(u^2)⁻¹*covarianceBilin (posterior ν (Real.sqrt u) y) e g|) :=
      (abs_sub _ _).trans (add_le_add le_rfl (abs_sub _ _))
    _ ≤ 1+u⁻¹+(u^2)⁻¹*(u*posteriorEnergy ν u y) := by
      rw [abs_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr hu.le),
        abs_of_nonneg (inv_nonneg.mpr (sq_nonneg u)),add_assoc]
      refine add_le_add hE (add_le_add ?_ ?_)
      · simpa only [mul_one] using mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr hu.le)
      · have h := cov_dom ν hu y g e hg he
        rw [hD] at h
        exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (sq_nonneg u))
    _ = 1+u⁻¹+u⁻¹*posteriorEnergy ν u y := by field_simp [hu.ne']
    _ ≤ 1+C+C*posteriorEnergy ν u y :=
      add_le_add (add_le_add le_rfl hC) (mul_le_mul_of_nonneg_right hC hJ)

end
end ColdStartV13.V0808MixedT4RawPosteriorFourth
#assert_standard_axioms ColdStartV13.V0808MixedT4RawPosteriorFourth.posterior_energy
#assert_standard_axioms ColdStartV13.V0808MixedT4RawPosteriorFourth.relative_entry_dom
