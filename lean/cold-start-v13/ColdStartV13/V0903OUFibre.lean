import ColdStartV13.HeatTail
import ColdStartV13.GaussianObservationTwo
import ColdStartV13.Reuse.Samplinglib.RadonNikodym
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

namespace ColdStartV13.V0903OUFibre
open Real MeasureTheory ProbabilityTheory InformationTheory Filter Set ContinuousLinearMap
open ColdStartV13.HeatTail (heatLaw heatLaw_eq_densityLaw gaussian_relative_deBruijn)
open ColdStartV13.HeatEquation (density gaussian_density_contDiff_pos)
open ColdStartV13.RelativeDeBruijn (densityLaw logRatio fisherDensity)
open scoped Topology ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual O₀ observation on the original old coordinate and one fresh Gaussian. -/
def observe (b : ℝ) (z : E×E) : E := b • z.1+sqrt (1-b^2) • z.2
def law (p : Measure E) (b : ℝ) := (p.prod (stdGaussian E)).map (observe b)
def variance (b : ℝ) := b⁻¹^2-1

theorem gain_to_heat (p : Measure E) {b : ℝ} (h : b∈Ioo (0:ℝ) 1) :
    0<variance b ∧ law p b=(heatLaw p (variance b)).map (fun x=>b • x) := by
  have b2 : b^2<1 := by nlinarith [mul_pos (sub_pos.mpr h.2) (show 0<1+b by linarith [h.1])]
  have e : variance b=(1-b^2)/b^2 := by dsimp [variance]; field_simp [h.1.ne']
  have hv : 0<variance b := e ▸ div_pos (sub_pos.mpr b2) (sq_pos_of_pos h.1)
  have he : b*sqrt (variance b)=sqrt (1-b^2) := by
    apply (sq_eq_sq₀ (mul_nonneg h.1.le (sqrt_nonneg _)) (sqrt_nonneg _)).mp
    rw [mul_pow,sq_sqrt hv.le,sq_sqrt (sub_nonneg.mpr b2.le),e]
    field_simp [h.1.ne']
  refine ⟨hv,?_⟩
  rw [law,heatLaw,Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  change b • z.1+sqrt (1-b^2) • z.2=b • (z.1+sqrt (variance b) • z.2)
  rw [smul_add,smul_smul,he]

theorem stationary {b : ℝ} (h : b∈Ioo (0:ℝ) 1) :
    law (stdGaussian E) b=stdGaussian E := by
  have b2 : b^2≤1 := by nlinarith [mul_pos (sub_pos.mpr h.2) (show 0<1+b by linarith [h.1])]
  let c := sqrt (1-b^2)
  have hc : c^2+b^2=1 := by dsimp only [c]; rw [sq_sqrt (sub_nonneg.mpr b2)]; ring
  have hr := ColdStartV13.GaussianObservationTwo.stdGaussian_prod_rotate (E:=E) c b hc
  have he := congrArg (fun μ : Measure (E×E)=>μ.map Prod.snd) hr
  rw [Measure.map_map measurable_snd (by fun_prop)] at he
  change law (stdGaussian E) b=((stdGaussian E).prod (stdGaussian E)).map Prod.snd at he
  simpa only [Measure.map_snd_prod,measure_univ,one_smul] using he

omit [FiniteDimensional ℝ E] in
private theorem kl_scale (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {b : ℝ} (hb : b≠0) :
    klDiv (μ.map (fun x=>b • x)) (ν.map (fun x=>b • x))=klDiv μ ν := by
  let B := fun x : E=>b • x
  let C := fun x : E=>b⁻¹ • x
  have mB : Measurable B := continuous_id.const_smul b |>.measurable
  have mC : Measurable C := continuous_id.const_smul b⁻¹ |>.measurable
  have inv : C ∘ B=id := by funext x; simp [B,C,smul_smul,hb]
  have h := klDiv_map_le (μ.map B) (ν.map B) mC
  rw [Measure.map_map mC mB,Measure.map_map mC mB,inv,Measure.map_id,Measure.map_id] at h
  exact (klDiv_map_le μ ν mB).antisymm h

/-- Pointwise OU de Bruijn for each *actual* conditional prior, with no
conditional density hypothesis. The Gaussian reference is unchanged after
the scaling, and the heat Fisher is computed before the invertible scaling. -/
theorem gain_rate (p : Measure E) [IsProbabilityMeasure p]
    (hp : MemLp (id : E→E) 2 p) {b : ℝ} (hb : b∈Ioo (0:ℝ) 1) :
    let γ := stdGaussian E
    let J := fun v=>∫ x,fisherDensity (density p v) (density γ v) x
    klDiv (law p b) γ≠⊤ ∧ HasDerivAt (fun t=>(klDiv (law p t) γ).toReal)
      (b⁻¹^3*J (variance b)) b := by
  intro γ J
  have e {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) : klDiv (law p t) γ=
      klDiv (heatLaw p (variance t)) (heatLaw γ (variance t)) := by
    conv_lhs => rhs; change stdGaussian E; rw [←stationary (E:=E) ht]
    rw [(gain_to_heat p ht).2,(gain_to_heat γ ht).2]
    let : IsFiniteMeasure (heatLaw p (variance t)) := inferInstanceAs
      (IsFiniteMeasure ((p.prod γ).map _))
    let : IsFiniteMeasure (heatLaw γ (variance t)) := inferInstanceAs
      (IsFiniteMeasure ((γ.prod γ).map _))
    exact kl_scale _ _ ht.1.ne'
  obtain ⟨hfin,_,hRate⟩ := gaussian_relative_deBruijn p γ hp IsGaussian.memLp_two_id (gain_to_heat p hb).1
  refine ⟨e hb ▸ hfin,?_⟩
  have hv : HasDerivAt variance (-2*b⁻¹^3) b := by
    have h := ((hasDerivAt_inv hb.1.ne').pow 2).sub_const 1
    apply h.congr_deriv
    ring
  have h := (hRate.comp b hv).congr_of_eventuallyEq (f₁:=fun t=>(klDiv (law p t) γ).toReal)
    (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hb) (fun _ ht=>congrArg ENNReal.toReal (e ht)))
  exact h.congr_deriv (by dsimp [J]; ring)

/-- Smooth log-density ratio on the *actual* OU coordinate, not on
the pre-scaling heat coordinate. -/
def rel (p : Measure E) (b : ℝ) (o : E) :=
  logRatio (density p (variance b)) (density (stdGaussian E) (variance b)) (b⁻¹ • o)

/-- Identifies `rel` as an honest continuous density version relative to the
stationary Gaussian, and differentiates the canonical KL into its true score
energy under the observed law. No density or derivative assumptions on the prior. -/
theorem physical_rate (p : Measure E) [IsProbabilityMeasure p]
    (hp : MemLp (id : E→E) 2 p) {b : ℝ} (hb : b∈Ioo (0:ℝ) 1) :
    let γ := stdGaussian E
    ContDiff ℝ 2 (rel p b) ∧
    law p b=densityLaw γ (fun y=>exp (rel p b y)) ∧
    klDiv (law p b) γ≠⊤ ∧ HasDerivAt (fun t=>(klDiv (law p t) γ).toReal)
      (b⁻¹*(∫ y,‖fderiv ℝ (rel p b) y‖^2 ∂law p b)) b := by
  intro γ
  let v := variance b
  let L := logRatio (density p v) (density γ v)
  have hv : 0<v := (gain_to_heat p hb).1
  obtain ⟨hC,hP⟩ := gaussian_density_contDiff_pos p hv
  obtain ⟨hC',hQ⟩ := gaussian_density_contDiff_pos γ hv
  have hL : ContDiff ℝ 2 L := (hC.log (fun x=>(hP x).ne')).sub (hC'.log (fun x=>(hQ x).ne'))
  let B := b⁻¹ • (ContinuousLinearMap.id ℝ E)
  have hR : ContDiff ℝ 2 (rel p b) := hL.comp B.contDiff
  refine ⟨hR,?_,(gain_rate p hp hb).1,(gain_rate p hp hb).2.congr_deriv ?_⟩
  · let A : E ≃ᵐ E := (Homeomorph.smulOfNeZero b hb.1.ne').toMeasurableEquiv
    have hHeat : heatLaw p v=densityLaw (heatLaw γ v) (fun x=>exp (L x)) := by
      rw [heatLaw_eq_densityLaw p hv,heatLaw_eq_densityLaw γ hv]
      unfold densityLaw
      rw [←withDensity_mul volume hC'.continuous.measurable.ennreal_ofReal hL.continuous.rexp.measurable.ennreal_ofReal]
      congr 1
      funext x
      change ENNReal.ofReal (density p v x)=ENNReal.ofReal (density γ v x)*ENNReal.ofReal (exp (L x))
      change _=ENNReal.ofReal (density γ v x)*ENNReal.ofReal (exp (log (density p v x)-log (density γ v x)))
      rw [exp_sub,exp_log (hP x),exp_log (hQ x),←ENNReal.ofReal_mul (hQ x).le]
      congr 1
      field_simp [(hQ x).ne']
    have hγ : (heatLaw γ v).map A=γ := ((gain_to_heat γ hb).2.symm).trans (stationary hb)
    calc
      law p b=(heatLaw p v).map A := (gain_to_heat p hb).2
      _=(densityLaw (heatLaw γ v) (fun x=>exp (L x))).map A := congrArg (Measure.map A) hHeat
      _=densityLaw ((heatLaw γ v).map A) (fun y=>exp (rel p b y)) :=
        Reuse.Samplinglib.RadonNikodym.measurableEquiv_map_withDensity A _
          hL.continuous.rexp.measurable.ennreal_ofReal
      _=_ := congrArg (fun μ : Measure E=>densityLaw μ (fun y=>exp (rel p b y))) hγ
  · have hDer (x : E) : fderiv ℝ (rel p b) (b • x)=b⁻¹ • fderiv ℝ L x := by
      have hx : B (b • x)=x := by simp [B,smul_smul,hb.1.ne']
      have hD := ((hL.differentiable (by norm_num) (B (b • x))).hasFDerivAt.comp (b • x) B.hasFDerivAt).fderiv
      change fderiv ℝ (L ∘ B) (b • x)=_
      rw [hD,hx]
      ext1 y
      simp [B]
    have hMeas : StronglyMeasurable (fun y : E=>‖fderiv ℝ (rel p b) y‖^2) :=
      ((hR.continuous_fderiv (by norm_num)).norm.pow 2).stronglyMeasurable
    rw [(gain_to_heat p hb).2,integral_map (φ:=fun x : E=>b • x) (μ:=heatLaw p (variance b))
        (f:=fun y : E=>‖fderiv ℝ (rel p b) y‖^2) (by fun_prop) hMeas.aestronglyMeasurable]
    change b⁻¹^3*(∫x,fisherDensity (density p v) (density γ v) x) = _
    rw [HeatTail.fisherDensity_integral_eq_heatLaw p γ hv]
    change b⁻¹^3*(∫x,‖fderiv ℝ L x‖^2 ∂heatLaw p v) =
      b⁻¹*(∫x,‖fderiv ℝ (rel p b) (b • x)‖^2 ∂heatLaw p v)
    simp_rw [hDer,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hb.1.le),mul_pow]
    rw [integral_const_mul]
    ring

end
end ColdStartV13.V0903OUFibre
#print axioms ColdStartV13.V0903OUFibre.gain_rate
#print axioms ColdStartV13.V0903OUFibre.physical_rate
