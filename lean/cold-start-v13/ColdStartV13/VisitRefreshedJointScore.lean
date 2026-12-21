import ColdStartV13.TwoNoiseScoreLaws
import ColdStartV13.ComparisonMomentStep
import ColdStartV13.KineticEndpointChange
import ColdStartV13.Reuse.Samplinglib.RadonNikodym
import ColdStartV13.HeatConditionalDissipation
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! Identify the tested derivative of a genuine joint source density with
the log scores of the actual Gaussian conditionals. The retained density
factor is constant along the differentiated fibre. -/
namespace ColdStartV13.VisitRefreshedJointScore
open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open ColdStartV13.HeatNoiseScore ColdStartV13.HeatTail ColdStartV13.HeatEquation
open ColdStartV13.HeatConditionalDissipation ColdStartV13.TwoNoiseScoreLaws
open ColdStartV13.ComparisonMomentStep
open scoped ENNReal MeasureTheory ProbabilityTheory
open private ColdStartV13.KineticEndpointChange.joint_density from ColdStartV13.KineticEndpointChange
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

local notation "V" => (volume : Measure E)
local notation "VV" => (Measure.prod (volume : Measure E) (volume : Measure E))
local notation "G" => stdGaussian E
local notation "Ω" => ((E×E)×E)×E

set_option maxHeartbeats 1000000 in
private theorem conditionalDensity_measurable (κ : Kernel E E) [IsMarkovKernel κ] (v : ℝ) :
    Measurable (fun z : E×E => density (κ z.1) v z.2) := by
  let η : Kernel (E×E) E := κ.comap (Prod.fst : E×E → E) (measurable_fst (β:=E))
  have hW : Continuous (fun z : E×E => weight v z.1 z.2) := by unfold weight; fun_prop
  have hM : Measurable (fun z : (E×E)×E => weight v z.1.2 z.2) :=
    hW.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hN : StronglyMeasurable (fun z : E×E => normalizer (κ z.1) v z.2) := by
    unfold normalizer
    exact hM.stronglyMeasurable.integral_kernel_prod_right' (κ:=η)
  exact measurable_const.mul hN.measurable

set_option maxHeartbeats 1000000 in
/-- The actual retained law has density with respect to retained volume
times coordinate volume. The scalar retained likelihood is then not
differentiated in a coordinate direction. -/
theorem heatJoint_tested_absolute_score (ν : Measure E) [IsProbabilityMeasure ν]
    (κ : Kernel E E) [IsMarkovKernel κ] {v : ℝ} (hv : 0 < v)
    {a : E×E→ℝ} (ha : Differentiable ℝ a) (haPos : ∀ z, 0<a z)
    (hDensity : heatJoint ν κ v = (VV).withDensity (fun z => ENNReal.ofReal (a z))) :
    ∀ᵐ z ∂heatJoint ν κ v, ∀ w : E,
      fderiv ℝ (fun q => Real.log (a q)) z (0,w) =
        inner ℝ (logDensityScore (κ z.1) v z.2) w := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let P := heatJoint ν κ v
  have hA : P ≪ VV := by
    rw [show P = _ from hDensity]
    exact withDensity_absolutelyContinuous _ _
  have hm : P.map Prod.fst = ν := by
    rw [show P = heatJoint ν κ v from rfl, heatJoint_eq_compProd, ← Measure.fst, Measure.fst_compProd]
  have hν : ν ≪ V := by
    have h := hA.map (measurable_fst : Measurable (Prod.fst : E×E → E))
    rw [hm,Measure.map_fst_prod] at h
    exact h.trans Measure.smul_absolutelyContinuous
  let c := ν.rnDeriv V
  let d := fun z : E×E => density (κ z.1) v z.2
  have hc : Measurable c := Measure.measurable_rnDeriv _ _
  have hd : Measurable d := conditionalDensity_measurable κ v
  have hP : P = (VV).withDensity
      (fun z => c z.1 * ENNReal.ofReal (d z)) := by
    have h := ColdStartV13.KineticEndpointChange.joint_density ν (heatKernel v ∘ₖ κ) V
      hd.ennreal_ofReal
      (fun x => by rw [heatKernel_comp_apply,heatLaw_eq_densityLaw (κ x) hv]; rfl)
    rw [show P = heatJoint ν κ v from rfl,heatJoint_eq_compProd,h]
    have hBase : ν.prod V = (VV).withDensity (fun z : E×E => c z.1) := by
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν V hν]
      exact prod_withDensity_left hc
    rw [hBase]
    exact (withDensity_mul VV (show Measurable (fun z : E×E => c z.1) from
      hc.comp measurable_fst) hd.ennreal_ofReal).symm
  have hEq : (fun z => ENNReal.ofReal (a z)) =ᵐ[VV]
      (fun z => c z.1 * ENNReal.ofReal (d z)) :=
    (withDensity_eq_iff_of_sigmaFinite ha.continuous.measurable.ennreal_ofReal.aemeasurable
      (((hc.comp measurable_fst).mul hd.ennreal_ofReal).aemeasurable)).mp (hDensity.symm.trans hP)
  have hEqR : a =ᵐ[VV] (fun z => (c z.1).toReal * d z) := by
    filter_upwards [hEq] with z hz
    have hh := congrArg ENNReal.toReal hz
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (haPos z).le,
      ENNReal.toReal_ofReal ((gaussian_density_contDiff_pos (κ z.1) hv).2 z.2).le] at hh
    exact hh
  have hFibre : ∀ᵐ z ∂P, ∀ y, a (z.1,y) = (c z.1).toReal * density (κ z.1) v y := by
    apply ae_of_ae_map (f:=(Prod.fst : E×E→E))
      (p:=fun x => ∀ y, a (x,y) = (c x).toReal * density (κ x) v y)
      measurable_fst.aemeasurable
    rw [hm]
    filter_upwards [hν.ae_le (Measure.ae_ae_of_ae_prod hEqR)] with x hx
    have hEqC : (fun y => a (x,y)) =
        (fun y => (c x).toReal * density (κ x) v y) :=
      Measure.eq_of_ae_eq hx (ha.continuous.comp (continuous_const.prodMk continuous_id))
        ((gaussian_density_contDiff_pos (κ x) hv).1.continuous.const_mul _)
    exact congrFun hEqC
  filter_upwards [hFibre] with z hz w
  have hdC := gaussian_density_contDiff_pos (κ z.1) hv
  have hcPos : 0 < (c z.1).toReal := by
    have hp := haPos z
    rw [show z = (z.1,z.2) from rfl,hz z.2] at hp
    exact pos_of_mul_pos_left hp (hdC.2 z.2).le
  have he : (fun y => Real.log (a (z.1,y))) =
      (fun y => Real.log (density (κ z.1) v y) + Real.log ((c z.1).toReal)) := by
    funext y
    rw [hz y,Real.log_mul hcPos.ne' (hdC.2 y).ne',add_comm]
  let L := fun x : E×E => Real.log (a x)
  let Φ := fun y : E => (z.1,y)
  have hL : DifferentiableAt ℝ L (Φ z.2) :=
    (Real.differentiableAt_log (haPos z).ne').comp _ (ha z)
  have hPhi : HasFDerivAt Φ (ContinuousLinearMap.inr ℝ E E) z.2 := by
    simpa only [Φ,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,add_zero,zero_add] using
      ((ContinuousLinearMap.inr ℝ E E).hasFDerivAt (x:=z.2)).const_add (z.1,0)
  have hDiff : fderiv ℝ (L ∘ Φ) z.2 w = fderiv ℝ L z (0,w) := by
    rw [fderiv_comp _ hL hPhi.differentiableAt,hPhi.fderiv]
    rfl
  rw [← hDiff, show L ∘ Φ = _ from he,fderiv_add_const]
  rw [logDensityScore,← toDual_apply_apply,LinearIsometryEquiv.apply_symm_apply]

private def preparedRead (v : ℝ) (z : E×E×E) : E×E :=
  (z.1,heatObservation v z.2)

private theorem preparedRead_measurable (v : ℝ) :
    Measurable (preparedRead (E:=E) v) := by unfold preparedRead heatObservation; fun_prop

private theorem prepared_read_law {O : Type*} [MeasurableSpace O]
    (μ : Measure O) (p : Measure (E×E)) [IsProbabilityMeasure p]
    {φ : O→E×E×E} (hφ : Measurable φ)
    (hM : μ.map φ = (p.prod G).map MeasurableEquiv.prodAssoc) (v : ℝ) :
    heatJoint p.fst p.condKernel v = μ.map (preparedRead v ∘ φ) := by
  rw [heatJoint,p.disintegrate p.condKernel,← Measure.map_map (preparedRead_measurable v) hφ,
    hM,Measure.map_map (preparedRead_measurable v) MeasurableEquiv.prodAssoc.measurable]
  rfl

/-- Actual retained-position preparation: keep the observed position
and the contracted old momentum before adding its independent noise. -/
def momentumFibrePreparation (ρ : Measure (E×E)) (b ξ : ℝ) : Measure (E×E) :=
  (ρ.prod G).map (fun z : (E×E)×E => (z.1.1+b • z.2,(Real.sqrt (1+ξ))⁻¹ • z.1.2))

instance momentumFibrePreparation_prob (ρ : Measure (E×E)) [IsProbabilityMeasure ρ]
    (b ξ : ℝ) : IsProbabilityMeasure (momentumFibrePreparation ρ b ξ) :=
  (Measure.isProbabilityMeasure_map_iff (show AEMeasurable (fun z : (E×E)×E =>
      (z.1.1+b • z.2,(Real.sqrt (1+ξ))⁻¹ • z.1.2)) (ρ.prod G) from by fun_prop)).2 inferInstance

private theorem preheatLate_Measurable (ξ : ℝ) : Measurable (preheatLate (E:=E) ξ) := by
  unfold preheatLate ColdStartV13.TwoNoiseScoreProjection.latePhase
  fun_prop

private theorem preheatLate_probability (ρ : Measure (E×E)) [IsProbabilityMeasure ρ] (ξ : ℝ) :
    IsProbabilityMeasure ((ρ.prod G).map (preheatLate ξ)) :=
  (Measure.isProbabilityMeasure_map_iff (preheatLate_Measurable (E:=E) ξ).aemeasurable).2 inferInstance

private theorem raw_maps_to_phase (ρ : Measure (E×E)) [IsProbabilityMeasure ρ]
    (b ξ : ℝ) :
    ((ρ.prod G).prod G).map (physicalNoises b ξ ∘
        (MeasurableEquiv.prodAssoc : Ω ≃ᵐ (E×E)×(E×E))) = noisyPhase ρ b ξ := by
  obtain ⟨_,hP⟩ := physicalNoises_lipschitz (E:=E) b ξ
  rw [← Measure.map_map hP.continuous.measurable MeasurableEquiv.prodAssoc.measurable,
      Measure.prodAssoc_prod]
  rfl

/-- The real phase with position and momentum swapped is the canonical
position heat observation conditional on already refreshed momentum. -/
theorem physical_position_conditioned_heat_law
    (ρ : Measure (E×E)) [IsProbabilityMeasure ρ] {b : ℝ} (hb : 0 < b) (ξ : ℝ) :
    let p := (ρ.prod G).map (preheatLate ξ)
    let : IsProbabilityMeasure p := preheatLate_probability ρ ξ
    (noisyPhase ρ b ξ).map Prod.swap = heatJoint p.fst p.condKernel (b^2) := by
  dsimp only
  let p := (ρ.prod G).map (preheatLate ξ)
  let : IsProbabilityMeasure p := preheatLate_probability ρ ξ
  let μ := (ρ.prod G).prod G
  let B := (MeasurableEquiv.prodAssoc : Ω ≃ᵐ (E×E)×(E×E))
  have he : preparedRead (b^2) ∘ lateRetainedRealization ξ =
      Prod.swap ∘ (physicalNoises b ξ ∘ B) := by
    funext z
    change ((Real.sqrt (1+ξ))⁻¹ • (z.1.1.2+Real.sqrt ξ • z.2),
      z.1.1.1+Real.sqrt (b^2) • z.1.2) = (_,z.1.1.1 + b • z.1.2)
    rw [Real.sqrt_sq hb.le]
    rfl
  have hh := prepared_read_law μ p (lateRetainedRealization_measurable ξ)
    (map_lateRetainedRealization ρ ξ) (b^2)
  obtain ⟨_,hP⟩ := physicalNoises_lipschitz (E:=E) b ξ
  rw [he,← Measure.map_map measurable_swap (hP.continuous.measurable.comp B.measurable),
    raw_maps_to_phase] at hh
  exact hh.symm

/-- The real phase in its original coordinate order is the canonical
momentum heat observation conditional on already refreshed position. -/
theorem physical_momentum_conditioned_heat_law
    (ρ : Measure (E×E)) [IsProbabilityMeasure ρ] (b : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    let p := momentumFibrePreparation ρ b ξ
    noisyPhase ρ b ξ = heatJoint p.fst p.condKernel (ξ/(1+ξ)) := by
  dsimp only
  let p := momentumFibrePreparation ρ b ξ
  let μ := (ρ.prod G).prod G
  let B := (MeasurableEquiv.prodAssoc : Ω ≃ᵐ (E×E)×(E×E))
  let C := (MeasurableEquiv.prodAssoc : (E×E)×E ≃ᵐ E×E×E)
  let pre := fun z : (E×E)×E => (z.1.1+b • z.2,(Real.sqrt (1+ξ))⁻¹ • z.1.2)
  let φ := C ∘ Prod.map pre (id : E→E)
  have hp : Measurable pre := by unfold pre; fun_prop
  have hProd : Measurable (Prod.map pre (id : E→E)) := hp.prodMap measurable_id
  have hM : μ.map φ = (p.prod G).map MeasurableEquiv.prodAssoc := by
    change μ.map (C ∘ Prod.map pre id) = _
    rw [← Measure.map_map C.measurable hProd,
      ← Measure.map_prod_map (ρ.prod G) G hp measurable_id,Measure.map_id]
    rfl
  have hs : Real.sqrt (ξ/(1+ξ)) = (Real.sqrt (1+ξ))⁻¹*Real.sqrt ξ := by
    rw [Real.sqrt_div hξ.le,div_eq_mul_inv,mul_comm]
  have he : preparedRead (ξ/(1+ξ)) ∘ φ = physicalNoises b ξ ∘ B := by
    funext z
    change (z.1.1.1+b • z.1.2, (Real.sqrt (1+ξ))⁻¹ • z.1.1.2 +
      Real.sqrt (ξ/(1+ξ)) • z.2) =
        (z.1.1.1+b • z.1.2, (Real.sqrt (1+ξ))⁻¹ • (z.1.1.2+Real.sqrt ξ • z.2))
    rw [smul_add,smul_smul,hs]
  have hh := prepared_read_law μ p (C.measurable.comp hProd) hM (ξ/(1+ξ))
  rw [he,raw_maps_to_phase] at hh
  exact hh.symm

set_option maxHeartbeats 1100000 in
/-- Joint tested input score in position and momentum, for any smooth
positive representative of the genuine two-noise law. This never
differentiates a merely a.e. Radon–Nikodym representative. -/
theorem physical_joint_tested_score
    (ρ : Measure (E×E)) [IsProbabilityMeasure ρ] {b ξ : ℝ} (hb : 0 < b) (hξ : 0 < ξ)
    {a : E×E→ℝ} (ha : Differentiable ℝ a) (haPos : ∀ z, 0<a z)
    (hD : noisyPhase ρ b ξ = ((VV).withDensity (fun z => ENNReal.ofReal (a z)))) :
    let P := (ρ.prod G).map (preheatLate ξ)
    let M := momentumFibrePreparation ρ b ξ
    ∀ᵐ z ∂noisyPhase ρ b ξ, ∀ u w : E,
      fderiv ℝ (fun q => Real.log (a q)) z (u,w) =
        inner ℝ (logDensityScore (P.condKernel z.2) (b^2) z.1) u +
        inner ℝ (logDensityScore (M.condKernel z.1) (ξ/(1+ξ)) z.2) w := by
  dsimp only
  let P := (ρ.prod G).map (preheatLate ξ)
  let M := momentumFibrePreparation ρ b ξ
  let Q := noisyPhase ρ b ξ
  let : IsProbabilityMeasure P := preheatLate_probability ρ ξ
  let C := (MeasurableEquiv.prodComm : E×E ≃ᵐ E×E)
  let J := (ContinuousLinearMap.snd ℝ E E).prod (ContinuousLinearMap.fst ℝ E E)
  let a' := a ∘ J
  have hA' : Differentiable ℝ a' := ha.comp J.differentiable
  have hAP' (z : E×E) : 0 < a' z := haPos (J z)
  have hSwap : Q.map Prod.swap = (VV).withDensity (fun z => ENNReal.ofReal (a' z)) := by
    rw [show Q = _ from hD]
    change (((VV).withDensity (fun z => ENNReal.ofReal (a z))).map C) = _
    rw [ColdStartV13.Reuse.Samplinglib.RadonNikodym.measurableEquiv_map_withDensity C
      VV ha.continuous.measurable.ennreal_ofReal]
    change ((VV).map Prod.swap).withDensity _ = _
    rw [Measure.prod_swap]
    rfl
  have hpLaw := physical_position_conditioned_heat_law ρ hb ξ
  have hPL : heatJoint P.fst P.condKernel (b^2) =
      (VV).withDensity (fun z => ENNReal.ofReal (a' z)) := hpLaw.symm.trans hSwap
  have hP := heatJoint_tested_absolute_score P.fst P.condKernel (sq_pos_of_pos hb) hA' hAP' hPL
  rw [← hpLaw] at hP
  have hPX := ae_of_ae_map measurable_swap.aemeasurable hP
  have hmLaw := physical_momentum_conditioned_heat_law ρ b hξ
  have hML : heatJoint M.fst M.condKernel (ξ/(1+ξ)) =
      (VV).withDensity (fun z => ENNReal.ofReal (a z)) := hmLaw.symm.trans hD
  have hM := heatJoint_tested_absolute_score M.fst M.condKernel
    (div_pos hξ (by positivity)) ha haPos hML
  rw [← hmLaw] at hM
  filter_upwards [hPX,hM] with z hzP hzM u w
  let l := fun q => Real.log (a q)
  have hdL : DifferentiableAt ℝ l (J z.swap) :=
    (Real.differentiableAt_log (haPos (J z.swap)).ne').comp _ (ha _)
  have hComm :
      fderiv ℝ (fun q => Real.log (a' q)) (Prod.swap z) (0,u) =
        fderiv ℝ l z (u,0) := by
    change fderiv ℝ (l ∘ J) (Prod.swap z) (0,u) = _
    rw [fderiv_comp (Prod.swap z) hdL J.differentiableAt, J.fderiv,
      ContinuousLinearMap.comp_apply]
    rfl
  have hx := (hComm.symm.trans (hzP u))
  have hy := hzM w
  change fderiv ℝ l z (u,0) = inner ℝ (logDensityScore (P.condKernel z.2) (b^2) z.1) u at hx
  change fderiv ℝ l z (0,w) = inner ℝ (logDensityScore (M.condKernel z.1) (ξ/(1+ξ)) z.2) w at hy
  change fderiv ℝ l z (u,w) = _
  rw [show (u,w) = (u,0)+(0,w) by simp, map_add,hx,hy]

end
end ColdStartV13.VisitRefreshedJointScore

open ColdStartV13.VisitRefreshedJointScore
#print axioms heatJoint_tested_absolute_score
#print axioms physical_position_conditioned_heat_law
#print axioms physical_momentum_conditioned_heat_law
#print axioms physical_joint_tested_score
