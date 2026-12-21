import ColdStartV13.VisitCoefficientMovingEndpoint
import ColdStartV13.VisitCoefficientPricedBochner
/-! Regularity of the actual fixed-row B minus the adjoint as the coefficient
rotates. Its true parameter derivative is explicit; no regularity of the
unobserved momentum law beyond probability enters. -/
namespace ColdStartV13.VisitCoefficientResidualMotion
open MeasureTheory ProbabilityTheory Filter Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientScoreMotion ColdStartV13.VisitCoefficientLieDivergence
open ColdStartV13.VisitCoefficientMaterialAdjoint ColdStartV13.VisitCoefficientCompactMotion
open ColdStartV13.VisitCoefficientArrayCurvature ColdStartV13.ClockWeightedDivergence
noncomputable section
variable {m d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d

def motion (μ : Measure X) (β : ℝ) (e h : Fin m→ℝ) (N : Y→Y) (y : Y) :=
  inner ℝ (z μ β (normalizedRead β e y)) ((lift h).adjoint (N y))+
  inner ℝ (Q μ β (normalizedRead β e y) ((lift h).adjoint y)) ((lift e).adjoint (N y))

theorem raw (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hb : β^2<1)
    (e : Fin m→ℝ) (B : Y→ℝ) (N : Y→Y) (y : Y) :
    residual μ β e B N y = B y-(inner ℝ y (N y)-inner ℝ (z μ β (normalizedRead β e y))
       ((lift e).adjoint (N y))-divergence N y) := by
  rw [VisitCoefficientMaterialAdjoint.residual,rowAdjoint,score_direction μ hb]

theorem time (μ : Measure X) [IsProbabilityMeasure μ] {β t : ℝ} (hb : β^2<1)
    (e : ℝ→Fin m→ℝ) (h : Fin m→ℝ) (he : ∀ i,HasDerivAt (fun s=>e s i) (h i) t)
    (B : Y→ℝ) (N : Y→Y) (y : Y) :
    HasDerivAt (fun s=>residual μ β (e s) B N y) (motion μ β (e t) h N y) t := by
  have hh : HasDerivAt (fun s=>(lift (e s)).adjoint (N y)) ((lift h).adjoint (N y)) t := by
    simpa only [normalizedRead,inv_one,smul_apply,one_smul] using moving_read (β:=1) h he (N y)
  have hz := (z_time μ hb e h he y).inner ℝ hh
  have hd := (((hz.const_sub (inner ℝ y (N y))).sub_const (divergence N y)).const_sub (B y))
  simp_rw [raw μ hb]
  exact hd.congr_deriv (by dsimp only [motion];ring)

theorem smooth (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hb : β^2<1)
    (e : Fin m→ℝ) (B : Y→ℝ) (hB : ContDiff ℝ 1 B) (N : Y→Y) (hN : ContDiff ℝ 2 N) :
    ContDiff ℝ 1 (residual μ β e B N) := by
  have ha := ((actual_C2 μ hb e).fderiv_right (m:=1) (by norm_num)).clm_apply (hN.of_le (by norm_num))
  have hd : ContDiff ℝ 1 (divergence N) := (traceOp (E:=Y)).contDiff.comp (hN.fderiv_right (m:=1) (by norm_num))
  exact hB.sub (ha.sub hd)

theorem joint_adj {J : Set ℝ} {e : ℝ→Fin m→ℝ} (he : ∀ i,ContinuousOn (fun s=>e s i) J)
    (F : ℝ×Y→Y) (hF : ContinuousOn F (J ×ˢ univ)) :
    ContinuousOn (fun v : ℝ×Y => (lift (e v.1)).adjoint (F v)) (J ×ˢ univ) := by
  let pull := fun a : ℝ×Y => (a.1,F a)
  have hc : ContinuousOn pull (J ×ˢ univ) := continuous_fst.continuousOn.prodMk hF
  have hm : Set.MapsTo pull (J ×ˢ univ) (J ×ˢ univ) := fun a ha=>⟨ha.1,Set.mem_univ _⟩
  have h := (read_cont (d:=d) (1:ℝ) he).comp' hc hm
  simpa only [pull,normalizedRead,inv_one,smul_apply,one_smul] using h

theorem joint (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hb : β^2<1)
    {J : Set ℝ} (e h : ℝ→Fin m→ℝ) (he : ∀ i,ContinuousOn (fun s=>e s i) J)
    (hh : ∀ i,ContinuousOn (fun s=>h s i) J)
    (B : Y→ℝ) (hB : ContDiff ℝ 1 B) (N : Y→Y) (hN : ContDiff ℝ 2 N) :
    ContinuousOn (fun a : ℝ×Y=>residual μ β (e a.1) B N a.2) (J ×ˢ univ) ∧
    ContinuousOn (fun a : ℝ×Y=>motion μ β (e a.1) (h a.1) N a.2) (J ×ˢ univ) := by
  let S := J ×ˢ (univ : Set Y)
  let z' := fun a : ℝ×Y=>z μ β (normalizedRead β (e a.1) a.2)
  let Q' := fun a : ℝ×Y=>Q μ β (normalizedRead β (e a.1) a.2)
  have hz : ContinuousOn z' S := (z_C1 μ hb).continuous.comp_continuousOn (read_cont _ he)
  have hQ : Continuous (Q μ β) := by
    unfold Q
    exact ((z_C2 μ hb).continuous_fderiv (by norm_num)).const_smul (β⁻¹ : ℝ)
  have hQ' : ContinuousOn Q' S := hQ.comp_continuousOn (read_cont _ he)
  have hN' : ContinuousOn (fun a : ℝ×Y=>N a.2) S := (hN.continuous.comp continuous_snd).continuousOn
  have hd : Continuous (divergence N) := (traceOp (E:=Y)).continuous.comp (hN.continuous_fderiv (by norm_num))
  constructor
  · simp_rw [raw μ hb]
    exact (hB.continuous.comp continuous_snd).continuousOn.sub
      (((continuous_snd.continuousOn.inner hN').sub (hz.inner (joint_adj he _ hN'))).sub (hd.comp continuous_snd).continuousOn)
  · exact (hz.inner (joint_adj hh _ hN')).add
      ((hQ'.clm_apply (joint_adj hh Prod.snd continuous_snd.continuousOn)).inner (joint_adj he _ hN'))
end
end ColdStartV13.VisitCoefficientResidualMotion
#print axioms ColdStartV13.VisitCoefficientResidualMotion.time
#print axioms ColdStartV13.VisitCoefficientResidualMotion.joint
