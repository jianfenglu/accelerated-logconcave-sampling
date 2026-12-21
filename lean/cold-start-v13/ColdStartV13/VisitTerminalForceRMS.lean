import ColdStartV13.VisitRMS
import ColdStartV13.VisitPosteriorGrowth
import ColdStartV13.ForceMixing

/-! Exact terminal force estimate for the source weighted maximum:
the source comparison mean force is the posterior force whose
pointwise bias was checked, and the entire estimate is in Euclidean RMS. -/
namespace ColdStartV13.VisitTerminalForceRMS

open MeasureTheory Set InnerProductSpace
open ColdStartV13.VisitRMS ColdStartV13.VisitPosteriorGrowth
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open scoped ENNReal NNReal

noncomputable section

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace Ω]

theorem meanForce_eq_posteriorForce {F : E → ℝ} (hF : ContDiff ℝ 1 F)
    {a : ℝ≥0} (hLip : LipschitzWith a (gradient F))
    (hZ : Integrable (fun x => Real.exp (-F x)) (volume : Measure E))
    {r : ℝ} (hr : 0<r) (x : E) :
    meanForce (gibbs F) F r x = posteriorForce F r x := by
  rw [meanForce_eq_gradient_smoothed hF hLip hZ hr]
  congr 1
  funext z
  unfold GaussianConvolution.smoothedPotential ColdStartV13.HeatEquation.density
    ColdStartV13.HeatEquation.prefactor ColdStartV13.HeatEquation.normalizer ColdStartV13.HeatEquation.weight
  simp_rw [norm_sub_rev z]

omit [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem rms_norm_eq (μ : Measure Ω) {X : Ω→E} (hX : MemLp X 2 μ) :
    rms μ (fun z => ‖X z‖) = rms μ X := by
  rw [rms,rms,eLpNorm_norm _ hX.aestronglyMeasurable]

private theorem rms_const_of_prob (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : ℝ) (hC : 0≤C) : rms μ (fun _ : Ω => C) = C := by
  rw [rms,eLpNorm_const' C (by norm_num) (by norm_num),measure_univ]
  simp only [ENNReal.one_rpow,mul_one,toReal_enorm,Real.norm_eq_abs,abs_of_nonneg hC]

theorem terminal_force_rms (μ : Measure Ω) [IsProbabilityMeasure μ] {F : E→ℝ}
    (hF : ContDiff ℝ 1 F) {a : ℝ≥0} (ha : a≤1) {α r : ℝ}
    (hα : 0<α) (hr : 0<r) (hr1 : r≤1) (hSC : StrongConvexOn univ α F)
    (hmode : ∀ x, F 0≤F x) (hLip : LipschitzWith a (gradient F))
    (X Y Q : Ω→E) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hQ : AEStronglyMeasurable Q μ)
    (he : ∀ᵐ z ∂μ, Q z=meanForce (gibbs F) F r (X z)) :
    MemLp (fun z => gradient F (Y z)-Q z) 2 μ ∧
    rms μ (fun z => gradient F (Y z)-Q z) ≤
      (a:ℝ)*rms μ (Y-X)+(a:ℝ)*r*(rms μ X+2*√(Module.finrank ℝ E:ℝ)) := by
  let C : ℝ := 2*√(Module.finrank ℝ E:ℝ)
  let D : Ω → ℝ := fun z => ‖(Y-X) z‖
  let B : Ω → ℝ := (fun z => ‖X z‖)+(fun _ => C)
  let G : Ω → ℝ := (a:ℝ) • D+((a:ℝ)*r) • B
  have hc : 0≤C := by unfold C; positivity
  have hD : MemLp D 2 μ := (hY.sub hX).norm
  have hCn : MemLp (fun _ : Ω => C) 2 μ := memLp_const C
  have hB : MemLp B 2 μ := hX.norm.add hCn
  have hG : MemLp G 2 μ := (hD.const_smul (a:ℝ)).add (hB.const_smul ((a:ℝ)*r))
  have hg : AEStronglyMeasurable (fun z => gradient F (Y z)-Q z) μ :=
    (hLip.continuous.comp_aestronglyMeasurable hY.aestronglyMeasurable).sub hQ
  have hd := hF.differentiable_one
  have hZ := gibbs_integrable_of_mode hα hSC hF.continuous 0 hmode
  have hh : ∀ᵐ z ∂μ, ‖gradient F (Y z)-Q z‖ ≤ G z := he.mono fun z hq => by
    rw [hq,meanForce_eq_posteriorForce hF hLip hZ hr]
    have hb := (posterior_force_growth hd ha hα hr hr1 hSC hmode hLip (X z)).2
    have hL := hLip.norm_sub_le (Y z) (X z)
    change ‖gradient F (Y z)-posteriorForce F r (X z)‖ ≤
      (a:ℝ)*‖Y z-X z‖+(a:ℝ)*r*(‖X z‖+C)
    rw [show gradient F (Y z)-posteriorForce F r (X z) =
      (gradient F (Y z)-gradient F (X z))-(posteriorForce F r (X z)-gradient F (X z)) by abel]
    exact (norm_sub_le _ _).trans (add_le_add hL hb)
  obtain ⟨hm,hR⟩ := rms_le_of_real_dominator μ hg hG hh
  refine ⟨hm,hR.trans ?_⟩
  have hp := rms_add_le μ (hD.const_smul (a:ℝ)) (hB.const_smul ((a:ℝ)*r))
  have hb := rms_add_le μ hX.norm hCn
  rw [rms_norm_eq μ hX,rms_const_of_prob μ C hc] at hb
  have hd' : rms μ D = rms μ (Y-X) := rms_norm_eq μ (hY.sub hX)
  change rms μ G ≤ (a:ℝ)*rms μ (Y-X)+(a:ℝ)*r*(rms μ X+C)
  refine hp.trans ?_
  rw [rms_smul,rms_smul,abs_of_nonneg a.coe_nonneg,
      abs_of_nonneg (mul_nonneg a.coe_nonneg hr.le),hd']
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (mul_nonneg a.coe_nonneg hr.le))

end
end ColdStartV13.VisitTerminalForceRMS
