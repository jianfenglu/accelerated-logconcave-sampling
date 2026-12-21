import ColdStartV13.VisitComplementDensity
import ColdStartV13.GibbsCurvature

namespace ColdStartV13.VisitTerminalFirstProjectionNativeRelative
open Real MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.GibbsCurvature
open ColdStartV13.VisitComplementDensity (pairDensity densityLaw_prod_stdGaussian stdDensity stdDensity_pos stdDensity_contDiff)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal ContDiff
noncomputable section
variable {Y E : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def oldPos (V : Y→ℝ) (y : Y) : ℝ := exp (-V y)/partition V

theorem oldPos_pos (V : Y→ℝ) (hV : Continuous V)
    (hI : Integrable (fun y=>exp (-V y)) volume) (y : Y) : 0<oldPos V y :=
  div_pos (exp_pos _) (partition_pos hV hI)

/-- The original relative density against μ×Gaussian arises from
the actual old Haar density f and literal original Gibbs reference.
Its logarithmic array score is D_B log f+B, i.e. Eβ on the same old
source, independent of the chosen discarded frame. -/
theorem actual (V : Y→ℝ) (hV : ContDiff ℝ 1 V)
    (hI : Integrable (fun y=>exp (-V y)) volume)
    (f : Y×E→ℝ) (hf : ContDiff ℝ 1 f) (hfP : ∀z,0<f z) :
    let a := oldPos V
    let ell := fun z=>f z/(a z.1*stdDensity z.2)
    densityLaw ((gibbs V).prod (stdGaussian E)) ell =
      densityLaw ((volume : Measure Y).prod (volume : Measure E)) f ∧
      ContDiff ℝ 1 ell ∧ (∀ z,0<ell z) ∧
      ∀ y n, fderiv ℝ (fun v=>log (ell (y,v))) n =
        fderiv ℝ (fun v=>log (f (y,v))+(1/2)*‖v‖^2) n := by
  intro a ell
  have ha : ContDiff ℝ 1 a := hV.neg.exp.div_const _
  have hap : ∀ y,0<a y := oldPos_pos V hV.continuous hI
  have hr : gibbs V=densityLaw volume a := rfl
  let r := pairDensity (E:=E) a
  have hc : ContDiff ℝ 1 r := (ha.comp contDiff_fst).mul
    (((stdDensity_contDiff (E:=E)).of_le (by norm_num)).comp contDiff_snd)
  have hR (z : Y×E) : 0<r z := mul_pos (hap z.1) (stdDensity_pos z.2)
  have hℓ : ContDiff ℝ 1 ell := hf.div hc (fun z=>(hR z).ne')
  have hp : ∀ z,0<ell z := fun z=>div_pos (hfP z) (hR z)
  refine ⟨?_,hℓ,hp,?_⟩
  · rw [hr,densityLaw_prod_stdGaussian a ha.continuous.measurable (fun y=>(hap y).le)]
    change (densityLaw ((volume : Measure Y).prod (volume : Measure E)) r).withDensity
      (fun z=>ENNReal.ofReal (ell z))=_
    unfold densityLaw
    rw [←withDensity_mul _ hc.continuous.measurable.ennreal_ofReal hℓ.continuous.measurable.ennreal_ofReal]
    apply withDensity_congr_ae
    exact ae_of_all _ fun z=>by
      change ENNReal.ofReal (r z)*ENNReal.ofReal (f z/r z)=ENNReal.ofReal (f z)
      rw [←ENNReal.ofReal_mul (hR z).le,mul_div_cancel₀ _ (hR z).ne']
  · intro y n
    let B := ((sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ E
    have hB : 0<B := by dsimp [B];positivity
    have he : (fun v=>log (ell (y,v))) =
        fun v=>log (f (y,v))+(1/2)*‖v‖^2-(log (a y)+log B) := by
      funext v
      change log (f (y,v)/(a y*stdDensity v))=_
      rw [log_div (hfP _).ne' (mul_ne_zero (hap _).ne' (stdDensity_pos _).ne'),
        log_mul (hap _).ne' (stdDensity_pos _).ne']
      rw [show stdDensity v=B*exp (-‖v‖^2/2) from rfl,
        log_mul hB.ne' (exp_pos _).ne',log_exp]
      ring
    rw [he,fderiv_sub_const]

end
end ColdStartV13.VisitTerminalFirstProjectionNativeRelative
#print axioms ColdStartV13.VisitTerminalFirstProjectionNativeRelative.actual
