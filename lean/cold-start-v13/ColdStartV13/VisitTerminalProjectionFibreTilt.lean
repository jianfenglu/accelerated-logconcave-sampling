import ColdStartV13.VisitTerminalDiscardedReferenceLSI
import ColdStartV13.VisitTerminalShearReferenceLaw
import ColdStartV13.RelativeDeBruijn

namespace ColdStartV13.VisitTerminalProjectionFibreTilt
open Set Real MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GibbsCurvature ColdStartV13.GibbsLikelihoodLogSobolev
open ColdStartV13.VisitTerminalShearReferenceLaw ColdStartV13.RelativeDeBruijn
open scoped ENNReal ContDiff
noncomputable section

/-- Disintegrated, normalized physical densities can be consumed
directly by the conditional LSI. No assumption that the actual input
is already represented by an exponential tilt is needed. -/
theorem normalized {A : Type*} [MeasurableSpace A] (m : Measure A)
    (P Q : Measure A) [IsProbabilityMeasure P] (f g : A→ℝ)
    (hf : Measurable f) (hg : Measurable g) (hfp : ∀ x,0<f x) (hgp : ∀ x,0<g x)
    (hP : P=densityLaw m f) (hQ : Q=densityLaw m g) :
    let ell := fun x=>log (f x)-log (g x)
    Integrable (fun x=>exp (ell x)) Q ∧ P=Q.tilted ell := by
  intro ell
  let e := fun x=>exp (ell x)
  have he : Measurable e := (hf.log.sub hg.log).exp
  have hc (x : A) : g x*e x=f x := by
    change g x*exp (log (f x)-log (g x))=f x
    rw [exp_sub,exp_log (hfp x),exp_log (hgp x)]
    field_simp [(hgp x).ne']
  have hQ' : Q.withDensity (fun x=>ENNReal.ofReal (e x)) = P := by
    rw [hP,hQ]
    unfold densityLaw
    rw [←withDensity_mul m hg.ennreal_ofReal he.ennreal_ofReal]
    apply withDensity_congr_ae
    exact ae_of_all _ fun x=>by
      change ENNReal.ofReal (g x)*ENNReal.ofReal (e x)=ENNReal.ofReal (f x)
      rw [←ENNReal.ofReal_mul (hgp x).le,hc]
  have hz : (∫⁻ x,ENNReal.ofReal (e x) ∂Q)=1 := by
    have hh := congrArg (fun μ : Measure A=>μ univ) hQ'
    rwa [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,measure_univ] at hh
  have hInt : Integrable e Q := by
    have h := integrable_toReal_of_lintegral_ne_top he.ennreal_ofReal.aemeasurable
      (show (∫⁻ x,ENNReal.ofReal (e x) ∂Q)≠⊤ by rw [hz]; exact ENNReal.one_ne_top)
    exact h.congr (ae_of_all _ fun x=>ENNReal.toReal_ofReal (exp_nonneg _))
  have hzL : (∫ x,e x ∂Q)=1 := by
    have h := ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _=>exp_nonneg _)
    rw [hz] at h
    have h0 : 0≤∫ x,e x ∂Q := integral_nonneg (fun _=>exp_nonneg _)
    exact (ENNReal.toReal_ofReal h0).symm.trans (congrArg ENNReal.toReal h)
  refine ⟨hInt,?_⟩
  unfold Measure.tilted
  change P=Q.withDensity (fun x=>ENNReal.ofReal (e x/(∫ y,e y ∂Q)))
  simpa only [hzL,div_one] using hQ'.symm

section Shear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Second projection, on its original discarded momentum fibre:
the normalized actual conditional density f is first matched to the
literal Gibbs tilt, then the sharp discarded-reference LSI gives the
half-Fisher bound. The Fisher row is exactly D(log f+V(x-c n)+|n|²/2),
with the reference normalizer canceled. -/
theorem shear (P : Measure E) [IsProbabilityMeasure P] (f V : E→ℝ)
    (hf : ContDiff ℝ 1 f) (hfP : ∀ n,0<f n) (hP : P=densityLaw volume f)
    (hV : ContDiff ℝ 1 V) (hVC : ConvexOn ℝ univ V)
    (c : ℝ) (x : E)
    (hI : Integrable (fun n=>exp (-potential V c x n)) volume) :
    let R := potential V c x
    klDiv P (gibbs R) ≤ ENNReal.ofReal (1/2)*
      ∫⁻ n,ENNReal.ofReal (‖fderiv ℝ (fun y=>log (f y)+R y) n‖^2) ∂P := by
  intro R
  let Z := partition R
  let g := fun n=>exp (-R n)/Z
  let ell := fun n=>log (f n)-log (g n)
  have hR : ContDiff ℝ 1 R := by
    unfold R potential
    exact (hV.comp (contDiff_const.sub (contDiff_id.const_smul _))).add
      (contDiff_const.mul (contDiff_norm_sq ℝ))
  have hZ : 0<Z := partition_pos hR.continuous hI
  have hg : ContDiff ℝ 1 g := (Real.contDiff_exp.comp hR.neg).div_const Z
  have hgP (n : E) : 0<g n := div_pos (exp_pos _) hZ
  have hQ : gibbs R=densityLaw volume g := rfl
  obtain ⟨hExp,hTilt⟩ := normalized (volume : Measure E) P (gibbs R) f g
    hf.continuous.measurable hg.continuous.measurable hfP hgP hP hQ
  have he : ContDiff ℝ 1 ell := (hf.log (fun n=>(hfP n).ne')).sub (hg.log (fun n=>(hgP n).ne'))
  have hn : ell=(fun n=>log (f n)+R n+log Z) := by
    funext n
    unfold ell g
    rw [log_div (exp_pos _).ne' hZ.ne',log_exp]
    ring
  have hD (n : E) : fderiv ℝ ell n=fderiv ℝ (fun y=>log (f y)+R y) n := by
    rw [hn,fderiv_add_const]
  have hPrice := VisitTerminalDiscardedReferenceLSI.shear_fisher hV.continuous hVC c x he hExp
  change P=(gibbs R).tilted ell at hTilt
  change klDiv ((gibbs R).tilted ell) (gibbs R) ≤ ENNReal.ofReal (1/2)*
    ∫⁻ n,ENNReal.ofReal (‖fderiv ℝ ell n‖^2) ∂((gibbs R).tilted ell) at hPrice
  rw [←hTilt] at hPrice
  simpa only [hD] using hPrice

end Shear
end
end ColdStartV13.VisitTerminalProjectionFibreTilt
#print axioms ColdStartV13.VisitTerminalProjectionFibreTilt.normalized
#print axioms ColdStartV13.VisitTerminalProjectionFibreTilt.shear
