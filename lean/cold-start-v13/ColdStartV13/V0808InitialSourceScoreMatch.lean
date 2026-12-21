import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialRawPhase
import ColdStartV13.V0808SharpPositionDensity

/-! Exact identification of the old conditional heat position score
and the position score of the selected positive standard-Gaussian
likelihood. Both are tested on the literal high retained OU law. -/
namespace ColdStartV13.V0808InitialSourceScoreMatch
open Set Filter Real MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open scoped ENNReal Gradient RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitComplementDensity
  (stdDensity stdDensity_pos stdDensity_contDiff stdGaussian_eq_densityLaw
    pairDensity pairDensity_contDiff densityLaw_prod_stdGaussian)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.V0808InitialRawPhase (actual_observed_relative_density)
open ColdStartV13.V0808SharpPositionDensity (position identifies)
open ColdStartV13.V0808RetainedFisherRealization (mark)
open ColdStartV13.ComparisonTableTree (Frame)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw length length_pos)
open ColdStartV13.SourceScheduledFisher (scheduledPreNoise)
open ColdStartV13.ComparisonMomentStep (noisyPhase)
noncomputable section
variable {d rows : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "S" => X×X
local notation "VV" => (Measure.prod (volume : Measure X) (volume : Measure X))

/-- Same analytic score as VisitTerminalRoughSelectedFisher.score:
the first Gaussian reference contributes exactly −X. -/
def score (k : Joint X→ℝ) (V : X→ℝ) (z : S) : X :=
  let F : S→ℝ := (log ∘ k) ∘ (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  (toDual ℝ X).symm ((fderiv ℝ F z).comp (inl ℝ X X)) - z.1 + gradient V z.1

def dens (k : Joint X→ℝ) (z : S) : ℝ :=
  pairDensity (stdDensity (E:=X)) z*k (WithLp.toLp 2 z)

/-- Product Haar density of the exact selected k itself, not a
density chosen after fixing its score. -/
theorem actual_density (Λ : Measure S) (β : ℝ) (k : Joint X→ℝ) (hk : Measurable k)
    (hLaw : (momentumObservedLaw Λ β (√(1-β^2))).map (WithLp.toLp 2)=
      densityLaw (stdGaussian (Joint X)) k) :
    momentumObservedLaw Λ β (√(1-β^2))=(VV).withDensity (fun z=>ENNReal.ofReal (dens k z)) := by
  have hG : (stdGaussian X).prod (stdGaussian X)=densityLaw VV
      (pairDensity (stdDensity (E:=X))) := by
    rw [←densityLaw_prod_stdGaussian (stdDensity (E:=X))
      stdDensity_contDiff.continuous.measurable (fun x=>(stdDensity_pos x).le),←stdGaussian_eq_densityLaw]
  have hm : Measurable (fun z : S=>pairDensity (stdDensity (E:=X)) z) :=
    (pairDensity_contDiff _ stdDensity_contDiff).continuous.measurable
  have hn : Measurable (fun z : S=>k (WithLp.toLp 2 z)) := hk.comp (WithLp.measurable_toLp 2 _)
  rw [actual_observed_relative_density Λ β k hk hLaw,hG]
  unfold densityLaw
  simp only [Function.comp_apply]
  rw [←withDensity_mul _ hm.ennreal_ofReal hn.ennreal_ofReal]
  congr 1
  funext z
  exact (ENNReal.ofReal_mul (mul_nonneg (stdDensity_pos z.1).le (stdDensity_pos z.2).le)).symm

/-- Exact scalar Gaussian derivative, the log_normal proof of
VisitTerminalGaussianScore restricted to the actual position space. -/
theorem gauss_grad (a w : X) :
    fderiv ℝ (fun x : X=>log (stdDensity x)) a w= -inner ℝ a w := by
  let b : ℝ := ((sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ X
  have hb : 0<b := by dsimp [b]; positivity
  have he : (fun x : X=>log (stdDensity x))=fun x=>log b + (-‖x‖^2/2) := by
    funext x
    change log (b*exp _)=_
    rw [log_mul hb.ne' (exp_pos _).ne',log_exp]
  have hQ : HasFDerivAt (fun x : X=> -‖x‖^2/2) (-(innerSL ℝ a)) a := by
    convert ((hasStrictFDerivAt_norm_sq a).hasFDerivAt.const_mul (-(1/2:ℝ))) using 1
    · funext x; ring
    · ext x; simp [innerSL_apply_apply]
  rw [he,(hQ.const_add _).fderiv]; rfl

theorem absolute_eq (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k)
    (hkP : ∀v,0<k v) (V : X→ℝ) (y : S) :
    position (dens k) V y=score k V y := by
  let l : S→ℝ := (log ∘ k) ∘ (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  let g : X→ℝ := fun x=>log (stdDensity x)
  have hLog : (fun z : S=>log (dens k z))=fun z=>l z+g z.1+g z.2 := by
    funext z
    change log ((stdDensity z.1*stdDensity z.2)*k (WithLp.toLp 2 z))=
      log (k (WithLp.toLp 2 z))+log (stdDensity z.1)+log (stdDensity z.2)
    rw [log_mul (mul_pos (stdDensity_pos z.1) (stdDensity_pos z.2)).ne' (hkP _).ne',
      log_mul (stdDensity_pos z.1).ne' (stdDensity_pos z.2).ne']
    ring
  have hc : ContDiff ℝ 2 l :=
    (hk.log (fun a=>(hkP a).ne')).comp (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.contDiff
  have hL : DifferentiableAt ℝ l y := hc.differentiable (by norm_num) y
  have hg : Differentiable ℝ g :=
    (stdDensity_contDiff.log (fun x : X=>(stdDensity_pos x).ne')).differentiable (by norm_num)
  have hA := (hg y.1).hasFDerivAt.comp y (fst ℝ X X).hasFDerivAt
  have hB := (hg y.2).hasFDerivAt.comp y (snd ℝ X X).hasFDerivAt
  apply ext_inner_right ℝ
  intro w
  rw [position,score,inner_add_left,inner_add_left,inner_sub_left,toDual_symm_apply,toDual_symm_apply]
  change fderiv ℝ (fun z : S=>log (dens k z)) y (w,0)+inner ℝ (gradient V y.1) w=
    fderiv ℝ l y (w,0)-inner ℝ y.1 w+inner ℝ (gradient V y.1) w
  have hd : HasFDerivAt (fun z : S=>l z+g z.1+g z.2)
      (fderiv ℝ l y+(fderiv ℝ g y.1).comp (fst ℝ X X)+(fderiv ℝ g y.2).comp (snd ℝ X X)) y :=
    (hL.hasFDerivAt.add hA).add hB
  rw [hLog,hd.fderiv]
  simp only [add_apply,comp_apply]
  change fderiv ℝ l y (w,0)+fderiv ℝ g y.1 w+fderiv ℝ g y.2 0+inner ℝ (gradient V y.1) w=
    fderiv ℝ l y (w,0)-inner ℝ y.1 w+inner ℝ (gradient V y.1) w
  rw [map_zero,add_zero,show fderiv ℝ g y.1 w=-inner ℝ y.1 w from gauss_grad y.1 w,sub_eq_add_neg]

/-- Exact A.E. score-version equality under the original finite p law;
only the likelihood selected in that very law is evaluated. -/
theorem actual (F : Frame rows q L X) (depth : ℕ) (ξ : ℝ)
    (hist : ℕ→ℝ×ℝ) (step : ℕ) {p : ℝ} (hp : 10≤p)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀v,0<k v) (V : X→ℝ) :
    let Λ := phaseLaw F depth ξ hist (step+1)
    let ν := momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))
    ν.map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
    score k V =ᵐ[ν] mark (scheduledPreNoise F depth ξ hist step)
      (length (hist step).1 (hist step).2) ξ p V := by
  intro Λ ν hLaw
  let Q := scheduledPreNoise F depth ξ hist step
  let b := length (hist step).1 (hist step).2
  have hb : 0<b := length_pos _ _
  have hp₀ : 0<p := lt_of_lt_of_le (by norm_num : (0:ℝ)<10) hp
  have hd : ContDiff ℝ 2 (dens k) :=
    (pairDensity_contDiff _ stdDensity_contDiff).mul (hk.comp (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.contDiff)
  have hP (z : S) : 0<dens k z := mul_pos (mul_pos (stdDensity_pos _) (stdDensity_pos _)) (hkP _)
  have hD : ν=(VV).withDensity (fun z=>ENNReal.ofReal (dens k z)) :=
    actual_density Λ (precisionGain p) k hk.continuous.measurable hLaw
  have hA : position (dens k) V =ᵐ[ν] mark Q b ξ p V :=
    identifies Q hb ξ hp₀ V (dens k) (hd.differentiable (by norm_num)) hP hD
  exact hA.mono (fun y e=>(absolute_eq k hk hkP V y).symm.trans e)

end
end ColdStartV13.V0808InitialSourceScoreMatch
#assert_standard_axioms ColdStartV13.V0808InitialSourceScoreMatch.actual
#print axioms ColdStartV13.V0808InitialSourceScoreMatch.actual
