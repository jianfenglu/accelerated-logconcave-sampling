import ColdStartV13.VisitTerminalSourceRelativeDensity
import ColdStartV13.VisitTerminalSameDensityTame
namespace ColdStartV13.VisitTerminalSourceLikelihoodScore
open Set Real MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitTerminalSourceRelativeDensity (dens unpack)
open ColdStartV13.VisitTerminalSourcePositionFisher (intrinsic tested X)
open ColdStartV13.VisitTerminalGaussianScore (log_normal)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_contDiff stdDensity_pos stdGaussian_eq_densityLaw)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal ContDiff RealInnerProductSpace Gradient ProbabilityTheory
noncomputable section
set_option maxHeartbeats 650000

/-- Equality of the exact normalized density versions, first with respect
to Haar, then against the standard Gaussian likelihood reference. -/
theorem pin {d:ℕ}(f k:Joint (X d)→ℝ)(hf:Continuous f)(hk:Continuous k)
    (pf:∀x,0≤f x)(pk:∀x,0≤k x)
    (law:densityLaw volume f=densityLaw (stdGaussian (Joint (X d))) k):
    f=fun x=>stdDensity x*k x:=by
  apply VisitTerminalSameDensityTame.same volume f _ hf (stdDensity_contDiff.continuous.mul hk) pf
    (fun x=>mul_nonneg (stdDensity_pos x).le (pk x))
  rw [law,stdGaussian_eq_densityLaw]
  unfold densityLaw
  rw [←withDensity_mul _ stdDensity_contDiff.continuous.measurable.ennreal_ofReal hk.measurable.ennreal_ofReal]
  congr 1
  funext z
  exact (ENNReal.ofReal_mul (stdDensity_pos z).le).symm

/-- The actual β-phase spatial score against target-position × Gaussian is
the literal likelihood spatial derivative plus the reference correction.
Pointwise equality, including after any exact retained/tree reindex. -/
theorem spatial {d:ℕ}(f k:Joint (X d)→ℝ)(hf:Continuous f)(hk:ContDiff ℝ 2 k)
    (pf:∀x,0≤f x)(pk:∀x,0<k x)
    (law:densityLaw volume f=densityLaw (stdGaussian (Joint (X d))) k)
    (J:X d→ℝ)(q:X d×X d)(w:X d):
    ⟪intrinsic (dens f) J q,w⟫_ℝ=
      fderiv ℝ ((Real.log ∘ k) ∘ (unpack d).symm) q (w,0)-⟪q.1,w⟫_ℝ+
         ⟪gradient J q.1,w⟫_ℝ:=by
  let C: (X d×X d) ≃L[ℝ] Joint (X d):=(unpack d).symm
  let g:=(log ∘ stdDensity) ∘ (C:(X d×X d)→Joint (X d))
  let u:=(log ∘ k) ∘ (C:(X d×X d)→Joint (X d))
  have e:=pin f k hf hk.continuous pf (fun z=>(pk z).le) law
  have hlog:(log ∘ dens f)=g+u:=by
    funext x
    change log (f (C x))=log (stdDensity (C x))+log (k (C x))
    rw [e,log_mul (stdDensity_pos _).ne' (pk _).ne']
  have hg:HasFDerivAt g ((fderiv ℝ (log ∘ stdDensity) (C q)).comp C.toContinuousLinearMap) q:=
    (((stdDensity_contDiff.log (fun z=>(stdDensity_pos z).ne')).differentiable (by norm_num) (C q)).hasFDerivAt).comp q C.hasFDerivAt
  have hu:DifferentiableAt ℝ u q:=((hk.log (fun z=>(pk z).ne')).differentiable (by norm_num) (C q)).comp q C.differentiableAt
  rw [tested,hlog,(hg.add hu.hasFDerivAt).fderiv,add_apply,ContinuousLinearMap.comp_apply]
  change fderiv ℝ (fun x=>log (stdDensity x)) (C q) (C (w,0))+fderiv ℝ u q (w,0)+_=_
  rw [log_normal]
  change -(⟪WithLp.toLp 2 q,WithLp.toLp 2 (w,0)⟫_ℝ)+fderiv ℝ u q (w,0)+_ = _
  simp only [WithLp.prod_inner_apply,inner_zero_right,add_zero]
  dsimp only [u,C]
  ring
end
end ColdStartV13.VisitTerminalSourceLikelihoodScore
#print axioms ColdStartV13.VisitTerminalSourceLikelihoodScore.pin
#print axioms ColdStartV13.VisitTerminalSourceLikelihoodScore.spatial
