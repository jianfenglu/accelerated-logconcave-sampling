import ColdStartV13.VisitTerminalSourceRelativeDensityCore
import ColdStartV13.VisitTerminalSourcePositionFisher
import ColdStartV13.VisitObservedPhaseDensityEnvelope
namespace ColdStartV13.VisitTerminalSourceRelativeDensity
open Real MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitTerminalSourcePositionFisher (intrinsic X)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitJointPhaseDensityPullback (map_density_pullback)
open ColdStartV13.PolynomialMoment ColdStartV13.ExponentialSquareMoment
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal ContDiff Gradient ProbabilityTheory
noncomputable section
set_option maxHeartbeats 780000

/-- Finite moments of the original relative spatial score, obtained from its
true first density ratio and not from a conditioning hypothesis. -/
theorem mem {d:ℕ}(μ:Measure (X d×X d))(hμ:HasMoment μ)
    (f:Joint (X d)→ℝ)(hf:ContDiff ℝ 2 f)(pf:∀z,0<f z)
    {B:ℝ}(b:0≤B)(hfB:∀q,‖fderiv ℝ f q‖≤B*(1+‖q‖)*f q)
    (J:X d→ℝ){D:NNReal}(hJ:LipschitzWith D (gradient J)):
    MemLp (intrinsic (dens f) J) 2 μ ∧ MemLp (fun z:X d×X d=>gradient J z.1) 2 μ:=by
  let T:((X d)×(X d))→L[ℝ]Joint (X d):=(unpack d).symm.toContinuousLinearMap
  let S:X d→L[ℝ](X d×X d):=ContinuousLinearMap.inl ℝ _ _
  let P:=dens f
  have hP:ContDiff ℝ 2 P:=hf.comp T.contDiff
  have hP₀:∀q,0<P q:=fun q=>pf (T q)
  have hcont:Continuous (fderiv ℝ (log ∘ P)):=(hP.log (fun q=>(hP₀ q).ne')).continuous_fderiv (by norm_num)
  have hU:Continuous (intrinsic P J):=by
    unfold intrinsic
    exact (((InnerProductSpace.toDual ℝ (X d)).symm.continuous.comp
      (((ContinuousLinearMap.compL ℝ (X d) (X d×X d) ℝ).flip S).continuous.comp hcont))).add
      (hJ.continuous.comp continuous_fst)
  have sz(q:X d×X d):‖fderiv ℝ (log ∘ P) q‖≤B*‖T‖*(1+‖T‖)*(1+‖q‖):=by
    have H:HasFDerivAt P ((fderiv ℝ f (T q)).comp T) q:=
      ((hf.differentiable (by norm_num) (T q)).hasFDerivAt).comp q T.hasFDerivAt
    rw [show fderiv ℝ (log ∘ P) q=(P q)⁻¹ • ((fderiv ℝ f (T q)).comp T) from (H.log (hP₀ q).ne').fderiv,
      norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hP₀ q).le)]
    have hscale:1+‖T q‖≤(1+‖T‖)*(1+‖q‖):=
      by nlinarith only [T.le_opNorm q,norm_nonneg T,norm_nonneg q]
    calc
      _≤(P q)⁻¹*(‖fderiv ℝ f (T q)‖*‖T‖):=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le ..) (inv_nonneg.mpr (hP₀ q).le)
      _≤(P q)⁻¹*((B*(1+‖T q‖)*P q)*‖T‖):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hfB (T q)) (norm_nonneg T))
          (inv_nonneg.mpr (hP₀ q).le)
      _=B*‖T‖*(1+‖T q‖):=by field_simp [(hP₀ q).ne']
      _≤B*‖T‖*((1+‖T‖)*(1+‖q‖)):=mul_le_mul_of_nonneg_left hscale (mul_nonneg b (norm_nonneg _))
      _=_:=by ring
  have j(q:X d×X d):‖gradient J q.1‖≤((D:ℝ)+‖gradient J 0‖)*(1+‖q‖):=by
    have h:=hJ.dist_le_mul q.1 0
    rw [dist_eq_norm,dist_zero_right] at h
    have h' : ‖gradient J q.1‖≤‖gradient J q.1-gradient J 0‖+‖gradient J 0‖:=by
      simpa only [sub_add_cancel] using norm_add_le (gradient J q.1-gradient J 0) (gradient J 0)
    have h₁:‖q.1‖≤‖q‖:=le_max_left .. 
    nlinarith only [h,h',mul_le_mul_of_nonneg_left h₁ D.coe_nonneg,norm_nonneg q,
      D.coe_nonneg,norm_nonneg (gradient J 0),mul_nonneg (norm_nonneg (gradient J 0)) (norm_nonneg q)]
  refine ⟨memLp_two_of_growth hμ hU.aestronglyMeasurable 1 (C:=B*‖T‖*(1+‖T‖)*‖S‖+(D:ℝ)+‖gradient J 0‖) ?_,
    memLp_two_of_growth hμ (hJ.continuous.comp continuous_fst).aestronglyMeasurable 1
      (C:=(D:ℝ)+‖gradient J 0‖) (ae_of_all _ (fun q=>by simpa only [pow_one] using j q))⟩
  apply ae_of_all
  intro q
  dsimp only [intrinsic]
  refine (norm_add_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  calc
    _≤‖fderiv ℝ (log ∘ P) q‖*‖S‖+((D:ℝ)+‖gradient J 0‖)*(1+‖q‖):=
      add_le_add (ContinuousLinearMap.opNorm_comp_le ..) (j q)
    _≤ (B*‖T‖*(1+‖T‖)*(1+‖q‖))*‖S‖+((D:ℝ)+‖gradient J 0‖)*(1+‖q‖):=
      add_le_add (mul_le_mul_of_nonneg_right (sz q) (norm_nonneg S)) (le_refl _)
    _=_:=by rw [pow_one];ring
end
end ColdStartV13.VisitTerminalSourceRelativeDensity
#print axioms ColdStartV13.VisitTerminalSourceRelativeDensity.original
#print axioms ColdStartV13.VisitTerminalSourceRelativeDensity.mem
