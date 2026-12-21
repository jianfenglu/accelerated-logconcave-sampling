import ColdStartV13.VisitTerminalSourceEntropyFinite
import ColdStartV13.VisitObservedPhaseTwoSided
import ColdStartV13.HeatEndpoint
import ColdStartV13.VisitComplementDensity
namespace ColdStartV13.VisitTerminalScheduledSourceEntropy
open Set Real MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitTerminalSourceRelativeDensity (original dens haar unpack)
open ColdStartV13.VisitTerminalSourceEntropyFinite (of_bounds haar_product)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw observeMomentum)
open ColdStartV13.VisitObservedPhaseTwoSided (actual_observed_two_sided)
open ColdStartV13.ComparisonTableTree (Frame)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.VisitObservedGaussianLower (gaussian_lower)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos stdDensity_contDiff pairDensity densityLaw_prod_stdGaussian)
open ColdStartV13.HeatEquation (density gaussian_density_contDiff_pos)
open ColdStartV13.HeatTail (heatLaw heatLaw_eq_densityLaw)
open ColdStartV13.HeatEndpoint (isProbabilityMeasure_heatLaw)
open scoped ENNReal ProbabilityTheory
noncomputable section
local notation "X" => Space
set_option maxHeartbeats 850000

/-- The actual pre-tree refreshed law has finite relative phase entropy
against the smoothed target-position × standard momentum reference.
Its conditional momentum entropy excess is nonnegative. This closes
the otherwise explicit finite-KL premise of the original 3p·𝒦 theorem. -/
theorem actual {rows d:ℕ}{q L:ℝ}(F:Frame rows q L (X d))(depth:ℕ){ξ:ℝ}(hξ:0<ξ)
    (hist:ℕ→ℝ×ℝ)(j:ℕ)(μ:Measure (X d))[IsProbabilityMeasure μ]:
    let Λ:=phaseLaw F depth ξ hist (j+1)
    let ν:=heatLaw μ 1
    let R:=ν.prod (stdGaussian (X d))
    klDiv Λ R≠⊤ ∧ 0≤(klDiv Λ R).toReal-(klDiv Λ.fst ν).toReal:=by
  intro Λ ν R
  let γ:=stdGaussian (X d)
  let B:Measure (X d×X d):=haar d
  let P:=density μ 1
  let Q:X d×X d→ℝ:=pairDensity P
  let :IsProbabilityMeasure Λ:=(phaseLaw_hasMoment F depth ξ hist (j+1)).1
  let :IsProbabilityMeasure ν:=isProbabilityMeasure_heatLaw μ 1
  have unit:momentumObservedLaw Λ 1 (sqrt (1-(1:ℝ)^2))=Λ:=by
    rw [show sqrt (1-(1:ℝ)^2)=0 by norm_num,momentumObservedLaw]
    have ee:observeMomentum (E:=X d) 1 0=Prod.fst:=by funext z;simp [observeMomentum]
    rw [ee,measurePreserving_fst.map_eq]
  obtain ⟨he,hf,pf,_,C,c,D,b,pc,hc,_,_,fUp,_⟩ :=
    actual_observed_two_sided F depth hξ hist j (β:=1) zero_le_one le_rfl
  rw [unit] at he
  have capture {f:Joint (X d)→ℝ}(h:Λ.map (WithLp.toLp 2)=densityLaw volume f):
      ∃g,Λ.map (WithLp.toLp 2)=densityLaw volume g ∧ g=f:=⟨f,h,rfl⟩
  obtain ⟨f,fLaw,ef⟩:=capture he
  rw [←ef] at hf pf fUp
  have eF:Λ=densityLaw B (dens f):=original Λ f hf.continuous fLaw
  have ⟨qC,qP⟩:=gaussian_density_contDiff_pos μ (zero_lt_one : (0:ℝ)<1)
  have eQ:R=densityLaw B Q:=by
    change ν.prod γ =densityLaw (haar d) (pairDensity P)
    rw [haar_product,show ν=densityLaw volume P from heatLaw_eq_densityLaw μ zero_lt_one]
    exact densityLaw_prod_stdGaussian P qC.continuous.measurable (fun x=>(qP x).le)
  let : IsProbabilityMeasure (densityLaw B (dens f)):=eF ▸ (inferInstanceAs (IsProbabilityMeasure Λ))
  let : IsProbabilityMeasure (densityLaw B Q):=eQ ▸ (inferInstanceAs (IsProbabilityMeasure (ν.prod γ)))
  let G:=((Real.sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ (X d)
  have gp:0<G:=by dsimp [G];positivity [Real.pi_pos]
  obtain ⟨D',b',hD',hb',rawLo⟩:=gaussian_lower μ (zero_lt_one : (0:ℝ)<1)
  have qBound(z:X d×X d):D'*G*exp (-(b'+1/2)*‖z‖^2)≤Q z:=by
    have hfst:‖z.1‖^2≤‖z‖^2:=pow_le_pow_left₀ (norm_nonneg _) (le_max_left ..) 2
    have hsnd:‖z.2‖^2≤‖z‖^2:=pow_le_pow_left₀ (norm_nonneg _) (le_max_right ..) 2
    have eΓ:stdDensity z.2=G*exp (-(1/2:ℝ)*‖z.2‖^2):=by
      change G*exp (-‖z.2‖^2/2)=G*exp (-(1/2:ℝ)*‖z.2‖^2)
      exact congrArg (fun v:ℝ=>G*exp v) (by ring)
    change _≤P z.1*stdDensity z.2
    rw [eΓ]
    calc
      _≤D'*G*exp (-b'*‖z.1‖^2+(-(1/2:ℝ))*‖z.2‖^2):=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by nlinarith only [mul_le_mul_of_nonneg_left hfst hb'.le,hsnd])) (mul_nonneg hD'.le gp.le)
      _=(D'*exp (-b'*‖z.1‖^2))*(G*exp (-(1/2:ℝ)*‖z.2‖^2)):=by rw [exp_add];ring
      _≤_:=mul_le_mul_of_nonneg_right (rawLo z.1) (by positivity)
  have up (z:X d×X d):dens f z≤C:=by
    have H:exp (-c*‖(unpack d).symm z‖^2)≤1:=exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _))
    exact (fUp ((unpack d).symm z)).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left H pc.le)
  have hM:HasMoment (densityLaw B (dens f)):=eF ▸ (phaseLaw_hasMoment F depth ξ hist (j+1)).2
  have H:=of_bounds B (dens f) Q (hf.continuous.comp (unpack d).symm.continuous)
    ((qC.continuous.comp continuous_fst).mul (stdDensity_contDiff.continuous.comp continuous_snd))
    (fun z=>pf ((unpack d).symm z)) (fun z=>mul_pos (qP z.1) (stdDensity_pos z.2)) hM
    (mul_pos hD' gp) (show 0≤b'+1/2 by positivity) up qBound
  rw [←eF,←eQ] at H
  refine ⟨H,sub_nonneg.mpr (ENNReal.toReal_mono H ?_)⟩
  have h:=klDiv_map_le Λ R (measurable_fst:Measurable (Prod.fst:X d×X d→X d))
  change klDiv Λ.fst R.fst≤klDiv Λ R at h
  have e:R.fst=ν:=by
    change (ν.prod γ).map Prod.fst=ν
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  rwa [e] at h
end
end ColdStartV13.VisitTerminalScheduledSourceEntropy
#print axioms ColdStartV13.VisitTerminalScheduledSourceEntropy.actual

#assert_standard_axioms ColdStartV13.VisitTerminalScheduledSourceEntropy.actual
