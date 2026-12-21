import ColdStartV13.VisitTerminalNormalizedIntegratedSigned
import ColdStartV13.VisitTerminalTrueFixedNWindowScores
import ColdStartV13.VisitTerminalOriginalFFrameRead
namespace ColdStartV13.VisitTerminalPhysicalNuisanceMoments
open Set Real MeasureTheory
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitTerminalPaidField (All)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 750000
variable {K E:Type*}
 [NormedAddCommGroup K][InnerProductSpace ℝ K][FiniteDimensional ℝ K][MeasurableSpace K][BorelSpace K]
 [NormedAddCommGroup E]

/-- A fixed original (Y,N) nuisance density has all finite polynomial raw
moments. No bound on these constants across side values is asserted or
used for the manuscript's outer fourth estimate. -/
theorem powers (f:K→ℝ)(mf:Measurable f){a b:ℝ}(ha:0≤a)(hb:0<b)
    (hf₀:∀k,0≤f k)(hF:∀k,f k≤a*exp (-b*‖k‖^2))
    (U:K→E)(hU:Continuous U){c:ℝ}(hc:0≤c)(j n:ℕ)
    (hB:∀k,‖U k‖≤c*(1+‖k‖)^j):
    Integrable (fun k=>‖U k‖^n) (densityLaw volume f):=by
  unfold densityLaw
  apply (integrable_withDensity_iff_integrable_smul' mf.ennreal_ofReal (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))).2
  obtain ⟨B,hB0,hB1⟩:=SourceGaussianTails.polynomial_absorbed_in_gaussian hb (j*n)
  let C:=a*c^n*B
  refine ((PosteriorEntropyEnvelope.gaussian_volume_integrable (E:=K) (show 0<b/2 by positivity)).const_mul C).mono'
    (((ENNReal.measurable_toReal.comp mf.ennreal_ofReal).smul ((hU.norm.pow n).measurable)).aestronglyMeasurable)
    (ae_of_all _ (fun k=>?_ ))
  change ‖(ENNReal.ofReal (f k)).toReal • ‖U k‖^n‖≤C*exp (-(b/2)*‖k‖^2)
  rw [ENNReal.toReal_ofReal (hf₀ k),smul_eq_mul,Real.norm_of_nonneg (mul_nonneg (hf₀ k) (pow_nonneg (norm_nonneg _) _))]
  calc
    _ ≤ (a*exp (-b*‖k‖^2))*(c*(1+‖k‖)^j)^n:=
      mul_le_mul (hF k) (pow_le_pow_left₀ (norm_nonneg _) (hB k) n) (pow_nonneg (norm_nonneg _) _) (by positivity)
    _ = (a*c^n)*((1+‖k‖)^(j*n)*exp (-b*‖k‖^2)):=by rw [mul_pow,pow_mul];ring
    _ ≤ _:=(mul_le_mul_of_nonneg_left (hB1 _ (norm_nonneg k)) (by positivity)).trans_eq (by dsimp [C];ring)

theorem actual (f:K→ℝ)(mf:Measurable f){a b:ℝ}(ha:0≤a)(hb:0<b)
    (hf₀:∀k,0≤f k)(hF:∀k,f k≤a*exp (-b*‖k‖^2))
    (U:K→ℝ)(hU:Continuous U){c:ℝ}(hc:0≤c)(j:ℕ)
    (hB:∀k,‖U k‖≤c*(1+‖k‖)^j):
    All (densityLaw volume f) U :=by
  intro n
  let p:ℕ:=2^n
  have p0:p≠0:=by dsimp [p];positivity
  have hp:(2:ℝ≥0∞)^n=(p:ℝ≥0∞):=by dsimp [p];norm_cast
  rw [hp]
  have I:=powers f mf ha hb hf₀ hF U hU hc j p hB
  have M:AEStronglyMeasurable U (densityLaw volume f):=hU.aestronglyMeasurable
  apply (integrable_norm_rpow_iff M (by exact_mod_cast p0) (by simp)).1
  simpa only [ENNReal.toReal_natCast,Real.rpow_natCast] using I
end
end ColdStartV13.VisitTerminalPhysicalNuisanceMoments
#print axioms ColdStartV13.VisitTerminalPhysicalNuisanceMoments.actual
namespace ColdStartV13.VisitTerminalActualNuisanceSlice
open Set Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitTerminalFixedSideKernel (slice)
open ColdStartV13.VisitTerminalPaidField (All)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal ProbabilityTheory
noncomputable section
set_option maxHeartbeats 760000
variable {Y K:Type*}[NormedAddCommGroup Y][NormedSpace ℝ Y]
 [NormedAddCommGroup K][InnerProductSpace ℝ K][FiniteDimensional ℝ K][MeasurableSpace K][BorelSpace K]

/-- Actual original old positive Haar nuisance fiber at fixed observed
(Y,N): a true probability law and finite polynomial moments. Constants
can depend on the side test; no numeric sidewise fourth is assumed. -/
theorem actual (p:Y×K→ℝ){j:ℕ}(hp:TameRatio p j)(y:Y):
    let z:=∫k:K,p (y,k)
    let g:=fun k=>p (y,k)/z
    let μ:=densityLaw (volume:Measure K) g
    IsProbabilityMeasure μ ∧
      ∀(F:K→ℝ),Continuous F→(∃A≥0,∃a:ℕ,∀k,‖F k‖≤A*(1+‖k‖)^a)→All μ F:=by
  intro z g μ
  obtain ⟨iz,zPos⟩:=slice p hp y
  obtain ⟨hC,A,B,c,b,D,hA,hB,hc,hb,hD,hUp,hLo,hP⟩:=hp
  have pPos(x:Y×K):0<p x:=lt_of_lt_of_le (by positivity) (hLo x)
  have gPos(k:K):0<g k:=div_pos (pPos (y,k)) zPos
  have mg:Measurable g:=((hC.continuous.comp (continuous_const.prodMk continuous_id)).div_const z).measurable
  have ig:Integrable g (volume:Measure K):=iz.div_const z
  have m:g = (fun k=>p (y,k)/z):=rfl
  have ig₁:(∫k:K,g k)=1:=by rw [m,integral_div];exact div_self zPos.ne'
  have pr:IsProbabilityMeasure μ:=by
    constructor
    change (volume:Measure K).withDensity (ENNReal.ofReal ∘ g) univ=1
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    change (∫⁻k:K,ENNReal.ofReal (g k))=1
    rw [←ofReal_integral_eq_lintegral_ofReal ig (ae_of_all _ (fun k=>(gPos k).le)),ig₁,ENNReal.ofReal_one]
  refine ⟨pr,?_⟩
  intro F hF hF'
  obtain ⟨L,hL,a,hBound⟩:=hF'
  have hBk(k:K):g k≤(A/z)*exp (-c*‖k‖^2):=by
    change p (y,k)/z≤A/z*exp (-c*‖k‖^2)
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ zPos.le
    refine (hUp _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hA.le)
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (y,k)) 2) (neg_nonpos.mpr hc.le)
  exact VisitTerminalPhysicalNuisanceMoments.actual g mg (div_nonneg hA.le zPos.le) hc (fun k=>(gPos k).le) hBk F hF hL a hBound
/-- The old position test appearing in the true fixed-side quotient has
the required finite raw moments by the actual first density ratio. -/
theorem position (p:Y×K→ℝ){j:ℕ}(hp:TameRatio p j)(y q:Y):
    let z:=∫k:K,p (y,k)
    let μ:=densityLaw (volume:Measure K) (fun k=>p (y,k)/z)
    All μ (fun k=>fderiv ℝ (log ∘ p) (y,k) (q,0)):=by
  intro z μ
  have hMoment:∀(F:K→ℝ),Continuous F→(∃A≥0,∃a:ℕ,∀k,‖F k‖≤A*(1+‖k‖)^a)→All μ F:=
    (actual p hp y).2
  obtain ⟨hC,A,B,c,b,D,hA,hB,hc,hb,hD,hUp,hLo,hP⟩:=hp
  have pPos(x:Y×K):0<p x:=lt_of_lt_of_le (by positivity) (hLo x)
  have hL:ContDiff ℝ 1 (log ∘ p):=hC.log (fun x=>(pPos x).ne')
  have cL:=hL.continuous_fderiv (by norm_num)
  apply hMoment
  · exact (ContinuousLinearMap.apply ℝ ℝ (q,0)).continuous.comp
      (cL.comp (continuous_const.prodMk continuous_id))
  · let P:=D*(1+‖y‖)^j*‖q‖
    refine ⟨P,by dsimp [P];positivity,j,?_⟩
    intro k
    have h₀:‖(y,k)‖ ≤ ‖y‖+‖k‖:=max_le
      (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    have hy:1+‖(y,k)‖≤(1+‖y‖)*(1+‖k‖):=by
      nlinarith only [h₀,mul_nonneg (norm_nonneg y) (norm_nonneg k)]
    have d₀:fderiv ℝ (log ∘ p) (y,k)=(p (y,k))⁻¹ • fderiv ℝ p (y,k):=
      ((hC.differentiable_one (y,k)).hasFDerivAt.log (pPos _).ne').fderiv
    have d₁:‖fderiv ℝ (log ∘ p) (y,k)‖≤D*(1+‖(y,k)‖)^j:=by
      have hInv:0≤(p (y,k))⁻¹:=inv_nonneg.mpr (pPos _).le
      have op:‖fderiv ℝ (log ∘ p) (y,k)‖≤(p (y,k))⁻¹ * ‖fderiv ℝ p (y,k)‖:=by
        rw [d₀]
        calc
          _ ≤ ‖(p (y,k))⁻¹‖ * ‖fderiv ℝ p (y,k)‖ := ContinuousLinearMap.opNorm_smul_le _ _
          _ = _ := by rw [Real.norm_of_nonneg hInv]
      refine op.trans ((mul_le_mul_of_nonneg_left (hP (y,k)) hInv).trans_eq ?_)
      field_simp [(pPos (y,k)).ne']
    refine ((fderiv ℝ (log ∘ p) (y,k)).le_opNorm _).trans ?_
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    refine (mul_le_mul_of_nonneg_right d₁ (norm_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hy _) hD) (norm_nonneg _)).trans_eq ?_
    dsimp [P]
    rw [mul_pow]
    ring

end
end ColdStartV13.VisitTerminalActualNuisanceSlice
#print axioms ColdStartV13.VisitTerminalActualNuisanceSlice.actual
#print axioms ColdStartV13.VisitTerminalActualNuisanceSlice.position
namespace ColdStartV13.VisitTerminalOriginalScorePosteriorRead
open Set Real Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalFrozenSide
open ColdStartV13.VisitTerminalImpulseFiber ColdStartV13.VisitTerminalNativeLikelihood
open ColdStartV13.VisitTerminalFixedNPhysicalRead ColdStartV13.VisitTerminalActualCompactGain
open ColdStartV13.VisitScaledPrecisionGain
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitTerminalRowLikelihood (var post)
open ColdStartV13.VisitTerminalOriginalSideOrder (order)
open ColdStartV13.VisitTerminalOriginalMarks (pos)
open ColdStartV13.VisitTerminalSignedNativeNumerator (Relative)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitComplementDensity (pairDensity)
open ColdStartV13.VisitTerminalActualScalarTransport (normal)
open ColdStartV13.VisitPositionMixedScore (posScore momScore)
open ColdStartV13.VisitPostChartFourthTransport (absScore)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped InnerProductSpace RealInnerProductSpace ContDiff ProbabilityTheory MeasureTheory
noncomputable section
set_option maxHeartbeats 1700000

/-- The true original raw old posterior tests are exactly the canonical
position and noisy momentum scores on the same (Y,N) fibres. The
equality is for every O on a single conull original side set at each
admissible physical h,p. No unrelated lower score version is used. -/
theorem actual {m d:ℕ}(μ:Measure (State d (m+1)))[IsProbabilityMeasure μ]
    (f:State d (m+1)→ℝ)(hf:ContDiff ℝ 2 f)(hf₀:∀z,0<f z)
    (η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128){c:ℝ}(hc:0<c)
    (J:Space d→ℝ)(hJ:ContDiff ℝ 2 J){h p:ℝ}(hh:0≤h)(hh₁:h≤1/10)
    (hp:10≤p)(hw:h*(p+2)≤3/2):
    let X:=Space d
    let n:=ncol η i
    let hn:inner ℝ n n=1:=(dirs η i hη).2.2.2.2.2.1
    let K:=Space (rank d n)
    let A:=(bc m d).trans (physical n hn)
    let g:=fun z=>pairDensity f (A.symm z)*c
    let τ:=μ.prod (stdGaussian X)
    let M:=((volume:Measure X).prod volume).prod (volume:Measure K)
    let χ:=(rho η)⁻¹^2
    let e:=act η
    let l:=ldir η
    let b:=gain p
    let s:=scaledGain χ h p
    let C:=fixedRead n e l hn χ h
    let T:=(chart C s).symm
    let R:=pair (d:=d) e l
    let S:=side (d:=d) n
    let κ:=condDistrib id S τ
    let W:=fun N:X=>∫u:X×K,g ((u.1,N),u.2) ∂((volume:Measure X).prod (volume:Measure K))
    let pN:=fun N z=>g ((z.1,N),z.2)/W N
    let mass:=fun N (z:X×X)=>∫k:K,pairDensity (pN N) (T (z,k))
    let L:=fun N (z:X×X)=>log (mass N z)+J z.1+‖z.2‖^2/2+
        log (HeatEquation.prefactor X (1-s^2)/(HeatEquation.prefactor X 1)^2)
    τ.map A=densityLaw M g →
    ContDiff ℝ ω g → TameRatio g 1 → Relative g g →
    (∀N z,0<mass N z) → (∀N,Differentiable ℝ (L N)) →
    ∀ᵐ yn∂τ.map S,∀q o,
      post (κ yn) R b χ p h o (fun z=>pos f q (fun y=>fderiv ℝ J y q) z.1)=⟪posScore (L yn.2) (yn.1,o),q⟫_ℝ ∧
      ⟪q,o⟫_ℝ+normal (κ yn) R b χ p h q o=⟪momScore (L yn.2) (yn.1,o),q⟫_ℝ:=by
  intro X n hn K A g τ M χ e l b s C T R S κ W pN mass L hLaw hg ht hR hMass hL
  have gPos(z:(X×X)×K):0<g z:=mul_pos (mul_pos (hf₀ _) (VisitComplementDensity.stdDensity_pos _)) hc
  let g₀:=g ∘ (order.symm:X×(X×K)→(X×X)×K)
  obtain ⟨_,hω,ht₀,hR₀,_,_⟩:=VisitTerminalOriginalSideOrder.actual (τ.map A) g hLaw hg ht gPos hR g (hg.of_le (by simp)) hR
  have Norm(N:X):0<W N ∧ TameRatio (pN N) 1:=by
    have H:=VisitTerminalPhysicalSideSlice.actual g₀ hω ht₀ g₀ (hω.of_le (by simp)) hR₀ N
    exact ⟨H.1,H.2.2.1⟩
  let T₀:=A.toHomeomorph.toMeasurableEquiv
  have hLaw₀:τ.map T₀=densityLaw M g:=hLaw
  have eFibre:=VisitTerminalSamePhysicalFibrePosterior.actual τ T₀ g ht hLaw₀ R R.continuous.measurable
  filter_upwards [eFibre] with yn hFibre
  intro q o
  let Y:=yn.1
  let N:=yn.2
  let ν:=densityLaw (volume:Measure K) (fun k=>pN N (Y,k)/(∫u:K,pN N (Y,u)))
  let W₀:=VisitTerminalFixedNReadDirection.read (d:=d) n e hn
  let D₀:=VisitTerminalFixedNReadDirection.read (d:=d) n (e-l) hn
  let R₀:=fun k:K=>(W₀ (N,k),D₀ (N,k))
  let U:=fun k:K=>fderiv ℝ (log ∘ pN N) (Y,k) (q,0)
  let Q:=fun z:Z m d=>pos f q (fun y=>fderiv ℝ J y q) z.1
  let QU:=Q ∘ T₀.symm
  have eqY(z:Z m d):(A z).1.1=z.1.1:=rfl
  have hc₀:=VisitTerminalFixedNReadDirection.actual (d:=d) η i hη hh hh₁ hp hw
  have eqR(k:K):R (T₀.symm (yn,k))=R₀ k:=(hc₀.2.2 Y N k).1
  have eqN:ν=densityLaw (volume:Measure K) (fun k=>g (yn,k)/(∫u:K,g (yn,u))):=
    (VisitTerminalNNormalizationCancellation.actual g (hg.of_le (by simp)) gPos N Y q (Norm N).1 (0:K)).1
  have mQ:Measurable Q:=by
    have fC:Continuous (absScore f):=(hf.log (fun x=>(hf₀ x).ne')).continuous_fderiv (by norm_num)
    have jC:Continuous (fderiv ℝ J):=hJ.continuous_fderiv (by norm_num)
    dsimp only [Q,pos]
    fun_prop
  have eU(k:K):QU (yn,k)=U k+fderiv ℝ J Y q:=by
    have U₀:U k=fderiv ℝ (log ∘ g) (yn,k) ((q,0),0):=
      (VisitTerminalNNormalizationCancellation.actual g (hg.of_le (by simp)) gPos N Y q (Norm N).1 k).2
    have H:=VisitTerminalObservedPositionLift.actual f hf hf₀ n hn (A.symm (yn,k)) q hc
    dsimp only at H
    rw [show A (A.symm (yn,k))=(yn,k) from A.apply_symm_apply _] at H
    have E':(A.symm (yn,k)).1.1=Y:=by
      rw [←eqY, A.apply_symm_apply]
    change absScore f (A.symm (yn,k)).1 (((bc m d).symm (q,0)).1)+
      fderiv ℝ J (A.symm (yn,k)).1.1 q=_
    rw [←H,←U₀,E']
  have mR₀:Measurable R₀:=by dsimp [R₀];fun_prop
  have prob:IsProbabilityMeasure ν:=(VisitTerminalActualNuisanceSlice.actual (pN N) (Norm N).2 Y).1
  have inputs(j:X):Integrable (fun k=>fderiv ℝ (log ∘ pN N) (Y,k) (j,0)) ν:=
    VisitTerminalPaidField.one (VisitTerminalActualNuisanceSlice.position (pN N) (Norm N).2 Y j)
  have pNPos(u:X×K):0<pN N u:=div_pos (gPos _) (Norm N).1
  obtain ⟨a₀,b₀⟩:=VisitTerminalPhysicalWindowScores.actual (pN N) (Norm N).2 pNPos C R₀ mR₀ J
    (hJ.differentiable (by norm_num)) s b χ p h
    (log (HeatEquation.prefactor X (1-s^2)/(HeatEquation.prefactor X 1)^2)) hc₀.1 hc₀.2.1
    (fun y k=>(hc₀.2.2 y N k).2) Y prob (hMass N) (hL N) inputs q o
  have sameU:= (hFibre b χ p h o QU (mQ.comp T₀.symm.measurable)).2
  have sameNormal:= (hFibre b χ p h o
    (fun x=>VisitTerminalPosteriorMixedMass.s b χ p h o q (R (T₀.symm x)))
    (by dsimp [VisitTerminalPosteriorMixedMass.s,VisitTerminalKernelContinuity.sp,
      VisitTerminalRowLikelihood.residual];fun_prop)).2
  have Qeq:QU ∘ T₀=Q:=by funext z;simp only [QU,Function.comp_apply,T₀.symm_apply_apply]
  have req:(fun k=>R (T₀.symm (yn,k)))=R₀:=funext eqR
  have neq:(fun x=>VisitTerminalPosteriorMixedMass.s b χ p h o q (R (T₀.symm x))) ∘ T₀=
    (fun x=>VisitTerminalPosteriorMixedMass.s b χ p h o q (R x)):=by
    funext z
    simp only [Function.comp_apply,T₀.symm_apply_apply]
  rw [Qeq,←eqN,req,show (fun k=>QU (yn,k))=(fun k=>U k+fderiv ℝ J Y q) from funext eU] at sameU
  rw [neq,←eqN,req] at sameNormal
  simp only [eqR] at sameNormal
  exact ⟨sameU.trans a₀,(congrArg (fun t=>⟪q,o⟫_ℝ+t) sameNormal).trans b₀⟩
end
end ColdStartV13.VisitTerminalOriginalScorePosteriorRead
#print axioms ColdStartV13.VisitTerminalOriginalScorePosteriorRead.actual
