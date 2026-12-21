import ColdStartV13.V0808StarCompactGainDerivative
import ColdStartV13.V0808PaidGainHessian
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808StarCompactGainInputs
import ColdStartV13.V0808GainStarNoDirect
import ColdStartV13.V0808GainEndpointPricedNative
import ColdStartV13.VisitGainIntegralFlux
import ColdStartV13.VisitGainPureCancellation
import ColdStartV13.VisitFiniteSparePair
import ColdStartV13.VisitObservedPairIntegrable
import ColdStartV13.VisitRawScoreGainVelocity
import ColdStartV13.VisitPricedGainFlux
import ColdStartV13.VisitUniformGainTail

/-! The chronological physical-length derivative on the original
fixed-length compact observable. The same generic adjoint law used by
the full-tree proof applies, but here the translated center may move,
so its exact Hessian contribution is retained. -/
namespace ColdStartV13.V0808GainChronologicalLengthRate
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size slot not_spare)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total bare)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitNativeTraceRead (atom peek peek_atom)
open ColdStartV13.VisitSparePhysical (precisionGain basis)
open ColdStartV13.V0808GainNativeTangents (compactPath normalization db)
open ColdStartV13.V0808UniformGainColumn (scaledReduction uniformRetained)
open ColdStartV13.VisitCoefficientPhysicalPath (tangent retained retained_mass mass dot)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select select_spare coeff_support)
open ColdStartV13.VisitGainOperatorJet (read_split velCoeffs)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitAmbientGainPDE (raw full)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitChartDivergence (push div)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.VisitMovingGainScore (readL)
open ColdStartV13.VisitNativePairAdjoints (dir)
open ColdStartV13.VisitRawLogPrice (ratio_jet)
open ColdStartV13.VisitTestedScorePrice (reference_ratio)
open ColdStartV13.VisitDensityRatioCalculus (RatioTwo std_ratio_two)
open ColdStartV13.VisitJetPolyPrice (Jet)
open ColdStartV13.VisitStackPriceCalculus (Priced)
open ColdStartV13.VisitStackThirdCalculus (PricedThird)
open ColdStartV13.VisitJointPairAdjoint (purePart bil integrated)
open ColdStartV13.VisitFiniteSparePair (sum_expect Xdir Sdir U)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitComplementDensity (pairDensity stdDensity)
open ColdStartV13.VisitRawScoreGainVelocity (raw_vel_jet)
open ColdStartV13.VisitPricedGainFlux (priced_zero_div)
open ColdStartV13.VisitPricedObservedScore (priced_observed_score)
open ColdStartV13.VisitGainDivergenceCancellation (full_zero)
open ColdStartV13.VisitActualAngularMixed (Z)
open ColdStartV13.V0808GainStarPreshearPayoff (starCoeff pos)
open ColdStartV13.V0808GainEndpointStarMaterial (StarMaterial)
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length baseLaw)
open ColdStartV13.ComparisonMomentStep (beforeNoiseLaw)
open ColdStartV13.ComparisonPhysicalDraws (frozenImpulse)
open ColdStartV13.V0808CanonicalOldLikelihood (canonical)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.ExponentialSquareMoment (HasMoment map_lipschitz)
open ColdStartV13.GibbsCurvature
open scoped Topology RealInnerProductSpace BigOperators
noncomputable section
variable {d p h : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (M p h) d
local notation "S" => State d (M p h)
local notation "N" => (physicalCount p h+size p h)
local notation "j" => Fin.last N

open ColdStartV13.V0808StarCompactGainDerivative (spatial_read spare_read)
open ColdStartV13.VisitTranslatedReferenceHessian (center hess)

def expected (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction p (h+1))
    (v : ℝ) (E : S≃S) (k : Joint X→ℝ) (P : Measure X) (r : ℝ) (D : A→L[ℝ]X)
    (θ : ℝ) : ℝ :=
  let a := retained p (h+1) ζ
  let c := compactPath (h:=h) v a θ
  let f := obs E (raw k c)
  let L := fun y=>Real.log (f y/ref P r D y)
  ∫ y,⟪pos L y,(precisionGain v)⁻¹ • Z k c E y⟫_ℝ
    ∂observed Λ ζ θ v rfl E

def signedRate (ζ : Reduction p (h+1)) (v θ : ℝ) (E : S≃S)
    (k : Joint X→ℝ) (P : Measure X) (r : ℝ) (D : A→L[ℝ]X) (y : S) : ℝ :=
  let a := retained p (h+1) ζ
  let c := compactPath (h:=h) v a θ
  let w := db v (tangent (precisionGain v) (a θ) (bare p (h+1) ζ))
  let α := normalization (h:=h) v a θ
  let L := fun z=>Real.log (obs E (raw k c) z/ref P r D z)
  let W := push E (full k c w)
  ∑ i : Fin d,(bil L W (Xdir N i) (α • Sdir N i) y+bil L W (α • Sdir N i) (Xdir N i) y)

private theorem radius (hg : 1≤p) (ζ : Reduction p (h+1)) {u v : ℝ}
    (hu : u∈Icc (0:ℝ) (1/16)) (hv : 10≤v) :
    0<(precisionGain v)^2-mass (retained p (h+1) ζ u) := by
  have hmass : mass (retained p (h+1) ζ u)≤1/128 :=
    (retained_mass hg ζ u).trans (by
      nlinarith [sq_nonneg (1/16-u),mul_nonneg hu.1 (sub_nonneg.mpr hu.2)])
  linarith only [hmass,(precisionGain_bounds hv).2.1]

private theorem coefficients (hg : 1≤p) (ζ : Reduction p (h+1)) {u v : ℝ}
    (hu : u∈Icc (0:ℝ) (1/16)) (hv : 10≤v) :
    let a := retained p (h+1) ζ
    let c := compactPath (h:=h) v a
    let α := normalization (h:=h) v a
    ContDiffAt ℝ 2 α u ∧ ContDiffAt ℝ 2 (fun θ=>readL (d:=d) (c θ)) u := by
  intro a c α
  let β := precisionGain v
  let ρ := fun θ=>Real.sqrt (β^2-mass (a θ))
  have hR := radius hg ζ hu hv
  have hS (i : Fin (Total p (h+1))) : ContDiffAt ℝ 2 (fun θ=>a θ i) u := by
    change ContDiffAt ℝ 2 (fun θ : ℝ=>θ*bare p (h+1) ζ i) u
    exact contDiffAt_id.mul contDiffAt_const
  have hm : ContDiffAt ℝ 2 (fun θ=>mass (a θ)) u :=
    ContDiffAt.sum (fun i _=>(hS i).pow 2)
  have hρ : ContDiffAt ℝ 2 ρ u := (contDiffAt_const.sub hm).sqrt hR.ne'
  have hf (i : Fin (Total p (h+1)+1)) :
      ContDiffAt ℝ 2 (fun θ=>VisitCoefficientPhysicalPath.full β (a θ) i) u := by
    refine Fin.lastCases ?_ (fun k=>?_) i
    · simpa only [VisitCoefficientPhysicalPath.full,Fin.lastCases_last] using hρ
    · simpa only [VisitCoefficientPhysicalPath.full,Fin.lastCases_castSucc] using hS k
  have hc (i : Fin (M p h)) : ContDiffAt ℝ 2 (fun θ=>c θ i) u :=
    (hf (select i)).div contDiffAt_const (precisionGain_bounds hv).1.ne'
  have hα : ContDiffAt ℝ 2 α u := by
    change ContDiffAt ℝ 2
      (fun θ=>(VisitCoefficientPhysicalPath.full β (a θ) (select (p:=p) (h:=h) j))⁻¹) u
    rw [select_spare]
    simp only [VisitCoefficientPhysicalPath.full,Fin.lastCases_last]
    exact hρ.inv (Real.sqrt_pos.mpr hR).ne'
  refine ⟨hα,?_⟩
  have he : (fun θ=>readL (d:=d) (c θ))=fun θ=>readL (d:=d) 0+velCoeffs (c θ) :=
    funext (fun θ=>read_split (c θ))
  rw [he]
  exact contDiffAt_const.add ((velCoeffs (n:=M p h) (d:=d)).contDiff.contDiffAt.comp u (contDiffAt_pi.mpr hc))

private theorem spare_product (hg : 1≤p) (ζ : Reduction p (h+1)) {u v : ℝ}
    (hu : u∈Icc (0:ℝ) (1/16)) (hv : 10≤v) :
    let a := retained p (h+1) ζ
    let c := compactPath (h:=h) v a
    let α := normalization (h:=h) v a
    α u*c u j=(precisionGain v)⁻¹ := by
  intro a c α
  let β := precisionGain v
  have hz : 0<Real.sqrt (β^2-mass (a u)) := Real.sqrt_pos.mpr (radius hg ζ hu hv)
  change (VisitCoefficientPhysicalPath.full β (a u) (select (p:=p) (h:=h) j))⁻¹*
    (VisitCoefficientPhysicalPath.full β (a u) (select (p:=p) (h:=h) j)/β)=β⁻¹
  rw [select_spare,VisitCoefficientPhysicalPath.full,Fin.lastCases_last,←mul_div_assoc,inv_mul_cancel₀ hz.ne',one_div]

private theorem perpendicular (hg : 1≤p) (ζ : Reduction p (h+1)) {u v : ℝ}
    (hu : u∈Icc (0:ℝ) (1/16)) (hv : 10≤v) :
    let β := precisionGain v
    let a := retained p (h+1) ζ
    let w := tangent β (a u) (bare p (h+1) ζ)
    ∑ i,compactPath v a u i * db v w i=0 := by
  intro β a w
  let I := select (p:=p) (h:=h)
  let m := VisitCoefficientPhysicalPath.full β (a u)
  have hz (i) (hi : i∉Finset.univ.map I) : m i=0 := coeff_support ζ u β i hi
  have hsum : (∑ i,m (I i)*w (I i))=dot m w := by
    calc
      _=∑ i ∈ Finset.univ.map I,m i*w i := (Finset.sum_map _ _ _).symm
      _=dot m w := Finset.sum_subset (Finset.subset_univ _) (fun i _ hi=>by rw [hz i hi,zero_mul])
  have hz₀ : 0<Real.sqrt (β^2-mass (a u)) := Real.sqrt_pos.mpr (radius hg ζ hu hv)
  have hperp : dot m w=0 := by
    unfold dot m w
    rw [Fin.sum_univ_castSucc]
    simp only [VisitCoefficientPhysicalPath.full,tangent,Fin.lastCases_castSucc,Fin.lastCases_last]
    rw [show (∑ i,a u i*bare p (h+1) ζ i)=dot (a u) (bare p (h+1) ζ) from rfl]
    field_simp [hz₀.ne']; ring
  change (∑ i,(m (I i)/β)*(w (I i)/β))=0
  simp only [div_mul_div_comm,←Finset.sum_div,hsum,hperp,zero_div]

def fullRate (ζ : Reduction p (h+1)) (v θ : ℝ) (E : S≃S)
    (k : Joint X→ℝ) (P : Measure X) (r : ℝ) (D : A→L[ℝ]X) (y : S) : ℝ :=
  let a := retained p (h+1) ζ
  let c := compactPath (h:=h) v a θ
  let w := db v (tangent (precisionGain v) (a θ) (bare p (h+1) ζ))
  let α := normalization (h:=h) v a θ
  let L := fun z=>Real.log (obs E (raw k c) z/ref P r D z)
  let W := push E (full k c w)
  ∑ i : Fin d,(dir L (α • Sdir N i) y * hess P r (center D y) (basisDir i) (D (W y).2) +
    bil L W (Xdir N i) (α • Sdir N i) y+bil L W (α • Sdir N i) (Xdir N i) y)

theorem decompose (ζ : Reduction p (h+1)) (v θ : ℝ) (E : S≃S)
    (k : Joint X→ℝ) (P : Measure X) (r : ℝ) (D : A→L[ℝ]X) (y : S) :
    let a := retained p (h+1) ζ
    let c := compactPath (h:=h) v a θ
    let w := db v (tangent (precisionGain v) (a θ) (bare p (h+1) ζ))
    let α := normalization (h:=h) v a θ
    let L := fun z=>Real.log (obs E (raw k c) z/ref P r D z)
    let W := push E (full k c w)
    fullRate ζ v θ E k P r D y=signedRate ζ v θ E k P r D y+
      ∑i : Fin d,dir L (α • Sdir N i) y*hess P r (center D y) (basisDir i) (D (W y).2) := by
  intro a c w α L W
  unfold fullRate signedRate
  simp only [Finset.sum_add_distrib]
  ring

/-- Perform the full integral differentiation and exact pure-term
cancellation on the original compact gain path. The canonical phase
certificate, instantiated below, supplies every analytic input. -/
theorem derivative (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (hΛ : HasMoment Λ)
    (hg : 1≤p) (ζ : Reduction p (h+1)) {v θ : ℝ}
    (hv : 10≤v) (hθ : θ∈Ioo (0:ℝ) (1/16))
    (k f : Joint X→ℝ) (hkF : k=fun x=>f x/stdDensity x)
    (hf : RatioTwo f) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x)
    (hKJ : Jet (fderiv ℝ (Real.log ∘ k)))
    (hK : (momentumObservedLaw Λ (precisionGain v) (Real.sqrt (1-(precisionGain v)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k)
    {B b₀ : ℝ} (hB : 0<B) (hb₀ : 0<b₀) (hTail : ∀x,f x≤B*Real.exp (-b₀*‖x‖^2))
    (E : S≃S) (hE : PricedThird E) (hEI : Priced E.symm) (hI : ContDiff ℝ 3 E.symm)
    (hX : ∀y,(E y).1=y.1) (hS : ∀y,peek j (E y)=peek j y)
    (hShift : ∀y z,E (y+atom j z)=E y+atom j z)
    (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r) (D : A→L[ℝ]X)
    (hD : ∀z,D (atom j z).2=0) :
    let ν := observed Λ ζ θ v rfl E
    HasDerivAt (expected Λ ζ v E k P r D) (∫ y,fullRate ζ v θ E k P r D y ∂ν) θ ∧
      Integrable (fullRate ζ v θ E k P r D) ν := by
  intro ν
  let a := retained p (h+1) ζ
  let β := precisionGain v
  let c := compactPath (h:=h) v a
  let dc := db v (tangent β (a θ) (bare p (h+1) ζ))
  let α := normalization (h:=h) v a
  let U₀ := fun (i : Fin d) (_ : ℝ)=>Xdir (d:=d) N i
  let V₀ := fun (i : Fin d) u=>α u • Sdir (d:=d) N i
  let m := vol d (M p h)
  let g := pairDensity (E:=A) (stdDensity (E:=X))
  let ref₀ := ref P r D
  let Q := fun u=>readL (d:=d) (c u)
  let μ := fun u=>(densityLaw m (raw k (c u))).map E
  let ρ := fun u=>observed Λ ζ u v rfl E
  let f₀ := fun u=>obs E (raw k (c u))
  let L := fun u y=>Real.log (f₀ u y/ref₀ y)
  let W := push E (full k (c θ) dc)
  let : m.IsAddHaarMeasure := by unfold m vol; infer_instance
  have hθ' : θ∈Icc (0:ℝ) (1/16) := ⟨hθ.1.le,hθ.2.le⟩
  have hNear : ∀ᶠ u in 𝓝 θ,u∈Icc (0:ℝ) (1/16) := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with u hu
    exact ⟨hu.1.le,hu.2.le⟩
  have hIso (u : ℝ) (hu : u∈Icc (0:ℝ) (1/16)) :
      (lift (d:=d) (c u)).adjoint.comp (lift (c u))=ContinuousLinearMap.id ℝ X := by
    have hc : c u=column ζ u v := (V0808GainNativeTangents.physical hg ζ hu hv).2.1
    rw [hc]
    exact V0808GainCompactHighScore.Iso.actual hg ζ hu hv
  have hLaw (u : ℝ) (hu : u∈Icc (0:ℝ) (1/16)) : ρ u=densityLaw m (f₀ u) := by
    let one : Icc (0:ℝ) 1 := ⟨1,zero_le_one,le_rfl⟩
    have hOne : scaledReduction ζ one=ζ := by
      funext i
      apply Subtype.ext
      exact one_mul _
    have hDensity := (V0808AuxUniformExactDensity.actual Λ hg ζ hu hv one E hE.smooth hI k hk hkP hK).2.1
    have hcol : compactPath (h:=h) v (uniformRetained ζ u) one=column ζ u v := by
      rw [(V0808GainNativeTangents.auxiliary hg ζ hu hv one).2.1,hOne]
    change observed Λ (scaledReduction ζ one) u v rfl E=densityLaw m
      (obs E (raw k (compactPath (h:=h) v (uniformRetained ζ u) one))) at hDensity
    rw [hOne,hcol] at hDensity
    have hc : c u=column ζ u v := (V0808GainNativeTangents.physical hg ζ hu hv).2.1
    change observed Λ ζ u v rfl E=densityLaw m (obs E (raw k (c u)))
    rw [hc]
    exact hDensity
  have hμLaw (u : ℝ) (hu : u∈Icc (0:ℝ) (1/16)) : μ u=ρ u := by
    obtain ⟨hC,hP⟩ := ColdStartV13.VisitAmbientGainPDE.raw_jets k hk hkP (c u)
    exact ((VisitFullArrayChart.positive_C2_density_of_chart m E hE.smooth hI _ hC hP).1).trans (hLaw u hu).symm
  have hRaw (u : ℝ) (hu : u∈Icc (0:ℝ) (1/16)) : RatioTwo (raw k (c u)) := by
    rw [hkF]
    exact V0808StarCompactGainInputs.raw_ratio f hf (c u) (hIso u hu)
  have hMom (u : ℝ) (hu : u∈Icc (0:ℝ) (1/16)) : HasMoment (densityLaw m (raw k (c u))) :=
    V0808StarCompactGainInputs.raw_moment Λ hΛ k hk hkP (c u) (hIso u hu) β hK
  have hgR : RatioTwo g :=
    ((std_ratio_two (E:=X)).comp_linear (fst ℝ X A)).prod
      ((std_ratio_two (E:=A)).comp_linear (snd ℝ X A))
  have hRef : RatioTwo ref₀ := reference_ratio P hr D
  obtain ⟨hα,hQC⟩ := coefficients (d:=d) hg ζ hθ' hv
  have hVu (i : Fin d) : ContDiffAt ℝ 1 (V₀ i) θ :=
    (hα.of_le (by norm_num)).smul contDiffAt_const
  have hVd (i : Fin d) : deriv (V₀ i) θ=deriv α θ • Sdir N i :=
    ((hα.differentiableAt (by norm_num)).hasDerivAt.smul_const _).deriv
  have hDc : ∀i,HasDerivAt (fun u=>c u i) (dc i) θ :=
    (V0808GainNativeTangents.physical hg ζ hθ' hv).2.2
  have hPerp : ∑ i,c θ i*dc i=0 :=
    perpendicular hg ζ hθ' hv
  have hCancel : deriv α θ*c θ j+α θ*dc j=0 := by
    have h := (hα.differentiableAt (by norm_num)).hasDerivAt.mul (hDc j)
    have he : (fun u=>α u*c u j)=ᶠ[𝓝 θ] (fun _=>β⁻¹) :=
      hNear.mono (fun u hu=>spare_product hg ζ hu hv)
    exact h.unique ((hasDerivAt_const θ β⁻¹).congr_of_eventuallyEq he)
  obtain ⟨K,k₀,hK₀,hk₀,hTop⟩ := VisitUniformGainTail.uniform_tail (E:=A) f hB hb₀ hTail
  have hh : ∀ᶠ u in 𝓝 θ,∀x,g x*k (Q u x)≤K*Real.exp (-k₀*‖x‖^2) :=
    hNear.mono (fun u hu x=>by rw [hkF]; exact hTop (lift (c u)) (hIso u hu) x)
  have hRaw₀ := hRaw θ hθ'
  have hRawJ := ratio_jet hRaw₀
  have hVel := raw_vel_jet k hk hkP (c θ) dc (hIso θ hθ') hRawJ
  obtain ⟨hW,hDiv⟩ := priced_zero_div E hE hEI hI _
    hVel (full_zero k hk hkP c dc θ hDc hPerp)
  have hObs := priced_observed_score E hE hEI hI (raw k (c θ))
    (hRaw₀.smooth.differentiable (by norm_num)) hRaw₀.pos hRawJ
  obtain ⟨_,_,hPrice⟩ := hE.price
  have hMμ : HasMoment (μ θ) := map_lipschitz hPrice.lip (hMom θ hθ')
  have hPDE : ∀ y,HasDerivAt (fun u=>Real.log (f₀ u y))
      (-div W y-fderiv ℝ (Real.log ∘ f₀ θ) y (W y)) θ :=
    ColdStartV13.VisitAmbientGainPDE.observed_gain_strong k hk hkP c dc θ hDc hPerp E
      (hE.smooth.of_le (by norm_num)) (hI.of_le (by norm_num))
  let H := fun (i : Fin d) y=>dir (L θ) (V₀ i θ) y*hess P r (center D y) (basisDir i) (D (W y).2)
  let Qi := fun (i : Fin d) y=>H i y+bil (L θ) W (U₀ i θ) (V₀ i θ) y+
    bil (L θ) W (V₀ i θ) (U₀ i θ) y
  let F := fun (i : Fin d) u y=>dir (L u) (U₀ i u) y*dir (L u) (V₀ i u) y
  have ho := VisitFullArrayChart.positive_C2_density_of_chart m E hE.smooth hI _
    hRaw₀.smooth hRaw₀.pos
  have hMf : HasMoment (densityLaw m (f₀ θ)) := ho.1 ▸ hMμ
  let : IsFiniteMeasure (densityLaw m (f₀ θ)) := VisitNativeObservedMoment.finite_of_moment hMf
  have hPure (i : Fin d) (y : S) :
      purePart (L θ) ref₀ W (U₀ i θ) 0 (V₀ i θ) (deriv α θ • Sdir N i) y=H i y := by
    have hc := VisitGainPureCancellation.point P hr D k hk hkP (c θ) dc E hE.smooth hI j
      hD hS hShift hX hCancel (E.symm y) (basisDir i)
    dsimp only at hc
    rw [Equiv.apply_symm_apply] at hc
    change purePart (L θ) ref₀ W (U₀ i θ) 0 (V₀ i θ) (deriv α θ • Sdir N i) y=_
      at hc
    exact hc
  have hInt (i : Fin d) : Integrable (Qi i) (μ θ) := by
    have ht := (integrated m (f₀ θ) ref₀ W (ho.2.1.of_le (by norm_num)) ho.2.2 hRef hObs hW hDiv hMf
      (U₀ i θ) 0 (V₀ i θ) (deriv α θ • Sdir N i)).2.1
    change Integrable (fun y=>purePart (L θ) ref₀ W (U₀ i θ) 0 (V₀ i θ)
      (deriv α θ • Sdir N i) y+bil (L θ) W (U₀ i θ) (V₀ i θ) y+
      bil (L θ) W (V₀ i θ) (U₀ i θ) y) (densityLaw m (f₀ θ)) at ht
    have hμo : μ θ=densityLaw m (f₀ θ) := ho.1
    rw [hμo]
    simpa only [hPure i,Qi] using ht
  have hEach (i : Fin d) :
      HasDerivAt (fun u=>∫y,F i u y ∂μ u) (∫y,Qi i y ∂μ θ) θ ∧
      Integrable (Qi i) (μ θ) ∧ ∀ᶠ u in 𝓝 θ,Integrable (F i u) (μ u) := by
    have hx := VisitGainIntegralFlux.combined m E hE hEI hI g ref₀ hgR hRef k hk hkP hKJ
      Q (U₀ i) (V₀ i) θ hQC contDiffAt_const (hVu i) hK₀.le hk₀ hh W hW hDiv hObs hMμ hPDE
    change HasDerivAt (fun u=>∫y,F i u y ∂μ u)
      (∫y,purePart (L θ) ref₀ W (U₀ i θ) (deriv (U₀ i) θ) (V₀ i θ) (deriv (V₀ i) θ) y+
        bil (L θ) W (U₀ i θ) (V₀ i θ) y+bil (L θ) W (V₀ i θ) (U₀ i θ) y ∂μ θ) θ at hx
    refine ⟨?_,hInt i,?_⟩
    · have hUd : deriv (U₀ i) θ=0 := (hasDerivAt_const θ (Xdir (d:=d) N i)).deriv
      simpa only [hUd,hVd i,hPure i,Qi] using hx
    · exact hNear.mono (fun u hu=>VisitObservedPairIntegrable.score_pair m E hE hEI hI _ _
        (hRaw u hu) hRef (hMom u hu) (U₀ i u) (V₀ i u))
  have hFin := sum_expect μ F Qi θ hEach
  have hPair : (expected Λ ζ v E k P r D) =ᶠ[𝓝 θ] (fun u=>∫y,∑i,F i u y ∂μ u) := by
    filter_upwards [hNear] with u hu
    change (∫ y,⟪pos (L u) y,β⁻¹ • Z k (c u) E y⟫_ℝ ∂ρ u)=_
    rw [←hμLaw u hu]
    apply integral_congr_ae
    apply ae_of_all
    intro y
    change ⟪pos (L u) y,β⁻¹ • Z k (c u) E y⟫_ℝ=∑i,F i u y
    rw [←spatial_read (L u) y,←spare_read P hr D k hk hkP (c u) E hE.smooth hI hD hS hShift
      (α u) β (spare_product hg ζ hu hv) y]
    exact VisitFiniteSparePair.pairing (L u) (α u) y
  have hVal : (fun y=>∑i,Qi i y)=fullRate ζ v θ E k P r D := rfl
  have hν : μ θ=ν := hμLaw θ hθ'
  refine ⟨(hFin.congr_of_eventuallyEq hPair).congr_deriv ?_,?_⟩
  · rw [hν,hVal]
  · rw [←hν,←hVal]
    exact integrable_finsetSum _ (fun i _=>hInt i)

/-- The exact original canonical likelihood on the fixed,
already selected chronological chart. -/
theorem actual (C : Data d) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (step : ℕ) (ζ : Reduction C.p (h+1))
    {v θ r : ℝ} (hv : 10≤v) (hθ : θ∈Ioo (0:ℝ) (1/16))
    (hr : 0<r) (E : State d (M C.p h)≃State d (M C.p h))
    (hE : PricedThird E) (hEI : Priced E.symm) (hI : ContDiff ℝ 3 E.symm)
    (hX : ∀y,(E y).1=y.1)
    (hS : ∀y,peek (Fin.last (physicalCount C.p h+size C.p h)) (E y)=
      peek (Fin.last (physicalCount C.p h+size C.p h)) y)
    (hShift : ∀y z,E (y+atom (Fin.last (physicalCount C.p h+size C.p h)) z)=
      E y+atom (Fin.last (physicalCount C.p h+size C.p h)) z)
    (D : ArraySpace (M C.p h) d→L[ℝ]X)
    (hD : ∀z,D (atom (Fin.last (physicalCount C.p h+size C.p h)) z).2=0) :
    let Λ := phaseLaw C.frame h ξ history (step+1)
    letI := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
    let ℓ := length (history step).1 (history step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ history step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (history step).1 (history step).2)
    let k := canonical P ℓ ξ v
    let μ := V0808PaidGainHessian.prior C
    let ν := observed Λ ζ θ v rfl E
    HasDerivAt (expected Λ ζ v E k μ r D)
      (∫ y,fullRate ζ v θ E k μ r D y ∂ν) θ ∧
      Integrable (fullRate ζ v θ E k μ r D) ν := by
  intro Λ ℓ P k μ ν
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
  let : IsProbabilityMeasure μ := V0808PaidGainHessian.prior_probability C
  obtain ⟨f,hEq,hf,hLaw,hk,hkp,hkJ,B,b₀,hB,hb₀,hTop⟩ :=
    V0808StarCompactGainInputs.phase C.frame h hξ history step hv
  exact derivative Λ (phaseLaw_hasMoment C.frame h ξ history (step+1)).2 C.p1 ζ hv hθ
    k f hEq hf hk hkp hkJ hLaw hB hb₀ hTop E hE hEI hI hX hS hShift μ hr D hD

end
end ColdStartV13.V0808GainChronologicalLengthRate
#assert_standard_axioms ColdStartV13.V0808GainChronologicalLengthRate.derivative
#assert_standard_axioms ColdStartV13.V0808GainChronologicalLengthRate.decompose
#assert_standard_axioms ColdStartV13.V0808GainChronologicalLengthRate.actual
