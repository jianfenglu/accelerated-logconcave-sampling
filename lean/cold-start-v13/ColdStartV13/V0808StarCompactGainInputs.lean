import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808AuxUniformExactDensity
import ColdStartV13.V0808GainCompactHighScore
import ColdStartV13.V0808CanonicalOldLikelihood
import ColdStartV13.VisitObservedPhaseSecond
import ColdStartV13.VisitUniformGainTail
import ColdStartV13.VisitGainOperatorJet
import ColdStartV13.VisitTestedScorePrice

/-! Analytic ports of the original compact full-tree gain path. The
Gaussian envelope uses the same normalized physical read, including the
compensated spare. It is uniform in the admissible gain, not a bound on
a new surrogate measure. -/
namespace ColdStartV13.V0808StarCompactGainInputs
open Filter Set MeasureTheory ProbabilityTheory ContinuousLinearMap WithLp
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select select_spare)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.V0808GainNativeTangents (compactPath normalization db)
open ColdStartV13.V0808UniformGainColumn (uniformRetained uniformDirection scaledReduction)
open ColdStartV13.VisitCoefficientPhysicalPath (full mass tangent retained_mass)
open ColdStartV13.VisitSparePhysical (precisionGain)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitMovingGainScore (readL)
open ColdStartV13.VisitGainOperatorJet (read_split velCoeffs)
open ColdStartV13.VisitComplementDensity (pairDensity stdDensity stdDensity_contDiff stdDensity_pos)
open ColdStartV13.VisitComplementCoordinates (Complement)
open ColdStartV13.VisitFullArrayChart (coordinates)
open ColdStartV13.VisitAmbientGaussianBounds (ambient_factor)
open ColdStartV13.VisitRawFullDensity (fixed_ambient_density)
open ColdStartV13.VisitDensityRatioCalculus (RatioTwo std_ratio_two)
open ColdStartV13.VisitJetPolyPrice (Jet)
open ColdStartV13.VisitRawLogPrice (ratio_jet)
open ColdStartV13.VisitTestedScorePrice (relative_jet)
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw physical_observation_variance)
open ColdStartV13.VisitObservedPhaseDensityEnvelope (observationWhiteEquiv)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw length length_pos baseLaw)
open ColdStartV13.ComparisonMomentStep (beforeNoiseLaw)
open ColdStartV13.ComparisonTableTree (Frame)
open ColdStartV13.ComparisonPhysicalDraws (frozenImpulse)
open ColdStartV13.V0808CanonicalOldLikelihood (canonical canonical_eq)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open scoped BigOperators Topology
noncomputable section
variable {d p h rows : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "A" => ArraySpace (M p h) d
local notation "S" => State d (M p h)
local notation "j" => Fin.last (physicalCount p h+size p h)

def allowed (x : ℝ) : Icc (0:ℝ) 1 :=
  ⟨max 0 (min 1 x),le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem allowed_eq {x : ℝ} (hx : x∈Icc (0:ℝ) 1) : (allowed x : ℝ)=x :=
  (congrArg (max (0:ℝ)) (min_eq_right hx.2)).trans (max_eq_right hx.1)

theorem radius (hg : 1≤p) (ζ : Reduction p (h+1)) {s u v : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hv : 10≤v) (hu : u∈Icc (0:ℝ) 1) :
    0<(precisionGain v)^2-mass (uniformRetained ζ s u) := by
  have hh := (retained_mass hg (scaledReduction ζ (⟨u,hu⟩ : Icc (0:ℝ) 1)) s)
  rw [←V0808UniformGainColumn.literal ζ s (⟨u,hu⟩ : Icc (0:ℝ) 1)] at hh
  have hm : mass (uniformRetained ζ s u)≤1/128 :=
    hh.trans (by nlinarith only [hs.1,hs.2,mul_nonneg hs.1 (sub_nonneg.mpr hs.2)])
  linarith only [hm,(precisionGain_bounds hv).2.1]

private theorem retained_smooth (ζ : Reduction p (h+1)) (s u : ℝ) (i : Fin (Total p (h+1))) :
    ContDiffAt ℝ 2 (fun v=>uniformRetained ζ s v i) u := by
  refine Fin.cases ?_ (fun k=>?_) i
  · simpa only [uniformRetained,Fin.cases_zero] using
      (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : ℝ=>s) u)
  · let L : ℝ→L[ℝ]ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight (uniformDirection ζ s k.succ)
    have hL : ContDiffAt ℝ 2 (fun θ : ℝ=>L θ) u := L.contDiff.contDiffAt
    simpa only [uniformRetained,Fin.cases_succ,L,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply,smul_eq_mul] using hL

theorem coefficients (hg : 1≤p) (ζ : Reduction p (h+1)) {s u v : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hv : 10≤v) (hu : u∈Icc (0:ℝ) 1) :
    let a := uniformRetained ζ s
    let c := compactPath (h:=h) v a
    let α := normalization (h:=h) v a
    (∀i,ContDiffAt ℝ 2 (fun θ=>c θ i) u) ∧ ContDiffAt ℝ 2 α u ∧
      ContDiffAt ℝ 2 (fun θ=>readL (d:=d) (c θ)) u := by
  intro a c α
  let β := precisionGain v
  let ρ := fun θ=>Real.sqrt (β^2-mass (a θ))
  have hR := radius hg ζ hs hv hu
  have hm : ContDiffAt ℝ 2 (fun θ=>mass (a θ)) u :=
    ContDiffAt.sum (fun i _=>(retained_smooth ζ s u i).pow 2)
  have hρ : ContDiffAt ℝ 2 ρ u := (contDiffAt_const.sub hm).sqrt hR.ne'
  have hf (i : Fin (Total p (h+1)+1)) : ContDiffAt ℝ 2 (fun θ=>full β (a θ) i) u := by
    refine Fin.lastCases ?_ (fun k=>?_) i
    · simpa only [full,Fin.lastCases_last] using hρ
    · simpa only [full,Fin.lastCases_castSucc] using retained_smooth ζ s u k
  have hc (i : Fin (M p h)) : ContDiffAt ℝ 2 (fun θ=>c θ i) u :=
    (hf (select i)).div contDiffAt_const (precisionGain_bounds hv).1.ne'
  have hα : ContDiffAt ℝ 2 α u := by
    change ContDiffAt ℝ 2 (fun θ=>(full β (a θ) (select (p:=p) (h:=h) j))⁻¹) u
    rw [select_spare]
    simp only [full,Fin.lastCases_last]
    exact hρ.inv (Real.sqrt_pos.mpr hR).ne'
  refine ⟨hc,hα,?_⟩
  have he : (fun θ=>readL (d:=d) (c θ))=fun θ=>readL (d:=d) 0+velCoeffs (c θ) :=
    funext (fun θ=>read_split (c θ))
  rw [he]
  exact contDiffAt_const.add ((velCoeffs (n:=M p h) (d:=d)).contDiff.contDiffAt.comp u (contDiffAt_pi.mpr hc))

theorem spare_product (hg : 1≤p) (ζ : Reduction p (h+1)) {s u v : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hv : 10≤v) (hu : u∈Icc (0:ℝ) 1) :
    let a := uniformRetained ζ s
    let c := compactPath (h:=h) v a
    let α := normalization (h:=h) v a
    α u*c u j=(precisionGain v)⁻¹ := by
  intro a c α
  let β := precisionGain v
  have hz : 0<Real.sqrt (β^2-mass (a u)) := Real.sqrt_pos.mpr (radius hg ζ hs hv hu)
  change (full β (a u) (select (p:=p) (h:=h) j))⁻¹*
    (full β (a u) (select (p:=p) (h:=h) j)/β)=β⁻¹
  rw [select_spare,full,Fin.lastCases_last,←mul_div_assoc,inv_mul_cancel₀ hz.ne',one_div]

/-- The Stock actual phase keeps its concrete canonical likelihood. -/
theorem phase (F : Frame rows q L X) (n : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (step : ℕ) {v : ℝ} (hv : 10≤v) :
    let Λ := phaseLaw F n ξ history (step+1)
    let β := precisionGain v
    let ℓ := length (history step).1 (history step).2
    let P := beforeNoiseLaw (phaseLaw F n ξ history step) (baseLaw rows (n+1) d) ℓ
      (frozenImpulse F n (history step).1 (history step).2)
    let k := canonical P ℓ ξ v
    ∃ f : Joint X→ℝ, k=(fun x=>f x/stdDensity x) ∧
      RatioTwo f ∧
      (momentumObservedLaw Λ β (Real.sqrt (1-β^2))).map (WithLp.toLp 2)=
        densityLaw (stdGaussian (Joint X)) k ∧
      ContDiff ℝ 2 k ∧ (∀x,0<k x) ∧ Jet (fderiv ℝ (Real.log ∘ k)) ∧
      ∃ C a : ℝ, 0<C ∧ 0<a ∧ ∀x,f x≤C*Real.exp (-a*‖x‖^2) := by
  intro Λ β ℓ P k
  have hb := precisionGain_bounds hv
  have hβ : β≤1 := (sq_le_sq₀ hb.1.le zero_le_one).mp (by simpa only [one_pow] using hb.2.2)
  have hη := (physical_observation_variance hξ hb.1.le hβ).1
  have hℓ := length_pos (history step).1 (history step).2
  let T := observationWhiteEquiv (E:=X) hℓ hη
  let η := Real.sqrt (1-β^2/(1+ξ))
  let ρ := P.map (VisitObservedPhaseWhite.latentWhite ℓ ξ β η)
  let f := fun x : Joint X=>abs T.toContinuousLinearMap.det * HeatEquation.density ρ 1 (T x)
  have hk : k=(fun x=>f x/stdDensity x) := canonical_eq P hℓ hη
  have hR : RatioTwo f :=
    (VisitObservedPhaseSecond.actual_observed_second_ratio F n hξ history step hb.1.le hβ).2
  obtain ⟨hkC,hkP,hLaw⟩ := (V0808CanonicalOldLikelihood.actual F n hξ history step).2 v hv
  obtain ⟨C,a,_,_,hC,ha,_,_,hTop,_⟩ :=
    (VisitObservedPhaseTwoSided.actual_observed_two_sided F n hξ history step hb.1.le hβ).2.2.2.2
  have hJ : Jet (fderiv ℝ (Real.log ∘ k)) := by
    rw [hk]
    exact relative_jet f stdDensity (hR.smooth.differentiable (by norm_num))
      (std_ratio_two.smooth.differentiable (by norm_num)) hR.pos stdDensity_pos
      (ratio_jet hR) (ratio_jet std_ratio_two)
  exact ⟨f,hk,hR,hLaw,hkC,hkP,hJ,C,a,hC,ha,hTop⟩

/-- The compact raw ratio is the exact product of the observed phase
Haar density and the same Gaussian complement in native coordinates. -/
theorem raw_ratio (f : Joint X→ℝ) (hf : RatioTwo f)
    (c : Fin (M p h)→ℝ) (hQ : (lift (d:=d) c).adjoint.comp (lift c)=ContinuousLinearMap.id ℝ X) :
    RatioTwo (raw (fun y=>f y/stdDensity y) c) := by
  let Q := lift (d:=d) c
  let B := Complement Q
  let J := Joint X
  obtain ⟨C,hC,he⟩ := ambient_factor Q hQ f
  have hF : RatioTwo (pairDensity (E:=B) f) :=
    (hf.comp_linear (fst ℝ J B)).prod
      ((std_ratio_two (E:=B)).comp_linear (snd ℝ J B))
  have hh := (RatioTwo.const _ hC).prod (hF.comp_linear (coordinates Q hQ).toContinuousLinearMap)
  convert hh using 1
  exact funext he

theorem raw_moment (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (hΛ : HasMoment Λ)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x)
    (c : Fin (M p h)→ℝ) (hQ : (lift (d:=d) c).adjoint.comp (lift c)=ContinuousLinearMap.id ℝ X)
    (β : ℝ)
    (hK : (momentumObservedLaw Λ β (Real.sqrt (1-β^2))).map (WithLp.toLp 2)=
      densityLaw (stdGaussian (Joint X)) k) :
    HasMoment (densityLaw (vol d (M p h)) (raw k c)) := by
  let Q := lift (d:=d) c
  let T := readL (d:=d) c
  obtain ⟨hprob,hMom⟩ := VisitMovingGainMoment.observed_law_hasMoment Λ hΛ β (Real.sqrt (1-β^2))
  let : IsProbabilityMeasure (densityLaw (stdGaussian (Joint X)) k) := hK ▸ hprob
  have hm := VisitMovingGainMoment.raw_hasMoment Q hQ k hk.continuous.measurable (hK ▸ hMom)
  change HasMoment (densityLaw ((stdGaussian X).prod (stdGaussian A)) (k ∘ T)) at hm
  have h := (fixed_ambient_density (k ∘ T) (hk.comp T.contDiff) (fun x=>hkP (T x))).1
  exact h ▸ hm

end
end ColdStartV13.V0808StarCompactGainInputs
#assert_standard_axioms ColdStartV13.V0808StarCompactGainInputs.phase
#assert_standard_axioms ColdStartV13.V0808StarCompactGainInputs.coefficients
#assert_standard_axioms ColdStartV13.V0808StarCompactGainInputs.spare_product
#assert_standard_axioms ColdStartV13.V0808StarCompactGainInputs.raw_ratio
#assert_standard_axioms ColdStartV13.V0808StarCompactGainInputs.raw_moment
#print axioms ColdStartV13.V0808StarCompactGainInputs.phase
