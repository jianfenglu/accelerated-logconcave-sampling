import ColdStartV13.V0806SeedInput
import ColdStartV13.V0806InitialAllDensityJets
import ColdStartV13.VisitStackAuxiliaryFixedLengthDensity
import ColdStartV13.VisitTerminalSameDensityTame
import ColdStartV13.StandardAxiomAudit

/-! The real deterministic retained law at each s, including both endpoints.
The compact coefficient, input likelihood, observed chart and positive Haar
density are kept fixed throughout; the old sampled-length law is not used. -/
namespace ColdStartV13.V0806FixedLengthRegularity
open Real Set MeasureTheory ProbabilityTheory WithLp ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity VisitJointPhaseWhite VisitObservedPhaseWhite
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open VisitStackAuxiliaryFullLabels (M)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed wide take measurable_take)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthDensity (raw_density)
open VisitSparePhysical (precisionGain)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open VisitMovingGainScore (readL)
open VisitAmbientGainPDE (raw)
open VisitChartContinuity (obs)
open VisitComplementDensity VisitRawFullDensity
open VisitStackPrechartLogProduct VisitStackPolynomialLogTransport
open VisitStackBoundedJetLinear (linear)
open VisitTerminalAllNodeFiniteJets (FiniteJet)
open VisitFiniteGaussianProjection (TameRatio)
open RelativeDeBruijn (densityLaw)
open scoped ContDiff ENNReal
noncomputable section

private def GaussianData {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] (f : S→ℝ) : Prop :=
  (∃ D > (0:ℝ),∀ x,‖fderiv ℝ f x‖≤D*(1+‖x‖)*f x) ∧
  ∃ U a L b : ℝ, 0<U ∧ 0<a ∧ 0<L ∧ 0<b ∧
    (∀ x,f x≤U*exp (-a*‖x‖^2)) ∧ ∀ x,L*exp (-b*‖x‖^2)≤f x

private theorem positive_phase {d : ℕ} (C : Data d) (h : ℕ)
    (history : ℕ→ℝ×ℝ) (j : ℕ) {p : ℝ} (hp : 10≤p) :
    let ξ := Precision.ξ C.A C.k C.κ
    let Λ := phaseLaw C.frame h ξ history j
    let β := precisionGain p
    ∃ f : Joint (Space d)→ℝ,
      (momentumObservedLaw Λ β (√(1-β^2))).map (toLp 2)=densityLaw volume f ∧
      (∀ x,0<f x) ∧ ContDiff ℝ 2 f ∧ GaussianData f ∧
      ContDiff ℝ ω (log ∘ f) ∧ ∀ n,PolyJets (log ∘ f) n (n+1) := by
  cases j with
  | zero =>
    intro ξ Λ β
    let Y := Joint (Space d)
    let f := stdDensity (E:=Y)
    let A := gaussConstant (E:=Y)
    have ha : 0 < A := by unfold A gaussConstant; positivity [Real.pi_pos]
    have lm : (momentumObservedLaw Λ β (√(1-β^2))).map (toLp 2)=densityLaw volume f := by
      have hm := (V0806SeedInput.actual C h history).2 p hp
      change (momentumObservedLaw Λ β (√(1-β^2))).map (toLp 2)=
        densityLaw (stdGaussian Y) (fun _=>1) at hm
      calc
        _ = densityLaw (stdGaussian Y) (fun _=>1) := hm
        _ = stdGaussian Y := by simp [densityLaw]
        _ = densityLaw volume f := stdGaussian_eq_densityLaw
    have lf : log ∘ f = gaussLog := by
      funext y
      change log (stdDensity y)=gaussLog y
      rw [stdDensity_exp_log,log_exp]
    have eq (y : Y) : f y=A*exp (-(1/2:ℝ)*‖y‖^2) := by
      change A*exp (-‖y‖^2/2)=A*exp (-(1/2:ℝ)*‖y‖^2)
      rw [show -‖y‖^2/2=-(1/2:ℝ)*‖y‖^2 by ring]
    refine ⟨f,lm,stdDensity_pos,stdDensity_contDiff,?_,?_,?_⟩
    · refine ⟨⟨1,zero_lt_one,?_⟩,A,1/2,A,1/2,ha,by norm_num,ha,by norm_num,?_,?_⟩
      · intro y
        refine (stdDensity_gradient_ratio y).trans ?_
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (stdDensity_pos y).le
      · intro y
        simp only [eq,le_refl]
      · intro y
        simp only [eq,le_refl]
    · rw [lf]
      exact gaussLogAnalytic
    · rw [lf]
      intro n
      obtain ⟨K,hK,hB⟩ := gaussLog_jet (E:=Y) n
      refine ⟨K,hK,fun i hi hi' x=>(hB i hi hi' x).trans ?_⟩
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [norm_nonneg x])
        (by omega : 1≤n+1)) (zero_le_one.trans hK)
  | succ i =>
    intro ξ Λ β
    have hξ : 0<ξ := (VisitPostChartClockRank.parameters C.hA (zero_le_one.trans C.hk) C.hku).2.1
    have hβ₀ : 0≤β := (precisionGain_bounds hp).1.le
    have hβ₁ : β≤1 := (sq_le_sq₀ hβ₀ zero_le_one).1 (by
      simpa only [one_pow] using (precisionGain_bounds hp).2.2)
    obtain ⟨f,hf,hpos,hω,hJ⟩ := V0806FiniteInputLogJets.joint C.frame h hξ history i hβ₀ hβ₁
    have hcω : ContDiff ℝ ω f := by
      rw [show f=(fun y=>exp (log (f y))) from funext (fun y=>(exp_log (hpos y)).symm)]
      exact hω.exp
    have data : ∃ g : Joint (Space d)→ℝ,
        (momentumObservedLaw Λ β (√(1-β^2))).map (toLp 2)=densityLaw volume g ∧
        ContDiff ℝ 2 g ∧ (∀ y,0<g y) ∧ GaussianData g := by
      obtain ⟨hφ,h₂,hP,hD,hG⟩ :=
        VisitObservedPhaseTwoSided.actual_observed_two_sided C.frame h hξ history i hβ₀ hβ₁
      exact ⟨_,hφ,h₂,hP,hD,hG⟩
    obtain ⟨g,hg,hgc,hgp,hG⟩ := data
    have same := V0806InitialAllDensityJets.unique_density (volume : Measure (Joint (Space d))) f g
      hcω.continuous hgc.continuous (fun y=>(hpos y).le) (fun y=>(hgp y).le) (hf.symm.trans hg)
    exact ⟨f,hf,hpos,hcω.of_le (by simp),same.symm ▸ hG,hω,hJ⟩

private theorem grow {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {f : S→ℝ} {n a b : ℕ} (h : PolyJets f n a) (hab : a≤b) : PolyJets f n b := by
  obtain ⟨K,hK,hB⟩ := h
  refine ⟨K,hK,fun i hi hi' x=>(hB i hi hi' x).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [norm_nonneg x]) hab)
    (zero_le_one.trans hK)

private theorem polyPlus {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {f g : S→ℝ} (hf : ContDiff ℝ ω f) (hg : ContDiff ℝ ω g) {n m : ℕ}
    (hf' : PolyJets f n m) (hg' : PolyJets g n m) : PolyJets (f+g) n m := by
  obtain ⟨K,hK,hF⟩ := hf'
  obtain ⟨L,hL,hG⟩ := hg'
  refine ⟨K+L,by linarith,?_⟩
  intro i hi hn x
  rw [iteratedFDeriv_add (hf.of_le (by simp)) (hg.of_le (by simp)),add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hF i hi hn x) (hG i hi hn x))

private theorem polyMinus {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {f g : S→ℝ} (hf : ContDiff ℝ ω f) (hg : ContDiff ℝ ω g) {n m : ℕ}
    (hf' : PolyJets f n m) (hg' : PolyJets g n m) : PolyJets (f-g) n m := by
  obtain ⟨K,hK,hF⟩ := hf'
  obtain ⟨L,hL,hG⟩ := hg'
  refine ⟨K+L,by linarith,?_⟩
  intro i hi hn x
  rw [iteratedFDeriv_sub (hf.of_le (by simp)) (hg.of_le (by simp)),add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hF i hi hn x) (hG i hi hn x))

private theorem relative_eq {d : ℕ} (f k : Joint (Space d)→ℝ)
    (hC : ContDiff ℝ 2 f) (hk : ContDiff ℝ 2 k) (hf : ∀ y,0<f y) (hpos : ∀ y,0<k y)
    (hSame : densityLaw volume f=densityLaw (stdGaussian (Joint (Space d))) k) :
    ∀ y, k y=f y/stdDensity y := by
  have hRel : densityLaw (stdGaussian (Joint (Space d))) k=
      densityLaw volume (fun y=>stdDensity y*k y) := by
    rw [stdGaussian_eq_densityLaw]
    unfold densityLaw
    rw [←withDensity_mul _ stdDensity_contDiff.continuous.measurable.ennreal_ofReal hk.continuous.measurable.ennreal_ofReal]
    congr 1
    funext y
    exact (ENNReal.ofReal_mul (stdDensity_pos y).le).symm
  have eq := V0806InitialAllDensityJets.unique_density (volume : Measure (Joint (Space d))) f
    (fun y=>stdDensity y*k y) hC.continuous (stdDensity_contDiff.continuous.mul hk.continuous)
    (fun y=>(hf y).le) (fun y=>(mul_pos (stdDensity_pos y) (hpos y)).le) (hSame.trans hRel)
  intro y
  apply (eq_div_iff (stdDensity_pos y).ne').2
  rw [mul_comm, congrFun eq y]

-- Work in a generic Euclidean padded array; the isometry on the original
-- fixed-length column is supplied by FixedLengthIsometry.actual.
set_option maxHeartbeats 900000 in
private theorem tame {d n : ℕ} (b : Fin n→ℝ) (f k : Joint (Space d)→ℝ)
    (hQ : (lift (d:=d) b).adjoint.comp (lift (d:=d) b)=ContinuousLinearMap.id ℝ (Space d))
    (hC : ContDiff ℝ 2 f) (hf : ∀ y,0<f y) (hG : GaussianData f)
    (hRaw : ContDiff ℝ 2 (raw k b)) (hkEq : ∀y,k y=f y/stdDensity y) :
    TameRatio (raw k b) 1 := by
  let S := State d n
  let Q := lift (d:=d) b
  obtain ⟨⟨D,hD,hR⟩,U,a,L,c,hU,ha,hL,hc,hUp,hLow⟩ := hG
  have same : (fun z:S=>pairDensity stdDensity z*
      (f (toLp 2 (z.1,Q.adjoint z.2))/stdDensity (toLp 2 (z.1,Q.adjoint z.2))))=raw k b := by
    funext z
    change pairDensity stdDensity z*(f (toLp 2 (z.1,Q.adjoint z.2))/stdDensity (toLp 2 (z.1,Q.adjoint z.2)))=
      pairDensity stdDensity z*k (toLp 2 (z.1,Q.adjoint z.2))
    rw [hkEq]
  obtain ⟨D',hD',hR'⟩ := VisitActualRawGaussianBounds.ambient_gradient_ratio Q hQ f hC hf hD.le hR
  obtain ⟨U',a',L',c',hU',ha',hL',hc',hUp',hLow'⟩ :=
    VisitAmbientGaussianBounds.ambient_two_sided Q hQ f hU ha hL hc hUp hLow
  rw [←same] at hRaw ⊢
  exact ⟨hRaw.of_le (by simp),U',L',a',c',D',hU',hL',ha',hc',hD'.le,hUp',hLow',
    fun z=>by simpa only [pow_one] using hR' z⟩

set_option maxHeartbeats 900000 in
private theorem log_jets {d m : ℕ} (b : Fin m→ℝ) (f k : Joint (Space d)→ℝ)
    (hf : ∀ y,0<f y) (hω : ContDiff ℝ ω (log ∘ f))
    (hJets : ∀ n,PolyJets (log ∘ f) n (n+1)) (hkEq : ∀ y,k y=f y/stdDensity y) :
    ∃ g : State d m→ℝ, raw k b=(fun z=>exp (g z)) ∧ ContDiff ℝ ω g ∧
      ∀ n,PolyJets g n (n+1) := by
  let X := Space d
  let A := ArraySpace m d
  let S := State d m
  let T : S→L[ℝ]Joint X := readL b
  let P : S→L[ℝ]X := ContinuousLinearMap.fst ℝ X A
  let R : S→L[ℝ]A := ContinuousLinearMap.snd ℝ X A
  let u : S→ℝ := (log ∘ f) ∘ T
  let v : S→ℝ := gaussLog ∘ T
  let w : S→ℝ := gaussLog ∘ P
  let x : S→ℝ := gaussLog ∘ R
  let g := u-v+w+x
  have hu : ContDiff ℝ ω u := hω.comp T.contDiff
  have hv : ContDiff ℝ ω v := gaussLogAnalytic.comp T.contDiff
  have hw : ContDiff ℝ ω w := gaussLogAnalytic.comp P.contDiff
  have hx : ContDiff ℝ ω x := gaussLogAnalytic.comp R.contDiff
  refine ⟨g,?_,((hu.sub hv).add hw).add hx,?_⟩
  · funext z
    change stdDensity z.1*stdDensity z.2*k (T z)=
      exp (((log (f (T z))-gaussLog (T z))+gaussLog z.1)+gaussLog z.2)
    rw [hkEq,exp_add,exp_add,exp_sub,exp_log (hf _),←stdDensity_exp_log,←stdDensity_exp_log,←stdDensity_exp_log]
    ac_rfl
  · intro n
    have hj {Y:Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
        (V : S→L[ℝ]Y) : PolyJets (gaussLog ∘ V) n (n+1) :=
      grow (poly_comp gaussLog V gaussLogAnalytic V.contDiff (gaussLog_jet n) (linear V n) V.lipschitzWith)
        (by omega)
    have hU : PolyJets u n (n+1) := poly_comp (log ∘ f) T hω T.contDiff (hJets n) (linear T n) T.lipschitzWith
    exact polyPlus ((hu.sub hv).add hw) hx (polyPlus (hu.sub hv) hw (polyMinus hu hv hU (hj T)) (hj P)) (hj R)

private theorem normalizedColumn (d : ℕ) {grid H h : ℕ}
    (hg : 1≤grid) (height : H=h+1) (ζ : Reduction grid H)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let b := column (height ▸ ζ : Reduction grid (h+1)) s p
    (lift (d:=d) b).adjoint.comp (lift (d:=d) b)=ContinuousLinearMap.id ℝ (Space d) := by
  subst H
  exact VisitStackAuxiliaryFixedLengthIsometry.actual (d:=d) (grid:=grid) (h:=h)
    hg ζ (s:=s) (p:=p) hs hp

set_option maxHeartbeats 900000 in
private theorem raw_of_phase {d grid H h : ℕ} (Λ : Measure (Space d×Space d))
    [IsProbabilityMeasure Λ] (hg : 1≤grid) (height : H=h+1)
    (ζ : Reduction grid H) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (f k : Joint (Space d)→ℝ) (hk : ContDiff ℝ 2 k) (hpos : ∀y,0<k y)
    (hC : ContDiff ℝ 2 f) (hf : ∀ y,0<f y) (hG : GaussianData f)
    (hω : ContDiff ℝ ω (log ∘ f)) (hJets : ∀n,PolyJets (log ∘ f) n (n+1))
    (hF : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map (toLp 2)=
      densityLaw volume f)
    (hK : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map (toLp 2)=
      densityLaw (stdGaussian (Joint (Space d))) k) :
    let b := column (height ▸ ζ : Reduction grid (h+1)) s p
    let μ := observed Λ ζ s p height (id : State d (M grid h)→State d (M grid h))
    μ=densityLaw (vol d (M grid h)) (raw k b) ∧ ContDiff ℝ 2 (raw k b) ∧ TameRatio (raw k b) 1 ∧
      ∃ g : State d (M grid h)→ℝ, raw k b=(fun z=>exp (g z)) ∧ ContDiff ℝ ω g ∧
        ∀ n,PolyJets g n (n+1) := by
  intro b μ
  let X := Space d
  let S := State d (M grid h)
  let A := ArraySpace (M grid h) d
  let T : S→L[ℝ]Joint X := readL b
  have hkEq : ∀ y,k y=f y/stdDensity y := relative_eq f k hC hk hf hpos (hF.symm.trans hK)
  have hkr : ContDiff ℝ 2 (fun z : S=>k (T z)) := hk.comp T.contDiff
  have hDensity : μ=densityLaw ((stdGaussian X).prod (stdGaussian A))
      (fun z:S=>k (toLp 2 (VisitActualNativeMomentumEnergy.rawRead b z))) := by
    exact raw_density (d:=d) (grid:=grid) (H:=H) (h:=h) Λ hg ζ height hs hp
      k hk.continuous.measurable hK
  have hRead : (fun z:S=>k (toLp 2 (VisitActualNativeMomentumEnergy.rawRead b z)))=(fun z:S=>k (T z)) := by
    funext z
    rfl
  rw [hRead] at hDensity
  have hAmbient : densityLaw ((stdGaussian X).prod (stdGaussian A)) (fun z:S=>k (T z))=
      densityLaw (vol d (M grid h)) (raw k b) ∧ ContDiff ℝ 2 (raw k b) ∧ (∀z:S,0<raw k b z) := by
    exact fixed_ambient_density (X:=X) (E:=A) (fun z:S=>k (T z)) hkr (fun z=>hpos (T z))
  obtain ⟨hHaar,hRaw,_⟩ := hAmbient
  have hμ₀ : μ=densityLaw (vol d (M grid h)) (raw k b) := by
    calc
      μ = densityLaw ((stdGaussian X).prod (stdGaussian A)) (fun z:S=>k (T z)) := hDensity
      _ = densityLaw (vol d (M grid h)) (raw k b) := hHaar
  have hQ : (lift (d:=d) b).adjoint.comp (lift (d:=d) b)=ContinuousLinearMap.id ℝ X :=
    normalizedColumn d (grid:=grid) (H:=H) (h:=h) hg height ζ (s:=s) (p:=p) hs hp
  have ht : TameRatio (raw k b) 1 := tame b f k hQ hC hf hG hRaw hkEq
  have hj : ∃ g : S→ℝ,raw k b=(fun z=>exp (g z)) ∧ ContDiff ℝ ω g ∧
      ∀ n,PolyJets g n (n+1) := log_jets b f k hf hω hJets hkEq
  exact ⟨hμ₀,hRaw,ht,hj⟩

set_option maxHeartbeats 350000 in
/-- The arbitrary compact, deterministically retained coordinate has the
explicit full raw Haar density, its tame bounds, and the exact log jets. -/
theorem raw_actual {d h : ℕ} (C : Data d) (height : C.H=h+1)
    (history : ℕ→ℝ×ℝ) (j : ℕ) (ζ : Reduction C.p C.H)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (k : Joint (Space d)→ℝ) (hk : ContDiff ℝ 2 k) (hpos : ∀y,0<k y) :
    let ξ := Precision.ξ C.A C.k C.κ
    let Λ := phaseLaw C.frame h ξ history j
    let _ : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history j).1
    let β := precisionGain p
    let b := column (height ▸ ζ : Reduction C.p (h+1)) s p
    let μ := observed Λ ζ s p height (id : State d (M C.p h)→State d (M C.p h))
    (momentumObservedLaw Λ β (√(1-β^2))).map (toLp 2)=densityLaw (stdGaussian (Joint (Space d))) k →
    μ=densityLaw (vol d (M C.p h)) (raw k b) ∧ ContDiff ℝ 2 (raw k b) ∧ TameRatio (raw k b) 1 ∧
      ∃ g : State d (M C.p h)→ℝ, raw k b=(fun z=>exp (g z)) ∧ ContDiff ℝ ω g ∧
        ∀ n,PolyJets g n (n+1) := by
  intro ξ Λ iΛ β b μ hkLaw
  have phase : ∃ f : Joint (Space d)→ℝ,
      (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map (toLp 2)=
        densityLaw volume f ∧ (∀y,0<f y) ∧ ContDiff ℝ 2 f ∧ GaussianData f ∧
        ContDiff ℝ ω (log ∘ f) ∧ ∀ n,PolyJets (log ∘ f) n (n+1) :=
    positive_phase C h history j hp
  obtain ⟨f,hLaw,hf,hC,hG,hω,hJets⟩ := phase
  let _ : IsProbabilityMeasure Λ := iΛ
  exact raw_of_phase (d:=d) (grid:=C.p) (h:=h) Λ C.p1 height ζ hs hp f k hk hpos
    hC hf hG hω hJets hLaw hkLaw

/-- The materialized density, all its derivative ratios, and the original
position marginal/conditional array tails use the identical fixed chart. -/
theorem actual {d h : ℕ} (C : Data d) (height : C.H=h+1)
    (history : ℕ→ℝ×ℝ) (j : ℕ) (ζ : Reduction C.p C.H)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (E : State d (M C.p h)≃State d (M C.p h))
    (hJets : ∀ n,FiniteJet n E ∧ FiniteJet n E.symm)
    (k : Joint (Space d)→ℝ) (hk : ContDiff ℝ 2 k) (hpos : ∀y,0<k y) :
    let ξ := Precision.ξ C.A C.k C.κ
    let Λ := phaseLaw C.frame h ξ history j
    let _ : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history j).1
    let β := precisionGain p
    let b := column (height ▸ ζ : Reduction C.p (h+1)) s p
    let f := obs E (raw k b)
    (momentumObservedLaw Λ β (√(1-β^2))).map (toLp 2)=densityLaw (stdGaussian (Joint (Space d))) k →
    observed Λ ζ s p height E=densityLaw (vol d (M C.p h)) f ∧ (∀y,0<f y) ∧
      ContDiff ℝ ω f ∧ TameRatio f 1 ∧
      (∀n,∃K≥1,∀z,‖iteratedFDeriv ℝ n f z‖≤K*(1+‖z‖)^((n+1)*n)*f z) ∧
      V0806RetainedGaussianTails.Retained (observed Λ ζ s p height E) volume f (fun n=>(n+1)*n) := by
  intro ξ Λ iΛ β b f hkLaw
  let S := State d (M C.p h)
  let μ := observed Λ ζ s p height (id : S→S)
  obtain ⟨hμ,hRaw,hT,g,heq,hg,hG⟩ := raw_actual C height history j ζ hs hp k hk hpos hkLaw
  have hE : ContDiff ℝ 3 E := (hJets 0).1.1.of_le (by simp)
  have hI : ContDiff ℝ 3 E.symm := (hJets 0).2.1.of_le (by simp)
  have hL : μ.map E=observed Λ ζ s p height E := by
    change ((wide Λ ζ s p).map (take height)).map (⇑E)=
      (wide Λ ζ s p).map ((⇑E : S→S) ∘ take height)
    exact Measure.map_map hE.continuous.measurable (measurable_take (d:=d) (grid:=C.p) height)
  have hP := V0806InitialDensityEnvelope.pushed μ E hE hI
    (VisitTerminalSameDensityTame.priced _ (hJets 2).1)
    (VisitTerminalSameDensityTame.priced _ (hJets 2).2) ⟨raw k b,hμ,hRaw,hT⟩
  obtain ⟨F,hF,hFp,hFc,hFt,hFj,hRet⟩ := V0806InitialAllDensityJets.upgrade μ E hJets hP
    ⟨g,hμ.trans (congrArg (densityLaw (vol d (M C.p h))) heq),hg,hG⟩
  rw [hL] at hF hRet
  obtain ⟨hf,hfC,hfp⟩ := VisitStackAuxiliaryFixedLengthDensity.actual Λ C.p1 ζ height hs hp k hk hpos hkLaw E hE hI
  let : (vol d (M C.p h)).IsAddHaarMeasure := by unfold vol; infer_instance
  have eq := V0806InitialAllDensityJets.unique_density (vol d (M C.p h)) F f
    hFc.continuous hfC.continuous (fun z=>(hFp z).le) (fun z=>(hfp z).le) (hF.symm.trans hf)
  subst F
  exact ⟨hf,hfp,hFc,hFt,hFj,hRet⟩

end
end ColdStartV13.V0806FixedLengthRegularity

#assert_standard_axioms ColdStartV13.V0806FixedLengthRegularity.raw_actual
#assert_standard_axioms ColdStartV13.V0806FixedLengthRegularity.actual

#print axioms ColdStartV13.V0806FixedLengthRegularity.raw_actual
#print axioms ColdStartV13.V0806FixedLengthRegularity.actual
