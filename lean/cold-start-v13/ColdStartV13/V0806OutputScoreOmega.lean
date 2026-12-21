import ColdStartV13.V0806NativeFixedLengthDensity
import ColdStartV13.V0806ScoreSelector
import ColdStartV13.V0806BookSharpCaps
import ColdStartV13.V0806ArrayExtras
import ColdStartV13.V0806SelectedOutputBank

namespace ColdStartV13.V0806OutputScoreOmega
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitAncestralStack ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitController
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackNativeFibreChart
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.VisitStackAuxiliaryFullChronology (fullSlots rows_nodup atNode)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.V0806BookSchedule (clock)
open ColdStartV13.V0806BookOutputRows (rows)
open ColdStartV13.GibbsCurvature ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.GaussianConvolution (smoothedPotential smoothedPotential_contDiff)
open ColdStartV13.VisitStackFullSourceLaw (fitted)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel)
open ColdStartV13.VisitStackAuxiliaryBPActualRootView (rootView)
open ColdStartV13.VisitTerminalActualUpperLaw (pack)
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.GaussianObservationTwo (noiseScale)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitShift (endpoint)
open ColdStartV13.V0806BookScore (factor observedScore)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed wide take measurable_take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitTerminalAllMarkOmega (charge budget)
open ColdStartV13.VisitTerminalNativeTail (Kex)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.VisitCoefficientNativeOmegaTonelli (clipLen clip_eq)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw)
open scoped BigOperators ENNReal ContDiff
noncomputable section

open ColdStartV13.VisitCoefficientLocalPiolaChart (times u01)
open ColdStartV13.VisitFreshLiteralPair (correction)
open ColdStartV13.VisitLocalLagTableEnergy (gain)

/-- The comparison chart's physical output at any scalar clock time,
also when the terminal gain is the nonzero endpoint. This single-bank
estimate charges each ancestor only once; there is no signed auxiliary
origin term on such a physical edge. -/
theorem actual :
    ∃ Amin : ℕ,∀{d : ℕ} (C : Data d),Amin≤C.A→
    let h := C.H-1
    ∀(height : C.H=h+1) (i j : Clock C.p) (hi : i∈rootIndices C.p)
      (l : List (Clock C.p)) (hl : l.length+1≤h) (term : Bool) (u₀ : Icc (0:ℝ) 1),
    let u := times term u₀
    let w := atNode i hi l (by omega)
    let r := radius C.q i l
    let S := fullSlots i hi (j::l) hl
    let hs := rows_nodup i hi (j::l) hl
    let ρ := r*noiseScale (gain term C.q) 0
    let μ := gibbs (scaledPotential C.U C.a)
    ∃(R : Radii (l.length+1)) (P : Program (Space d) (l.length+1))
      (e : Tape (Space d) (l.length+1)≃Tape (Space d) (l.length+1)),
      let E := fitted S hs e
      (∀a b (z : Input C.p (h+1) d),e (rawTrace a b i z l,actualW w.val z,actualG a b w.val z)=
        (obsTrace C.frame C.p1 a b i z l (Nat.le_of_succ_le hl),actualLocalReadout C.frame a b w.val u z)) ∧
      V0806ScoreSelector.Pinned C h i l u R P e ∧ V0806SignedPathOmega.PathBounds C height E ∧
      V0806SignedChronologicalStack.Geometry C height i j hi l hl R E ∧
      ∀(step : ℕ) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
      (ν : Measure (Space d)) [IsProbabilityMeasure ν],klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤→
      ∀(I : ℝ≥0∞) (ζ : Reduction C.p C.H) (_a _b : ℝ) (k : ℝ→Joint (Space d)→ℝ),
      (∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀x,0<k p x) ∧
        (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
          (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (Space d))) (k p)) →
      let c := fun s p=>column (height ▸ ζ : Reduction C.p (h+1)) s p
      let N := fun s p=>∫⁻y,V0806ObservedPhysicalScores.cost μ R P ρ S hs e (raw (k p) (c s p)) y ∂observed Λ ζ s p height E
      (∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→ observed Λ ζ s p height E=
        densityLaw (vol d (M C.p h)) (obs E (raw (k p) (c s p)))) ∧
      (∫⁻s,∫⁻p,N s (max 10 p) ∂bracketMeasure C.L ∂survivalMeasure d step)≤
        (ENNReal.ofReal (C.q⁻¹^12)*charge C.q)*ENNReal.ofReal C.a*budget C step Λ ν I ∧
      (∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→p≤endPoint C.L+6→
        N s p≤ENNReal.ofReal (C.q⁻¹^579)*(1+Kex Λ ν)) ∧
      V0806ArrayExtras.Combined C height E step Λ ν I ζ k N ((ENNReal.ofReal (C.q⁻¹^12)*charge C.q)) (ENNReal.ofReal (C.q⁻¹^579)) := by
  classical
  obtain ⟨Z,hZ⟩ := V0806ArrayExtras.combine
  obtain ⟨A,hA⟩ := V0806SelectedOutputBank.actual
  refine ⟨max Z A,?_⟩
  intro d C hMin h height i j hi l hl term u₀ u w r S hs ρ μ
  obtain ⟨R,P,e,cl,θ₀,θ,θ₁,hRead,hPin,hBounds,hGeo,hE,hI,hRoot,hFam,hEnd,hCost⟩ :=
    V0806ScoreSelector.actual C height i j hi l hl u
  let E := fitted S hs e
  refine ⟨R,P,e,hRead,hPin,hBounds,hGeo,?_⟩
  intro step Λ iΛ ν iν hKL I ζ a b k hk c N
  let : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode))
  let J := smoothedPotential μ 1
  have hJ : ContDiff ℝ 2 J := smoothedPotential_contDiff μ zero_lt_one
  let t := (clock i).val/2
  have ht : t∈Icc (0:ℝ) (1/2) := ⟨by dsimp [t]; linarith [(clock i).2.1],by dsimp [t]; linarith [(clock i).2.2]⟩
  let tr := rows i hi l (Nat.le_of_succ_le hl)
  let flag := fun v : VisitTerminalAllNodeTape.N C.p h=>if v=w then term else true
  let θ' := Function.update θ w θ₁
  let cl' : C.ClockChoice := fun i a=>if a.1.val=l.length then u₀ else cl i a
  let O := V0806SelectedOutputBank.bank C height Λ ζ t a b θ₀ θ' E J k (insert w tr) flag
  have hlevel (v) (hv : v∈tr) : v.val.1.val<l.length := by
    obtain ⟨k,hk,e⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact e ▸ V0806BookSchedule.level_lt i hi l (Nat.le_of_succ_le hl) k hk
  have hFresh : w∉tr := fun hw=>lt_irrefl _ (hlevel w hw)
  have hW := hA C ((le_max_right Z A).trans hMin) step ht cl' Λ ν hKL I ζ height a b θ₀ hRoot θ' E
    hE.continuous hI.continuous J hJ k hk (insert w tr) flag
  have hFit (v) (hv : v∈insert w tr) :
      let r₀ := root C v
      let l₀ := branch C height v
      let hv₀ := radius_bounds C.frame.q_pos C.frame.q_ceil r₀.val (List.ofFn l₀.2)
      VisitCoefficientLocalNativeLag.Matches C hv₀.1 hv₀.2 (flag v) (cl' r₀ l₀) (θ' v) := by
    intro r₀ l₀ hv₀
    rcases Finset.mem_insert.mp hv with rfl|hv
    · have ht₀ : cl' r₀ l₀=u₀ := ite_eq_left (show l₀.1.val=l.length from rfl)
      rw [ht₀,show flag w=term from ite_eq_left rfl,show θ' w=θ₁ from Function.update_self ..]
      exact hEnd
    · have he : v≠w := fun e=>hFresh (e ▸ hv)
      have ht₀ : cl' r₀ l₀=cl r₀ l₀ := ite_eq_right (show l₀.1.val≠l.length from (hlevel v hv).ne)
      rw [ht₀,show flag v=true from ite_eq_right he,show θ' v=θ v from Function.update_of_ne he ..]
      exact hFam v
  obtain ⟨hOS,hOR⟩ := hW hFit
  have ga : time C.p (C.q^2) u.2.1=gain term C.q := by
    cases term <;> simp [u,times,u01,gain,time_zero,time_one]
  have gb : tilt (C.q^2) C.L u.2.2=0 := by simp [u,times,tilt]
  have hρeq : ρ=r*noiseScale (time C.p (C.q^2) u.2.1) (tilt (C.q^2) C.L u.2.2) := by
    dsimp only [ρ]; rw [ga,gb]
  have hρ : 0<ρ := by
    rw [hρeq]
    exact (V0806PhysicalHeatSplit.signed C.frame.q_pos C.frame.q_ceil C.frame.L_floor C.p1 i l u.2.1 u.2.2).2.1
  have hBook : ∃j,VisitStackActualReferenceProduct.Book μ R P ρ e j := by rw [hρeq]; exact hPin.2.2
  have hPhys (s p : ℝ) (hp : 10≤p) :
      observedScore μ R P ρ S hs e (k p) (c s p) (observed Λ ζ s p height E)=N s p :=
    V0806BookScore.physical μ R P ρ S hs e hBook hρ hI.continuous.measurable (k p)
      (hk p hp).1 (hk p hp).2.1 (c s p) _
  have bound (s p : ℝ) (hp : 10≤p) : N s p≤factor (l.length+1)*O s p := by
    rw [←hPhys s p hp]
    let Γ := observed Λ ζ s p height (id : State d (M C.p h)→State d (M C.p h))
    have heq : Γ.map E=observed Λ ζ s p height E := by
      change ((wide Λ ζ s p).map (take height)).map (⇑E)=(wide Λ ζ s p).map (⇑E ∘ take height)
      exact Measure.map_map hE.continuous.measurable (measurable_take height)
    have hx := hCost a b (k p) (c s p) (hk p hp).1 (hk p hp).2.1 Γ
    dsimp only at hx
    rw [ga,gb,heq] at hx
    apply hx.trans_eq
    apply congrArg (factor (l.length+1)*·)
    apply lintegral_congr
    intro z
    change (_+∑v∈tr,_)+_=_+∑v∈insert w tr,_
    rw [Finset.sum_insert hFresh,show flag w=term from ite_eq_left rfl,show θ' w=θ₁ from Function.update_self ..]
    rw [←add_assoc,add_right_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro v hv
    have he : v≠w := fun e=>hFresh (e ▸ hv)
    rw [show flag v=true from ite_eq_right he,show θ' v=θ v from Function.update_of_ne he ..]
    rfl
  have hH : C.H≤C.k := Nat.div_le_self _ _
  have hF := V0806BookSharpCaps.count C (l.length+1) (by omega)
  refine ⟨fun s hs p hp=>(V0806NativeFixedLengthDensity.actual Λ C.p1 ζ height hs hp (k p)
    (hk p hp).1 (hk p hp).2.1 (hk p hp).2.2 E hE hI).1,?_⟩
  have sharp : (∫⁻s,∫⁻p,N s (max 10 p) ∂bracketMeasure C.L ∂survivalMeasure d step)≤
      (ENNReal.ofReal (C.q⁻¹^12)*charge C.q)*ENNReal.ofReal C.a*budget C step Λ ν I := by
    have hfin : factor (l.length+1)≠⊤ := ENNReal.ofReal_ne_top
    calc
      _ ≤ factor (l.length+1)*(∫⁻s,∫⁻p,O s (max 10 p) ∂bracketMeasure C.L ∂survivalMeasure d step) := by
        rw [←lintegral_const_mul' _ _ hfin]
        apply lintegral_mono
        intro s
        change (∫⁻p,N s (max 10 p) ∂bracketMeasure C.L)≤factor (l.length+1)*(∫⁻p,O s (max 10 p) ∂bracketMeasure C.L)
        rw [←lintegral_const_mul' _ _ hfin]
        exact lintegral_mono (fun p=>bound s _ (le_max_left 10 p))
      _ ≤ _ := (mul_le_mul' hF hOS).trans_eq (by ring)
  have rough : ∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→p≤endPoint C.L+6→N s p≤ENNReal.ofReal (C.q⁻¹^579)*(1+Kex Λ ν) := by
    intro s hs p hp hTop
    refine (bound s p hp).trans ((mul_le_mul' hF (hOR hs hp hTop)).trans_eq ?_)
    rw [←mul_assoc,←ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr C.frame.q_pos.le) _),←pow_add]
  exact ⟨sharp,rough,hZ C ((le_max_left Z _).trans hMin) height i j hi l hl R E hE hI hGeo step Λ ν hKL I ζ k hk
    N _ _ sharp rough⟩

#print axioms actual
end
end ColdStartV13.V0806OutputScoreOmega

#assert_standard_axioms ColdStartV13.V0806OutputScoreOmega.actual
