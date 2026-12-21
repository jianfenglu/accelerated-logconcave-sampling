import ColdStartV13.V0806NativeFixedLengthDensity
import ColdStartV13.V0806ScoreSelector
import ColdStartV13.V0806BookSharpCaps
import ColdStartV13.V0806ArrayExtras
import ColdStartV13.V0806SignedLocalOmega
import ColdStartV13.V0806SelectedOutputBank

namespace ColdStartV13.V0806SignedScoreOmega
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
open ColdStartV13.VisitStackAuxiliaryBareGridPoint (pairTimes pairG₁ pairG₂ pair_disk)
open ColdStartV13.VisitStackAuxiliaryRefreshRow (zeroTime native_gains)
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

/-- The actual position and radius-paid array relative score for a grid
or zero-gain terminal and its whole original output ancestry. Both Ω
and the shifted precision cap are numerical q-polynomials on the same
choice of chart as the explicitly matched finite-p density. -/
theorem actual :
    ∃ Amin : ℕ,∀{d : ℕ} (C : Data d),Amin≤C.A→
    let h := C.H-1
    ∀(height : C.H=h+1) (i j : Clock C.p) (hi : i∈rootIndices C.p)
      (l : List (Clock C.p)) (hl : l.length+1≤h) (k₀ : Option (Cube C.p)) (u₀ : Icc (0:ℝ) 1),
    let u := pairTimes (zeroTime u₀) k₀
    let w := atNode i hi l (by omega)
    let r := radius C.q i l
    let S := fullSlots i hi (j::l) hl
    let hs := rows_nodup i hi (j::l) hl
    let ρ := r*noiseScale (pairG₁ C.q k₀) (pairG₂ C.q C.L k₀)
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
        V0806BookSharpCaps.sharp C.q⁻¹*ENNReal.ofReal C.a*budget C step Λ ν I ∧
      (∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→p≤endPoint C.L+6→
        N s p≤V0806BookSharpCaps.rough C.q⁻¹*(1+Kex Λ ν)) ∧
      V0806ArrayExtras.Combined C height E step Λ ν I ζ k N (V0806BookSharpCaps.sharp C.q⁻¹) (V0806BookSharpCaps.rough C.q⁻¹) := by
  obtain ⟨Z,hZ⟩ := V0806ArrayExtras.combine
  obtain ⟨A,hA⟩ := V0806SelectedOutputBank.actual
  obtain ⟨B,hB⟩ := V0806SignedLocalOmega.actual 4
  refine ⟨max Z (max A B),?_⟩
  intro d C hMin h height i j hi l hl k₀ u₀ u w r S hs ρ μ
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
  let flag := fun _ : VisitTerminalAllNodeTape.N C.p h=>true
  let O := V0806SelectedOutputBank.bank C height Λ ζ t a b θ₀ θ E J k tr flag
  let L := V0806SignedLocalOmega.slice C height w Λ ζ a b k₀ θ₁ E J k
  have hAB : max A B≤C.A := (le_max_right Z _).trans hMin
  have hO := hA C ((le_max_left A B).trans hAB) step ht cl Λ ν hKL I ζ height a b θ₀ hRoot θ E
    hE.continuous hI.continuous J hJ k hk tr flag (fun v _=>hFam v)
  have hL := hB C ((le_max_right A B).trans hAB) height w step ht cl Λ ν hKL I ζ a b k₀ u₀ θ₁ E
    hE.continuous hI.continuous J hJ k hk hEnd
  have gn := native_gains C k₀ u₀
  have hH : C.H≤C.k := Nat.div_le_self _ _
  have hh : h≤C.k := by omega
  obtain ⟨hF,hFi⟩ := V0806SignedLocalObserved.fitted C w u θ₁ hEnd
  have hQ (s p : ℝ) (hp : 10≤p) : Measurable (V0806SignedLocalObserved.cost C w a b (pairG₁ C.q k₀)
      (pairG₂ C.q C.L k₀) E θ₁ (rel J (k p) (c s p))) :=
    V0806SignedLocalObserved.measurable_cost C hh w a b _ _ (pair_disk C k₀) E hI.continuous θ₁ _
      (VisitStackAuxiliaryBPActualLocalContinuous.raw J hJ (k p) (hk p hp).1 (hk p hp).2.1 (c s p)) hF hFi
  have hρeq : ρ=r*noiseScale (time C.p (C.q^2) u.2.1) (tilt (C.q^2) C.L u.2.2) := by
    dsimp only [ρ]; rw [gn.1,gn.2]
  have hρ : 0<ρ := by
    rw [hρeq]
    exact (V0806PhysicalHeatSplit.signed C.frame.q_pos C.frame.q_ceil C.frame.L_floor C.p1 i l u.2.1 u.2.2).2.1
  have hBook : ∃j,VisitStackActualReferenceProduct.Book μ R P ρ e j := by rw [hρeq]; exact hPin.2.2
  have hPhys (s p : ℝ) (hp : 10≤p) :
      observedScore μ R P ρ S hs e (k p) (c s p) (observed Λ ζ s p height E)=N s p :=
    V0806BookScore.physical μ R P ρ S hs e hBook hρ hI.continuous.measurable (k p)
      (hk p hp).1 (hk p hp).2.1 (c s p) _
  have bound (s : ℝ) (p : ℝ) (hp : 10≤p) :
      N s p≤factor (l.length+1)*(O s p+L s p) := by
    rw [←hPhys s p hp]
    let Γ := observed Λ ζ s p height (id : State d (M C.p h)→State d (M C.p h))
    have heq : Γ.map E=observed Λ ζ s p height E := by
      change ((wide Λ ζ s p).map (take height)).map (⇑E)=(wide Λ ζ s p).map (⇑E ∘ take height)
      exact Measure.map_map hE.continuous.measurable (measurable_take height)
    have h := hCost a b (k p) (c s p) (hk p hp).1 (hk p hp).2.1 Γ
    dsimp only at h
    rw [←gn.1,←gn.2,heq,lintegral_add_right _ (hQ s p hp)] at h
    exact h
  let en := VisitStackAuxiliaryGridOmega.energy C (root C w) (branch C height w) Λ ζ k₀ (zeroTime u₀) θ₁ 1
  let B₀ := fun z : ℝ×ℝ=>∫⁻x,en (clipLen z.1) x (max 10 z.2) ∂Λ.fst
  have hMeas : Measurable B₀ := by
    have h := V0806SignedLocalOmega.energy_meas C (root C w) (branch C height w) Λ ζ k₀ (zeroTime u₀) θ₁ hEnd
    have hg : Measurable (fun y : (ℝ×ℝ)×Space d=>(y.1.1,(y.2,y.1.2))) := by fun_prop
    exact (h.comp hg).lintegral_prod_right'
  have hB₀ (s : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) (p : ℝ) : B₀ (s,p)=L s (max 10 p) := by
    have hExact : L s (max 10 p)=(∫⁻x,en s x (max 10 p) ∂Λ.fst) :=
      V0806SignedLocalObserved.at_precision C height w Λ ζ hs (le_max_left 10 p) a b k₀ (zeroTime u₀)
        θ₁ E hE.continuous hI.continuous J hJ (k (max 10 p)) (hk _ (le_max_left 10 p)).1
        (hk _ (le_max_left 10 p)).2.1 (hk _ (le_max_left 10 p)).2.2 hEnd
    change (∫⁻x,en (clipLen s) x (max 10 p) ∂Λ.fst)=L s (max 10 p)
    rw [clip_eq hs]
    exact hExact.symm
  obtain ⟨hs₁,hs₂⟩ := V0806BookSharpCaps.join C (l.length+1) (by omega) step Λ ν I
  refine ⟨fun s hs p hp=>(V0806NativeFixedLengthDensity.actual Λ C.p1 ζ height hs hp (k p)
    (hk p hp).1 (hk p hp).2.1 (hk p hp).2.2 E hE hI).1,?_⟩
  have sharp : (∫⁻s,∫⁻p,N s (max 10 p) ∂bracketMeasure C.L ∂survivalMeasure d step)≤
      V0806BookSharpCaps.sharp C.q⁻¹*ENNReal.ofReal C.a*budget C step Λ ν I := by
    exact (V0806TwoPrices.actual d C.L step N O L B₀ hMeas hB₀ ENNReal.ofReal_ne_top
      (fun s _ p hp=>bound s p hp) hO.1 hL.1).trans hs₁
  have rough : ∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→p≤endPoint C.L+6→N s p≤V0806BookSharpCaps.rough C.q⁻¹*(1+Kex Λ ν) := by
    intro s hs p hp hTop
    exact (bound s p hp).trans ((mul_le_mul' le_rfl (add_le_add (hO.2 hs hp hTop)
      (hL.2 s hs p hp hTop))).trans hs₂)
  exact ⟨sharp,rough,hZ C ((le_max_left Z _).trans hMin) height i j hi l hl R E hE hI hGeo step Λ ν hKL I ζ k hk
    N _ _ sharp rough⟩

#print axioms actual
end
end ColdStartV13.V0806SignedScoreOmega

#assert_standard_axioms ColdStartV13.V0806SignedScoreOmega.actual
