import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainRetainedRawCore
import ColdStartV13.V0808GainStarZeroAnchorInputs
import ColdStartV13.V0808GainStarZeroRootRead
import ColdStartV13.V0808TimeSampledLiteralRate
import ColdStartV13.VisitStackAuxiliaryFixedLengthDensity
import ColdStartV13.VisitStackAuxiliaryRetainKeep
import ColdStartV13.V0806InitialAmbientJets

/-! Retain the exact three reads at the original continuous/grid
root clock, including 0. The root is the selected RootMaterial chart,
and neither observed law is replaced by a comparison measure. -/
namespace ColdStartV13.V0808GainRootKept
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitMovingGainScore (readL)
open ColdStartV13.VisitRawFullDensity (fixed_ambient_density)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitJointPhaseDensityPullback (map_density_pullback)
open ColdStartV13.VisitSubarrayCoordinates (keep spareCompletion)
open ColdStartV13.VisitStackAuxiliaryRetainKeep (keep_std read_keep)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size slot not_spare)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select_root select_spare)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed wide measurable_take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthDensity (raw_density)
open ColdStartV13.VisitCoefficientPhysicalPath (mass full)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.V0808UniformGainColumn (uniformRetained scaledReduction)
open ColdStartV13.V0808GainStarZeroRootRead (zeroScale actual_off)
open ColdStartV13.V0808GainNativeTangents (compactPath)
open ColdStartV13.V0808ClosedScheduledMean (b)
open ColdStartV13.V0808TimeSampledLiteralRate (coeff)
open ColdStartV13.VisitSparePhysical (precisionGain basis basis_adjoint scaledSpare spareGain)
open ColdStartV13.VisitNativeTraceRead (atom peek_atom)
open ColdStartV13.VisitRootMomentumInverse (initialMomentumAt)
open ColdStartV13.V0808ClosedNativeChart (slice root)
open ColdStartV13.V0808GainEndpointStarMaterial (StarMaterial)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitFullArrayChart (replaceRow)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitAmbientGainPDE (raw)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitNativeTraceRead (Slots)
open ColdStartV13.VisitNativeTraceReinsertion (chart read_write)
open ColdStartV13.V0808GainStarPaddedRetained (actual_raw ports toTwo tuple toTuple_factor)
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed wide take measurable_take)
open ColdStartV13.VisitRankOneGaussian (replaceProjection remainder)
open ColdStartV13.VisitObservedPhaseWhite (observeMomentum momentumObservedLaw)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitStackPriceCalculus (Priced)
open ColdStartV13.VisitAmbientGainPDE (mid raw)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitGainNativeSpare (momentum)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitActualAngularMixed (Z)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.V0808GainStarPreshearPayoff (pos)
open ColdStartV13.V0808UniformGainColumn (scaledReduction)
open ColdStartV13.GibbsCurvature
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length length_pos baseLaw)
open ColdStartV13.ComparisonMomentStep (beforeNoiseLaw beforeNoiseLaw_probability)
open ColdStartV13.ComparisonPhysicalDraws (frozenImpulse frozenImpulse_lipschitz)
open ColdStartV13.VisitActualPhaseMomentumL2 (score)
open ColdStartV13.VisitInitialRawMarkDerivative (vec)
open ColdStartV13.VisitHardPolynomialInputs (Poly C1Poly c1poly_linear)
open ColdStartV13.V0808GainStarZeroAnchor (poly_pre)
open ColdStartV13.V0808GainStarZeroRootRead (markFun zeroScale)
open ColdStartV13.VisitStackAuxiliaryFullLabels (size)
open ColdStartV13.VisitActualCanonicalPhaseLikelihood (canonical)
open ColdStartV13.ExponentialSquareMoment (HasMoment map_lipschitz)
open ColdStartV13.ComparisonMomentStep (prod_hasMoment std_hasMoment)
open ColdStartV13.V0808GainLiteralRootBook (RootMaterial)
open scoped Gradient RealInnerProductSpace
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 900000
variable {d m n p h : ℕ}
local notation "X" => Space d
local notation "K" => (X×X)×X

theorem root_priced (C : Data d) (E : State d (M C.p h)≃State d (M C.p h))
    (c : Fin (M C.p h)→ℝ) {t : ℝ} (hm : RootMaterial C E c t) :
    ∃ e : X×X≃X×X,
      (∀ x z,e (x,z)=(x,VisitRootMomentumInverse.initialMomentumAt C.frame C.p1 ((2*t,x),z))) ∧
      (∀y,((E y).1,peek (slot (p:=C.p) (h:=h) none) (E y)) =
        e (y.1,peek (slot (p:=C.p) (h:=h) none) y)) ∧
      ContDiff ℝ 3 e.symm ∧ Priced e.symm ∧ Priced E ∧ Priced E.symm := by
  obtain ⟨f,e,rfl,_,_,hτ,hf,_,hBook⟩ := hm
  let a := slot (p:=C.p) (h:=h) none
  obtain ⟨J,hJ⟩ := hBook (Measure.dirac (0:X))
  have he (x z : X) : e (x,z)=(x,VisitRootMomentumInverse.initialMomentumAt C.frame C.p1 ((2*t,x),z)) := by
    have htape : ∀ u : X×X,e u=(u.1,f u) := by
      cases hJ with
      | root _ _ _ _ hr _ _ => exact fun u=>Prod.ext rfl (hr u)
    rw [htape,hf]
    rfl
  have hA : 90≤C.A := by have := C.hA; omega
  have ht : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith only [hτ.1],by linarith only [hτ.2]⟩
  obtain ⟨g,hg,_,_,hI,_,hPI⟩ :=
    VisitRootMomentumInverse.actual_initial_momentum_diffeomorphism_three_third_price (depth:=h)
      hA C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode (2*t) ht
  let G := VisitTriangularTrace.extend (Equiv.refl X) (id:X→X) g
  have hEq : e=G := by
    apply Equiv.ext
    intro y
    exact (he y.1 y.2).trans (Prod.ext rfl (hg y.1 y.2).symm)
  have hLift := V0806InitialAllDensityJets.chart_jets C a hτ e he 2
  let s : Slots (M C.p h) 0 := .root a
  let hs : s.rows.Nodup := List.nodup_singleton _
  have hRead (y : State d (M C.p h)) :
      s.pack (chart s hs e y)=e (s.pack y) := read_write s hs y (e (s.pack y))
  refine ⟨e,he,hRead,?_,?_,VisitTerminalSameDensityTame.priced _ hLift.1,
    VisitTerminalSameDensityTame.priced _ hLift.2⟩
  · rw [hEq]
    exact contDiff_fst.prodMk hI
  · rw [hEq]
    exact (Priced.linear (fst ℝ X X)).pair hPI

theorem padded_read (C : Data d) (hn : 0<n) (t : ℝ) (y : State d (n+1)) :
    let a : Fin (n+1) := ⟨0,by omega⟩
    let z := Fin.last n
    let E := slice C t y
    (E.1=y.1) ∧ peek a E=initialMomentumAt C.frame C.p1 ((2*t,y.1),peek a y) ∧
      peek z E=peek z y := by
  intro a z E
  have ha : (0 : Fin (n+1))=a := Fin.ext rfl
  have hne : z≠a := by
    intro he
    have hh := congrArg Fin.val he
    change n=0 at hh
    omega
  have hΔ : (root (d:=d) (n:=n)).adjoint y.2=peek a y := by
    ext i
    unfold root
    rw [basis_adjoint,ha]
    rfl
  let v := initialMomentumAt C.frame C.p1 ((2*t,y.1),peek a y)-peek a y
  have hE : E=y+atom a v := by
    change slice C t y=_
    unfold slice
    apply Prod.ext
    · change y.1=y.1+0
      rw [add_zero]
    · unfold replaceRow
      change y.2+root (V0808ClosedNativeChart.momentum C (2*t) y.1 (root.adjoint y.2)-root.adjoint y.2)=_
      rw [hΔ]
      unfold root
      rw [ha]
      rfl
  rw [hE]
  refine ⟨add_zero _,?_,?_⟩
  · rw [map_add,peek_atom,ite_eq_left rfl]
    dsimp only [v]
    abel
  · rw [map_add,peek_atom,ite_eq_right hne,add_zero]

/-- Equality of the three retained observed coordinates at the actual root clock. -/
theorem actual_post (C : Data d) (hn : 0<n) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p (h+1))
    {s q : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hq : 10≤q)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x)
    (hLaw : (momentumObservedLaw Λ (precisionGain q) (Real.sqrt (1-(precisionGain q)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k)
    (E : State d (M C.p h)≃State d (M C.p h)) (hE : Measurable E)
    (hReadE : ∀ x : State d (M C.p h),
      peek (slot (p:=C.p) (h:=h) none) (E x)=initialMomentumAt C.frame C.p1
        ((2*t,x.1),peek (slot (p:=C.p) (h:=h) none) x))
    (hX : ∀x,(E x).1=x.1)
    (hSp : ∀x,peek (Fin.last (physicalCount C.p h+size C.p h)) (E x)=
      peek (Fin.last (physicalCount C.p h+size C.p h)) x) :
    let a := slot (p:=C.p) (h:=h) none
    let z := Fin.last (physicalCount C.p h+size C.p h)
    let a' : Fin (n+1) := ⟨0,by omega⟩
    let z' := Fin.last n
    let Γ := observed Λ (scaledReduction ζ zeroScale) s q rfl E
    let Γ' := (densityLaw (vol d (n+1)) (raw k (b (coeff n s) q))).map (slice C t)
    Γ.map (tuple a z)=Γ'.map (tuple a' z') := by
  intro a z a' z' Γ Γ'
  let ic := ports a z (not_spare none)
  let ip := ports a' z' (by intro he; have hw := congrArg Fin.val he; change 0=n at hw; omega)
  let Q := tuple (d:=d) a z
  let Q' := tuple (d:=d) a' z'
  let ν := observed Λ (scaledReduction ζ zeroScale) s q rfl (id : State d (M C.p h)→State d (M C.p h))
  let ν' := densityLaw (vol d (n+1)) (raw k (b (coeff n s) q))
  let J := fun y : K=>
    ((y.1.1,initialMomentumAt C.frame C.p1 ((2*t,y.1.1),y.1.2)),y.2)
  obtain ⟨e,he,_,_,_,_,_,_,hRead,_,_,_⟩ := V0806InitialAmbientJets.actual (h:=h) C a ht
  have hJ : J=(fun y : K=>(e y.1,y.2)) := by
    funext y
    exact Prod.ext (hRead y.1.1 y.1.2).symm rfl
  have hJc : Continuous J := by
    rw [hJ]
    have he₀ : Continuous (fun y : X×X=>(e y : X×X)) := he.continuous
    exact (he₀.comp continuous_fst).prodMk continuous_snd
  have hJs : Measurable J := hJc.measurable
  have hEp : Measurable (slice (d:=d) (n:=n) C t) := by
    obtain ⟨e,he⟩ := V0808ClosedNativeChart.smooth (d:=d) (n:=n) C
    obtain ⟨hEq,hCont,_⟩ := he t ht
    rw [←show (e t : State d (n+1)→State d (n+1))=slice C t from funext hEq]
    exact hCont.continuous.measurable
  have hν := actual_raw Λ C.p1 hn ζ hs hq k hk hkP hLaw
  change ν.map (toTwo ic)=ν'.map (toTwo ip) at hν
  have hq₀ := congrArg (Measure.map (tuple (d:=d) (m:=2) 0 1)) hν
  rw [Measure.map_map (tuple (d:=d) (m:=2) 0 1).continuous.measurable (toTwo ic).continuous.measurable,
    Measure.map_map (tuple (d:=d) (m:=2) 0 1).continuous.measurable (toTwo ip).continuous.measurable,
    toTuple_factor,toTuple_factor] at hq₀
  have hc : Q ∘ E=J ∘ Q := by
    funext x
    exact Prod.ext (Prod.ext (hX x) (hReadE x)) (hSp x)
  have hp : Q' ∘ slice C t=J ∘ Q' := by
    funext y
    obtain ⟨hx,hr,hz⟩ := padded_read C hn t y
    exact Prod.ext (Prod.ext hx hr) hz
  have hΓ : Γ=ν.map E := by
    change _=((wide Λ (scaledReduction ζ zeroScale) s q).map
      (VisitStackAuxiliaryFixedLengthObservedLaw.take rfl)).map E
    exact (Measure.map_map hE (measurable_take (grid:=C.p) rfl)).symm
  rw [hΓ]
  change (ν.map E).map Q=(ν'.map (slice C t)).map Q'
  rw [Measure.map_map Q.continuous.measurable hE,Measure.map_map Q'.continuous.measurable hEp,hc,hp,
    ←Measure.map_map hJs Q.continuous.measurable,←Measure.map_map hJs Q'.continuous.measurable]
  exact congrArg (Measure.map J) hq₀

end
end ColdStartV13.V0808GainRootKept
#assert_standard_axioms ColdStartV13.V0808GainRootKept.root_priced
#assert_standard_axioms ColdStartV13.V0808GainRootKept.padded_read
#assert_standard_axioms ColdStartV13.V0808GainRootKept.actual_post
