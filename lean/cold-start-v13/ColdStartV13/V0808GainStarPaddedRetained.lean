import ColdStartV13.V0808GainRetainedRawCore
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarZeroRootRead
import ColdStartV13.V0808TimeSampledLiteralRate
import ColdStartV13.VisitStackAuxiliaryFixedLengthDensity
import ColdStartV13.VisitStackAuxiliaryRetainKeep
import ColdStartV13.V0806InitialAmbientJets

/-! Forget the exact same unused rows on the compact gain array and
the padded time array. These ambient spaces are not identified. -/
namespace ColdStartV13.V0808GainStarPaddedRetained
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
open scoped BigOperators
noncomputable section
variable {d m n p h : ℕ}
local notation "X" => Space d
local notation "K" => (X×X)×X

theorem padded_read (C : Data d) (hn : 0<n) (y : State d (n+1)) :
    let a : Fin (n+1) := ⟨0,by omega⟩
    let z := Fin.last n
    let E := slice C (1/2) y
    (E.1=y.1) ∧ peek a E=initialMomentumAt C.frame C.p1 ((1,y.1),peek a y) ∧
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
  let v := initialMomentumAt C.frame C.p1 ((1,y.1),peek a y)-peek a y
  have hE : E=y+atom a v := by
    change slice C (1/2) y=_
    rw [V0808ClosedNativeChart.half]
    apply Prod.ext
    · change y.1=y.1+0
      rw [add_zero]
    · unfold replaceRow
      change y.2+root (V0808ClosedNativeChart.momentum C 1 y.1 (root.adjoint y.2)-root.adjoint y.2)=_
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

/-- After the original full-tree chart on the compact law and the
original half-clock slice on the padded law, the three actual kept
reads still have identical distributions. Neither ambient law is
replaced; the only law comparison takes place on these three reads. -/
theorem actual_post (C : Data d) (H : C.H=h+1) (hn : 0<n)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p (h+1))
    {s q : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hq : 10≤q)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x)
    (hLaw : (momentumObservedLaw Λ (precisionGain q) (Real.sqrt (1-(precisionGain q)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k)
    (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ)
    (hm : StarMaterial C H E c) (hE : Measurable E)
    (hX : ∀x,(E x).1=x.1)
    (hSp : ∀x,peek (Fin.last (physicalCount C.p h+size C.p h)) (E x)=
      peek (Fin.last (physicalCount C.p h+size C.p h)) x) :
    let a := slot (p:=C.p) (h:=h) none
    let z := Fin.last (physicalCount C.p h+size C.p h)
    let a' : Fin (n+1) := ⟨0,by omega⟩
    let z' := Fin.last n
    let Γ := observed Λ (scaledReduction ζ zeroScale) s q rfl E
    let Γ' := (densityLaw (vol d (n+1)) (raw k (b (coeff n s) q))).map (slice C (1/2))
    Γ.map (tuple a z)=Γ'.map (tuple a' z') := by
  intro a z a' z' Γ Γ'
  let ic := ports a z (not_spare none)
  let ip := ports a' z' (by intro he; have hw := congrArg Fin.val he; change 0=n at hw; omega)
  let Q := tuple (d:=d) a z
  let Q' := tuple (d:=d) a' z'
  let ν := observed Λ (scaledReduction ζ zeroScale) s q rfl (id : State d (M C.p h)→State d (M C.p h))
  let ν' := densityLaw (vol d (n+1)) (raw k (b (coeff n s) q))
  let J := fun y : K=>
    ((y.1.1,initialMomentumAt C.frame C.p1 ((1,y.1.1),y.1.2)),y.2)
  have hClock : (1/2:ℝ)∈Icc (0:ℝ) (1/2) := by constructor <;> norm_num
  obtain ⟨e,he,_,_,_,_,_,_,hRead₀,_,_,_⟩ := V0806InitialAmbientJets.actual (h:=h) C a hClock
  have hRead : ∀ x z,e (x,z)=(x,initialMomentumAt C.frame C.p1 ((1,x),z)) := by
    intro x z
    simpa only [show 2*(1/2:ℝ)=1 by norm_num] using hRead₀ x z
  have hJ : J=(fun y : K=>(e y.1,y.2)) := by
    funext y
    exact Prod.ext (hRead y.1.1 y.1.2).symm rfl
  have hJs : Measurable J := by
    rw [hJ]
    have he' : Continuous (fun w : X×X => (e w : X×X)) := he.continuous
    have hJc : Continuous (fun y : K=>((e y.1 : X×X),y.2)) :=
      (he'.comp (continuous_fst : Continuous (Prod.fst : K→X×X))).prodMk continuous_snd
    exact Continuous.measurable (α:=K) (γ:=K) hJc
  have hEp : Measurable (slice (d:=d) (n:=n) C (1/2)) := by
    obtain ⟨e,he⟩ := V0808ClosedNativeChart.smooth (d:=d) (n:=n) C
    obtain ⟨hEq,hCont,_⟩ := he (1/2) (by constructor <;> norm_num)
    rw [←show (e (1/2) : State d (n+1)→State d (n+1))=slice C (1/2) from funext hEq]
    exact hCont.continuous.measurable
  have hν := actual_raw Λ C.p1 hn ζ hs hq k hk hkP hLaw
  change ν.map (toTwo ic)=ν'.map (toTwo ip) at hν
  have hq₀ := congrArg (Measure.map (tuple (d:=d) (m:=2) 0 1)) hν
  rw [Measure.map_map (tuple (d:=d) (m:=2) 0 1).continuous.measurable (toTwo ic).continuous.measurable,
    Measure.map_map (tuple (d:=d) (m:=2) 0 1).continuous.measurable (toTwo ip).continuous.measurable,
    toTuple_factor,toTuple_factor] at hq₀
  have hc : Q ∘ E=J ∘ Q := by
    funext x
    exact Prod.ext (Prod.ext (hX x) (V0808GainStarNoDirect.root_read C H E c hm x)) (hSp x)
  have hp : Q' ∘ slice C (1/2)=J ∘ Q' := by
    funext y
    obtain ⟨hx,hr,hz⟩ := padded_read C hn y
    exact Prod.ext (Prod.ext hx hr) hz
  have hΓ : Γ=ν.map E := by
    change _=((wide Λ (scaledReduction ζ zeroScale) s q).map
      (VisitStackAuxiliaryFixedLengthObservedLaw.take rfl)).map E
    exact (Measure.map_map hE (measurable_take (grid:=C.p) rfl)).symm
  rw [hΓ]
  change (ν.map E).map Q=(ν'.map (slice C (1/2))).map Q'
  rw [Measure.map_map Q.continuous.measurable hE,Measure.map_map Q'.continuous.measurable hEp,hc,hp,
    ←Measure.map_map hJs Q.continuous.measurable,←Measure.map_map hJs Q'.continuous.measurable]
  exact congrArg (Measure.map J) hq₀

end
end ColdStartV13.V0808GainStarPaddedRetained
#assert_standard_axioms ColdStartV13.V0808GainStarPaddedRetained.actual_post
#print axioms ColdStartV13.V0808GainStarPaddedRetained.actual_post
