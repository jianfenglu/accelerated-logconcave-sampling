import ColdStartV13.V0808GainLiteralLocalK
import ColdStartV13.V0808GainRayBookJoin
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainRayJoin
import ColdStartV13.ClockScheduledPathWords

/-! Coefficients of the real prefix word, zero-padded at its physical
G slots, and the actual last W/G pair. No thermal probability theorem
or alternate chart is required for this deterministic K identity. -/
namespace ColdStartV13.V0808GainLiteralLocalBookK
open Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeTraceReinsertion
open ColdStartV13.ComparisonPhysicalDraws (Input comparisonZ readBlock)
open ColdStartV13.ComparisonTableTree (Frame radius radius_bounds)
open ColdStartV13.VisitStackArrayRows (Idx idxFinite read)
open ColdStartV13.VisitStackProgramRoutes (unpack)
open ColdStartV13.VisitNativeChronologicalBridge (label label_mem label_injective read_pack packs_position)
open ColdStartV13.VisitStackTapeIso (splitCLM split_pack)
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitAncestralStack
open ColdStartV13.VisitGrid (tAt θAt Clock outIndex out_coords time tilt time_bounds tilt_abs)
open ColdStartV13.VisitController (rootIndices)
open ColdStartV13.VisitShift (endpoint radial Geometry)
open ColdStartV13.Quadrature (node)
open ColdStartV13.QuadratureError (node_mem_unitInterval)
open ColdStartV13.VisitLocalReadoutGrowth (UBox)
open ColdStartV13.VisitLocalActualRayEnvelope (actualLocalReadout actualLocalReadout_node actualW actualG boxNode rayPath)
open ColdStartV13.VisitRootMomentumInverse (primitiveWeight actual_initial_momentum_diffeomorphism_three)
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout_node rootRayIndex)
open ColdStartV13.VisitFiniteRayEnvelope (centerRay)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledPathWords (rem prefixWord prefix_rem rootWord one_rem addOutput more_rem)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size)
open ColdStartV13.V0808GainPhysicalSlots (atNode fullSlots rows_nodup)
open ColdStartV13.VisitTerminalFullArrayPack (pack)
open ColdStartV13.VisitTerminalRealizeInput (draw realized)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open scoped BigOperators ContDiff ENNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
open ColdStartV13.V0808GainLiteralLocalK
  (addPair prefixCoeff observed append_mass append_observed prefix_mass
    prefix_observed exact_padded obs_head)

/-- K on the literal selected native packed read. The radius comes from
the same original prefix word and the exact appended physical pair. -/
theorem packed (C : Data d) (i : Clock C.p) (hi : i∈rootIndices C.p)
    (l : List (Clock C.p)) (hl : l.length<h) (u : UBox) :
    let w := atNode i hi l hl
    let r := radius C.q i l
    let g := time C.p (C.q^2) u.2.1
    let a := tilt (C.q^2) C.L u.2.2
    let ρ := r*radial g a
    let hh : (i::l).length≤h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    let s := fullSlots i hi (i::l) hh
    let sp := Fin.last (physicalCount C.p h+size C.p h)
    ∃ c : Fin (M C.p h)→ℝ,c sp=0 ∧ ρ^2=1-(∑ j,(c j)^2) ∧ 0<ρ ∧
      (∀ y : State d (M C.p h),(lift (d:=d) c).adjoint y.2=
        observed (addPair (prefixCoeff C.q i l) (r*g) (r*a)) (s.pack y)) ∧
      ∀ (g₁ g₂ : ℝ) (z : Input C.p (h+1) d) (y : State d (M C.p h)),
        let O := actualLocalReadout C.frame g₁ g₂ w.val u z
        s.pack y=(obsTrace C.frame C.p1 g₁ g₂ i z l hl.le,O) →
        y.1+(lift (d:=d) c).adjoint y.2=
          rawCenter C.frame g₁ g₂ i l z+(r*g) • O.1+(r*a) • O.2 := by
  intro w r g a ρ hh s sp
  have hn : s.rows.Nodup := rows_nodup i hi (i::l) hh
  have hsp : sp∉s.rows := by
    intro hmem
    change sp∈(fullSlots i hi (i::l) hh).rows at hmem
    rw [V0808GainPhysicalSlots.rows_eq] at hmem
    obtain ⟨j,_,hj⟩ := List.mem_map.mp hmem
    exact ColdStartV13.VisitStackAuxiliaryFullLabels.not_spare j hj
  let b := addPair (prefixCoeff C.q i l) (r*g) (r*a)
  obtain ⟨c,hoff,hm,hRead⟩ := exact_padded (d:=d) s hn sp hsp b
  have hr := radius_bounds C.frame.q_pos C.frame.q_ceil i l
  have hg := time_bounds C.p (C.q^2) u.2.1.2.1 u.2.1.2.2
  have ha := tilt_abs (R₀:=C.q^2) (L:=(C.L:ℝ))
    (by linarith [C.frame.L_floor]) u.2.2.2.1 u.2.2.2.2
  have hGeom : Geometry (C.q^2) C.L g a :=
    ⟨sq_pos_of_pos C.frame.q_pos,C.frame.q_ceil,C.frame.L_floor,hg.1,hg.2,ha⟩
  have hpos : 0<radial g a := by
    linarith only [hGeom.radial_bounds.2.2.1,sq_pos_of_pos C.frame.q_pos]
  refine ⟨c,hoff,?_,mul_pos hr.1 hpos,hRead,?_⟩
  · have hBase : 1-(∑ k,(prefixCoeff C.q i l k)^2)=r^2 :=
      (prefix_mass C i l).trans (prefix_rem C.frame.q_ceil i l)
    have hD : 0≤1-g^2-a^2 := by linarith only [hGeom.radial_bounds.1,sq_nonneg (radial g a)]
    have hSum : (∑ k : Idx ((i::l).length),(b k)^2)=
        (∑ k,(prefixCoeff C.q i l k)^2)+(r*g)^2+(r*a)^2 :=
      append_mass (n:=l.length) (prefixCoeff C.q i l) (r*g) (r*a)
    rw [hm,hSum]
    change (r*Real.sqrt (1-g^2-a^2))^2=_
    rw [mul_pow,Real.sq_sqrt hD,show ∑ k,(prefixCoeff C.q i l k)^2=1-r^2 by linarith only [hBase]]
    ring
  · intro g₁ g₂ z y O hy
    let π : Tape X (l.length+1)→X := fun Z=>(splitCLM (l.length+1) Z).1
    let A := unpack (s.pack y)
    have hPa : s.pack y=VisitStackProgramRoutes.pack y.1 A := packs_position s y
    have hL : π (s.pack y)=y.1 :=
      (congrArg π hPa).trans (congrArg Prod.fst (split_pack (l.length+1) y.1 A))
    have hR : π (s.pack y)=z.1.1 := (congrArg π hy).trans (obs_head C i l hl.le g₁ g₂ z)
    have hHead : y.1=z.1.1 := hL.symm.trans hR
    rw [hRead y,hy,show b=addPair (prefixCoeff C.q i l) (r*g) (r*a) from rfl,append_observed,
      hHead,←add_assoc,←add_assoc,prefix_observed C i l hl.le g₁ g₂ z]

/-- The SAME reinserted original local chart supplies K and full W. -/
theorem actual (C : Data d) (H : C.H=h+1) (i : Clock C.p) (hi : i∈rootIndices C.p)
    (l : List (Clock C.p)) (hl : l.length<h) (u : UBox) :
    let w := atNode i hi l hl
    let r := radius C.q i l
    let g := time C.p (C.q^2) u.2.1
    let a := tilt (C.q^2) C.L u.2.2
    let ρ := r*radial g a
    let S := State d (M C.p h)
    let hh : (i::l).length≤h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    let s := fullSlots i hi (i::l) hh
    let hs := rows_nodup i hi (i::l) hh
    let sp := Fin.last (physicalCount C.p h+size C.p h)
    ∃ (e : Tape X (l.length+1)≃Tape X (l.length+1)) (c : Fin (M C.p h)→ℝ),
      let E := VisitNativeTraceReinsertion.chart s hs e
      V0808GainRayRowBookWitness.LocalTape (h:=h) C i l u e ∧
      (∀ y : S,(lift (d:=d) c).adjoint y.2=
        observed (addPair (prefixCoeff C.q i l) (r*g) (r*a)) (s.pack y)) ∧
      ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm ∧ (∀ y : S,(E y).1=y.1) ∧
      (∀ y : S,peek sp (E y)=peek sp y) ∧
      (∀ (y : S) (v : X),E (y+atom sp v)=E y+atom sp v) ∧
      c sp=0 ∧ ρ^2=1-(∑ j,(c j)^2) ∧ 0<ρ ∧
      (∀ (g₁ g₂ : ℝ) (y : S),
        let z := draw g₁ g₂ (pack C.p h d y)
        let O := actualLocalReadout C.frame g₁ g₂ w.val u z
        (E y).1+(lift (d:=d) c).adjoint (E y).2=
          rawCenter C.frame g₁ g₂ i l z+(r*g) • O.1+(r*a) • O.2) ∧
      ∀ {t : ℝ},t∈Icc 0 (1/2)→∀ (choice : C.ClockChoice) (x z : X)
        (y : ArraySpace (Total C.p C.H+1) d) (b : Fin (M C.p h)→ℝ), (∑ k,(b k)^2≤4) →
        ENNReal.ofReal (‖displacement E b (take H (x,y)) z‖^2)≤
          ENNReal.ofReal (C.q⁻¹^100*C.a)*
            weighted t (fun k=>ENNReal.ofReal (VisitCoefficientRetainedRows.row C t choice x k y z)) := by
  intro w r g a ρ S hh s hs sp
  obtain ⟨e,hBook,_,_,_,hE,hI,hX,hsp,hMove,hPack,hW⟩ := V0808GainRayBookJoin.actual C H i hi l hl u
  obtain ⟨c,h0,hm,hp,hAffine,hCentre⟩ := packed C i hi l hl u
  refine ⟨e,c,hBook,hAffine,hE,hI,hX,hsp,hMove,h0,hm,hp,?_,hW⟩
  intro g₁ g₂ y
  exact hCentre g₁ g₂ (draw g₁ g₂ (pack C.p h d y)) _ (hPack g₁ g₂ y)

#print axioms actual
#assert_standard_axioms ColdStartV13.V0808GainLiteralLocalBookK.actual
end
end ColdStartV13.V0808GainLiteralLocalBookK
