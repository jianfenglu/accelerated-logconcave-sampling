import ColdStartV13.V0806RawTraceRealization
import ColdStartV13.V0806ChronologicalMask
import ColdStartV13.V0806InitialDensityFourth
import ColdStartV13.VisitPostChartGatedAssembly

namespace ColdStartV13.V0806SignedDensityFourth
open Set MeasureTheory ProbabilityTheory Module
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitAncestralStack ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.VisitFiniteRayEnvelope ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitTriangularTrace
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitStackAuxiliaryFullChronology (fullSlots rows_nodup atNode)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitTerminalAllNodeTape (B N source)
open ColdStartV13.VisitNativeTraceReinsertion (chart)
open ColdStartV13.VisitTerminalFullArrayPack (native)
open ColdStartV13.VisitPostChartFourthTransport (fourth price)
open ColdStartV13.VisitPostChartPhysicalRaw (rawCap)
open ColdStartV13.VisitTerminalSharpShear (cap)
open ColdStartV13.VisitActualTameRetained (rawLaw_probability)
open ColdStartV13.VisitTerminalAllLabels (paths paths_inj size)
open ColdStartV13.VisitReducedInitialRow (paddedRows)
open ColdStartV13.VisitActualMixedGainTape (paddedRows_length)
open ColdStartV13.QuadratureError (node_mem_unitInterval)
open ColdStartV13.Quadrature (node)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open V0806ChronologicalMask (Spec)
open scoped ContDiff NNReal ENNReal BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

set_option maxHeartbeats 800000 in
/-- The fourth price applies to every continuous nonnegative density
of the *unique original selected chronological chart*. The universal
exponent does not depend on the path, dimensions, clock or precision. -/
theorem paid :
    ∃ K : ℕ,∀{d h : ℕ} (C : Data d) (_height : C.H=h+1) (i j : Clock C.p)
      (hi : i∈rootIndices C.p) (l : List (Clock C.p)) (hl : l.length+1≤h) (u : UBox),
    let w := rayAt i l (Nat.le_of_succ_le hl)
    let r := fullSlots i hi (j::l) hl
    let hr := rows_nodup i hi (j::l) hl
    ∀e : Tape (Space d) (l.length+1)≃Tape (Space d) (l.length+1),
      (∀ g₁ g₂ (z : Input C.p (h+1) d),
        e (rawTrace g₁ g₂ i z l,actualW w z,actualG g₁ g₂ w z)=
          (obsTrace C.frame C.p1 g₁ g₂ i z l (Nat.le_of_succ_le hl),actualLocalReadout C.frame g₁ g₂ w u z)) →
      V0806InitialDensityFourth.Paid C (chart r hr e) K := by
  obtain ⟨K,hBudget⟩ := VisitPostChartManuscriptCost.quantitative 20
  refine ⟨K,?_⟩
  intro d h C height i j hi l hl u w r hr e he
  let v := node ((2^C.p)^2) i
  have hv := node_mem_unitInterval ((2^C.p)^2) i
  have hA : 90≤C.A := by have := C.hA; omega
  have hH : C.H≤C.k := Nat.div_le_self _ _
  have hh : h=C.H-1 := by omega
  obtain ⟨σ,hσ⟩ := V0806ChronologicalMask.prefix_mask C.frame C.p1 i hi l (Nat.le_of_succ_le hl)
  let mask := Function.update σ (atNode i hi l (by omega)) (some u)
  let f := fun a b (z : Input C.p (h+1) d)=>
    (obsTrace C.frame C.p1 a b i z l (Nat.le_of_succ_le hl),actualLocalReadout C.frame a b w u z)
  have hm : Spec C.frame C.p1 i hi (j::l) hl f mask := V0806ChronologicalMask.append j l hl hσ u
  obtain ⟨E,hE,hI,hL,hInv,hread⟩ := VisitPostChartGatedHead.actual hA C.k16 rfl C.cut C.hk C.hsc
    C.hU C.hlip C.x₀ C.hmode h (by omega) v hv mask
  have htape (a b : ℝ) (z : Input C.p (h+1) d) : e (rawTrace a b i z (j::l))=f a b z := by
    exact (congrArg e (V0806RawTraceRealization.input_pair i j l hl a b z)).trans (he a b z)
  have hEq : chart r hr e=native E := V0806ChronologicalMask.identify C.frame C.p1 i hi (j::l) hl f mask hm e htape E
    (fun a b z=>⟨Prod.ext (hread a b z).1 (hread a b z).2.1,(hread a b z).2.2.2⟩)
  obtain ⟨hC,hCi,_,_,_⟩ := VisitTerminalFullArrayPack.actual E hE hI
  obtain ⟨hhF,hhI⟩ := VisitTerminalAmbientPrice.ambient E hL hInv
  rw [hEq]
  intro history step time a b ζ hζ hζ' p hp hM μ ν ψ hψ hpos hLaw
  let n := M C.p h
  let L := 1+9*((n:ℝ)+1)
  let H := ((n:ℝ)+1)*(cap C.A C.k C.k16:ℝ)
  let ξ := Precision.ξ C.A C.k C.κ
  have hξ : 0<ξ := (VisitPostChartClockRank.parameters C.hA (zero_le_one.trans C.hk) C.hku).2.1
  let : IsProbabilityMeasure μ := rawLaw_probability C.frame h ξ history step (h+1) (size C.p h)
    time a b (paths C.p h) ζ p
  let Q := ENNReal.ofReal (rawCap d ((paddedRows C.p (h+1) (size C.p h) a b).length+1) ξ)
  have hSrc : ∃g,μ=densityLaw _ g ∧ ContDiff ℝ 2 g ∧ (∀z,0<g z) ∧ fourth μ g≤Q :=
    VisitPostChartPhysicalRaw.native C.frame h hξ history step (h+1) (size C.p h) time C.p1
      a b (paths C.p h) (paths_inj C.p h) ζ hζ hζ' hp
  have hJet (x : State d n) : ‖fderiv ℝ (fderiv ℝ (⇑(native E))) x‖≤H :=
    ((hC.fderiv_right (m:=1) (by norm_num)).differentiable_one x).hasFDerivAt.le_of_lipschitz hhF.dlip
  have hl : 0≤L := by dsimp only [L]; positivity
  have hs : 0≤H := by dsimp only [H]; positivity
  obtain ⟨g,hg,hgC,hgP,hfour⟩ := VisitPostChartNative.reindexed hM μ hSrc (native E) hC hCi hl hs
    (fun x=>(hCi.differentiable (by norm_num) (native E x)).hasFDerivAt.le_of_lipschitz hhI) hJet
  let : (vol d n).IsAddHaarMeasure := by unfold vol; infer_instance
  have eψ := V0806InitialAllDensityJets.unique_density (vol d n) ψ g hψ hgC.continuous hpos
    (fun x=>(hgP x).le) (hLaw.symm.trans hg)
  rw [eψ]
  apply hfour.trans
  dsimp only [Q]
  rw [hM]
  subst h
  have hGeom := VisitPostChartGeometricCost.physical hA C.k16 rfl C.cut
  have hs₁ : H≤((2:ℝ)^C.L)^20 := by
    change ((VisitTerminalFullArrayPack.M (C.s*C.A) (C.k/2-1):ℝ)+1)*(cap C.A C.k C.k16:ℝ)≤
      ((2:ℝ)^Precision.bits C.A C.k C.s)^20
    simpa only [cap,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat] using hGeom.2
  exact hBudget C.hA (zero_le_one.trans C.hk) C.hku hl hGeom.1 hs hs₁

#print axioms paid
end
end ColdStartV13.V0806SignedDensityFourth

#assert_standard_axioms ColdStartV13.V0806SignedDensityFourth.paid
