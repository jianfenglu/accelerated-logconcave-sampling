import ColdStartV13.VisitStackAuxiliaryActualLayersLiteral
import ColdStartV13.VisitStackAuxiliaryOriginalDeckSame
import ColdStartV13.VisitStackAuxiliaryBPNativeShear
import ColdStartV13.ClockScheduledHstarPrice

namespace ColdStartV13.VisitStackAuxiliaryBPActualDeck
open Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitTriangularTrace
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLayers
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitTerminalRealizeInput ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitFiniteRayEnvelope ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
open ColdStartV13.VisitRootMomentumInverse ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.GainActualForwardClock ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitTerminalAllVisitChart (zeroGain)
open ColdStartV13.VisitTerminalActualTreeShear (shear)
open ColdStartV13.VisitStackAuxiliaryBPNativeShear (shearPack)
open ColdStartV13.VisitFreshLiteralPair (correction)
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 900000
variable {d h : ℕ}
local notation "X" => Space d

/-- Preserve the originally selected terminal chart. The full local
descendants-first deck and the root B_c factor are identified by
all actual readouts on the same compatible native coordinates. The
selected chart, old density, and exposed fitted fibres agree
pointwise, not just in law. -/
theorem actual (D : Data d) (g₁ g₂ : ℝ)
    (C : State d (M D.p h)≃State d (M D.p h))
    (hC : ∃E : B D.p h d≃B D.p h d,C=native E)
    (hY : ∀x,(C x).1=rootReadout D.frame g₁ g₂ 1 (draw g₁ g₂ (pack D.p h d x)))
    (hZ : ∀x,(C x).1=x.1+(1/2:ℝ) • peek (slot none) (C x))
    (hRows : ∀x (w : N D.p h),
      (peek (slot (some (.inl w))) (C x),peek (slot (some (.inr w))) (C x))=
        actualLocalReadout D.frame g₁ g₂ w.val zeroGain (draw g₁ g₂ (pack D.p h d x))) :
    ∃ (center : N D.p h→B D.p h d→X)
      (φ : N D.p h→X→(X×X)≃(X×X)) (θ : X→X≃X),
      let L := full level center φ h
      let R := extend (Equiv.refl X) (id : X→X) θ
      let E₀ := L.trans (Equiv.prodCongr R (Equiv.refl (N D.p h→X×X)))
      C=native (E₀.trans (shearPack (1/2))) ∧
      ContDiff ℝ 3 E₀ ∧ ContDiff ℝ 3 E₀.symm ∧
      (∀w,ContDiff ℝ 3 (center w)) ∧
      (∀w,ContDiff ℝ 3 (fun a : X×(X×X)=>φ w a.1 a.2)) ∧
      (∀w,ContDiff ℝ 3 (fun a : X×(X×X)=>(φ w a.1).symm a.2)) ∧
      ContDiff ℝ 3 (fun a : X×X=>θ a.1 a.2) ∧
      ContDiff ℝ 3 (fun a : X×X=>(θ a.1).symm a.2) ∧
      (∀x z,θ x z=z-∑j,primitiveWeight D.p D.p1 1 j • D.frame.force (rootRadius D.p j)
        (D.frame.rootSolve x z j)) ∧
      (∀w : N D.p h,∀x z,
        let hr := radius_bounds D.frame.q_pos D.frame.q_ceil w.val.2.1 (rayPath w.val)
        φ w x z=z+correction D.frame hr.1 hr.2 zeroGain x z) ∧
      (∀x w,center w (earlier level (level w) (pack D.p h d x))=
        centerRay D.frame g₁ g₂ w.val (draw g₁ g₂ (pack D.p h d x))) := by
  have hA : 90≤D.A := by have := D.hA; omega
  obtain ⟨center,φ,hc,hφ,hφI,hcenter,hform,hRead⟩ :=
    VisitStackAuxiliaryActualLayersLiteral.actual hA D.k16 rfl D.cut D.hk D.hsc D.hU
      D.hlip D.x₀ D.hmode h
  obtain ⟨θ,hθ,hRoot,hθC,hθI⟩ := actual_initial_momentum_diffeomorphism_three
    (depth:=h) hA D.k16 rfl D.cut D.hk D.hsc D.hU D.hlip D.x₀ D.hmode 1 (by constructor <;> norm_num)
  let L := full level center φ h
  let R := extend (Equiv.refl X) (id : X→X) θ
  let E' := Equiv.prodCongr R (Equiv.refl (N D.p h→X×X))
  let E₀ := L.trans E'
  have hR := extend_jets (Equiv.refl X) id θ contDiff_id contDiff_id contDiff_id hθC hθI
  have hE' : ContDiff ℝ 3 E' := (hR.1.comp contDiff_fst).prodMk contDiff_snd
  have hE'I : ContDiff ℝ 3 E'.symm := (hR.2.comp contDiff_fst).prodMk contDiff_snd
  have hL := jets level center hc φ hφ hφI h
  have hRoot' (z : Input D.p (h+1) d) :
      z.1.1+(1/2:ℝ) • θ z.1.1 (comparisonZ g₁ g₂ z)=rootReadout D.frame g₁ g₂ 1 z :=
    (hRoot g₁ g₂ z).symm
  have hSame := VisitStackAuxiliaryOriginalDeckSame.actual D.frame g₁ g₂ C hC center φ θ
    hY hZ hRows hRoot' (fun z w=>hRead g₁ g₂ z w)
  let S := B D.p h d
  have hEeq : E₀.trans (shearPack (1/2))=
      L.trans (Equiv.prodCongr (R.trans (shear (1/2))) (Equiv.refl (N D.p h→X×X))) := by
    apply Equiv.ext
    intro x
    rfl
  have hSame' : C=native (E₀.trans (shearPack (1/2))) :=
    hSame.trans (congrArg (fun e : S≃S=>native e) hEeq.symm)
  refine ⟨center,φ,θ,hSame',hE'.comp hL.1,hL.2.comp hE'I,
    hc,hφ,hφI,hθC,hθI,hθ,hform,?_⟩
  intro x w
  let z := draw g₁ g₂ (pack D.p h d x)
  have he := hcenter g₁ g₂ z w
  have hz : source (p:=D.p) (depth:=h) g₁ g₂ z=pack D.p h d x := realized g₁ g₂ _
  have he' : center w (earlier level (level w) (source (p:=D.p) (depth:=h) g₁ g₂ z))=
      centerRay D.frame g₁ g₂ w.val z := he
  exact (congrArg (fun v=>center w (earlier level (level w) v)) hz).symm.trans he'

end
end ColdStartV13.VisitStackAuxiliaryBPActualDeck
#print axioms ColdStartV13.VisitStackAuxiliaryBPActualDeck.actual
