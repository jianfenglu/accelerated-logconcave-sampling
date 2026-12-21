import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitActualPathHessianPrice
import ColdStartV13.VisitCoefficientFreshPhysicalCenter
import ColdStartV13.VisitStackAuxiliaryTreeRestriction
import ColdStartV13.V0808GainPhysicalTerminalChart
import ColdStartV13.V0808GainPhysicalEndpointRead
import ColdStartV13.V0808GainFullTerminalW

/-! Full terminal chart only: all zero-gain native local blocks
and the original v=1 root. Endpoint retained K equals the initial
block, via exact Fejér integration of the fitted root primitive.
The center is written in its definitional normal form `s.1 + D s.2`;
the chart result itself does not need the separate reference Hessian or
the arbitrary root-ray chart. -/
namespace ColdStartV13.V0808GainEndpointStarMaterial
open Set MeasureTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M N size slot not_spare)
open ColdStartV13.VisitTerminalAllNodeTape (B source)
open ColdStartV13.VisitTerminalFullArrayPack (pack native)
open ColdStartV13.VisitTerminalRealizeInput (draw realized)
open ColdStartV13.VisitTerminalAllVisitChart (zeroGain)
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
open ColdStartV13.VisitRootMomentumInverse (primitiveWeight)
open ColdStartV13.VisitLocalActualRayEnvelope (actualLocalReadout)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (read_keep_root)
open ColdStartV13.VisitCoefficientSplitArray (keep)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open ColdStartV13.VisitActualPathHessianPrice (pathRead pathRadius)
open ColdStartV13.ComparisonPhysicalDraws (Input comparisonZ readBlock)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.VisitGrid (Clock)
open ColdStartV13.InitialBlockCoordinates (initialBlock)
open scoped BigOperators ContDiff ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- The whole-tree branch is an original full-array star chart, not
a linear ancestral Tape. Preserve its actual same-chart realization
rather than pretending a Book for a single path covers all its rows. -/
def StarMaterial {h : ℕ} (C : Data d) (_H : C.H=h+1)
    (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ) : Prop :=
  ∃ E₀ : B C.p h d≃B C.p h d,
    E=native E₀ ∧ c=(fun i=>if i=slot (p:=C.p) (h:=h) none then (1/2:ℝ) else 0) ∧
    ContDiff ℝ 3 E₀ ∧ ContDiff ℝ 3 E₀.symm ∧
    ∀ g₁ g₂ (z : Input C.p (h+1) d),
      let out := E₀ (source g₁ g₂ z)
      out.1.1=z.1.1 ∧
      out.1.2=comparisonZ g₁ g₂ z-∑ j,primitiveWeight C.p C.p1 1 j •
        C.frame.force (ComparisonTableTree.rootRadius C.p j)
          (C.frame.rootSolve z.1.1 (comparisonZ g₁ g₂ z) j) ∧
      rootReadout C.frame g₁ g₂ 1 z=z.1.1+(1/2:ℝ) • out.1.2 ∧
      ∀ w : N C.p h,out.2 w=actualLocalReadout C.frame g₁ g₂ w.val zeroGain z

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice) :
    let h := C.H-1
    let S := State d (M C.p h)
    let Y := ArraySpace (Total C.p C.H+1) d
    let j : C.Idx := some none
    let r := pathRadius (C.w t u j).d
    let sp := Fin.last (physicalCount C.p h+size C.p h)
    ∃ (H : C.H=h+1) (E : S≃S) (c : Fin (M C.p h)→ℝ),
      let D := (lift (d:=d) c).adjoint
      StarMaterial C H E c ∧ ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm ∧ (∀ y : S,(E y).1=y.1) ∧
      (∀ y : S,peek sp (E y)=peek sp y) ∧
      (∀ (y : S) (a : X),E (y+atom sp a)=E y+atom sp a) ∧
      c sp=0 ∧ r^2=1-(∑ k,(c k)^2) ∧ 0<r ∧ r≤1 ∧
      (∀ (x : X) (y : Y),(E (take H (x,y))).1+D (E (take H (x,y))).2=
        pathRead x (C.w t u j).d (C.obs t u j x) (keep y)) ∧
      ∀ (x z : X) (y : Y) (v : Fin (M C.p h)→ℝ), (∑ k,(v k)^2≤4) →
        ENNReal.ofReal (‖displacement E v (take H (x,y)) z‖^2)≤
          ENNReal.ofReal (C.q⁻¹^100*C.a)*
            weighted t (fun k=>ENNReal.ofReal (VisitCoefficientRetainedRows.row C t u x k y z)) := by
  intro h S Y j r sp
  have hA : 90≤C.A := by have := C.hA;omega
  have hH : C.H=h+1 := by
    have hK := C.k16
    change C.k/2=C.k/2-1+1
    omega
  have hChart : ∃ E₀ : B C.p h d≃B C.p h d,ContDiff ℝ 3 E₀ ∧ ContDiff ℝ 3 E₀.symm ∧
      ∀ g₁ g₂ (z : Input C.p (h+1) d),
        let out := E₀ (source g₁ g₂ z)
        out.1.1=z.1.1 ∧
        out.1.2=comparisonZ g₁ g₂ z-∑ j,primitiveWeight C.p C.p1 1 j •
          C.frame.force (ComparisonTableTree.rootRadius C.p j)
            (C.frame.rootSolve z.1.1 (comparisonZ g₁ g₂ z) j) ∧
        rootReadout C.frame g₁ g₂ 1 z=z.1.1+(1/2:ℝ) • out.1.2 ∧
        ∀ w : N C.p h,out.2 w=actualLocalReadout C.frame g₁ g₂ w.val zeroGain z :=
    V0808GainPhysicalTerminalChart.actual hA C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode h
  obtain ⟨E₀,he,hei,hRead⟩ := hChart
  let E : S≃S := native E₀
  let k := slot (p:=C.p) (h:=h) none
  let c := fun i : Fin (M C.p h)=>if i=k then (1/2:ℝ) else 0
  obtain ⟨hE,hI,hNative,hSp,hTrans⟩ := VisitTerminalFullArrayPack.actual E₀ he hei
  have hPort (y : S) :
      let z := draw 0 0 (pack C.p h d y)
      (E y).1=y.1 ∧
      peek k (E y)=comparisonZ 0 0 z-∑ j,primitiveWeight C.p C.p1 1 j •
        C.frame.force (ComparisonTableTree.rootRadius C.p j)
          (C.frame.rootSolve z.1.1 (comparisonZ 0 0 z) j) ∧
      rootReadout C.frame 0 0 1 z=y.1+(1/2:ℝ) • peek k (E y) ∧
      ∀ w : N C.p h,(peek (slot (some (.inl w))) (E y),peek (slot (some (.inr w))) (E y))=
        actualLocalReadout C.frame 0 0 w.val zeroGain z := by
    intro z
    obtain ⟨hx,hz,hR,hA⟩ := hRead 0 0 z
    have hSource : E₀ (source 0 0 z)=pack C.p h d (E y) :=
      (congrArg (fun a : B C.p h d=>E₀ a) (realized 0 0 (pack C.p h d y))).trans (hNative y).symm
    rw [hSource] at hx hz hR hA
    exact ⟨hx,hz,hR,hA⟩
  have hR : r=Real.sqrt (1-(1/2:ℝ)^2) := by
    change Real.sqrt (1-∑ _i : Fin 1,(1/2:ℝ)^2)=_
    simp
  have hMass : (∑ i,(c i)^2)=(1/2:ℝ)^2 := by
    unfold c
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  have hStar : StarMaterial C hH E c := ⟨E₀,rfl,rfl,he,hei,hRead⟩
  refine ⟨hH,E,c,hStar,hE,hI,fun y=>(hPort y).1,hSp,hTrans,?_,?_,?_,?_,?_,?_⟩
  · have hs : sp≠k := (not_spare none).symm
    simp [c,hs]
  · rw [hR,hMass,Real.sq_sqrt (by norm_num)]
  · rw [hR];positivity
  · rw [hR]; exact Real.sqrt_le_one.mpr (by norm_num)
  · intro x y
    let raw := take hH (x,y)
    let z := draw 0 0 (pack C.p h d raw)
    have hZ₀ : comparisonZ 0 0 z=readBlock (0:Fin (Total C.p C.H)) (keep y) := by
      let y' : ArraySpace (Total C.p (h+1)+1) d := (congrArg (fun j=>Total C.p j+1) hH) ▸ y
      have h0 := read_keep_root (p:=C.p) (h:=h) y'
      have hCast (n : ℕ) (hn : n=h+1) (a : ArraySpace (Total C.p n+1) d) :
          readBlock (0:Fin (Total C.p n)) (keep a)=
            readBlock 0 ((congrArg (fun j=>Total C.p j+1) hn) ▸ a) := by
        subst n
        exact VisitCoefficientFreshPhysicalCenter.keep_block 0 a
      have h := congrArg (fun a : B C.p h d=>a.1.2) (realized 0 0 (pack C.p h d raw))
      exact h.trans (h0.trans (hCast C.H hH y).symm)
    have hL (a : S) : (lift (d:=d) c).adjoint a.2=(1/2:ℝ) • peek k a := by
      ext i
      simp only [adjoint_apply_coord, c, PiLp.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single k]
      · simp; rfl
      · intro j _ hj
        simp [hj]
      · simp
    change (E raw).1+(lift (d:=d) c).adjoint (E raw).2=_
    rw [(hPort raw).1,hL (E raw),(hPort raw).2.1,hZ₀]
    rw [V0808GainPhysicalEndpointRead.actual_Bc C.frame C.p1]
    let Bc := initialBlock C.frame (x,readBlock (0:Fin (Total C.p C.H)) (keep y))
    change x+(1/2:ℝ) • Bc=x+∑ _i : Fin 1,(1/2:ℝ) • Bc
    rw [Fin.sum_univ_one]
  · intro x z y v hv
    exact V0808GainFullTerminalW.actual C hH E₀ (hE.differentiable (by norm_num))
      (fun y=>(hPort y).2.2.1) (fun y w=>(hPort y).2.2.2 w) ht u x z y v hv

#print axioms actual
#assert_standard_axioms ColdStartV13.V0808GainEndpointStarMaterial.actual
end
end ColdStartV13.V0808GainEndpointStarMaterial
