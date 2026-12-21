import ColdStartV13.V0808GainCompactStaticRead
import ColdStartV13.V0808GainAllChartBook
import ColdStartV13.V0808GainMaximumReadback
import ColdStartV13.V0808CanonicalOldLikelihood
import ColdStartV13.V0808GainOmegaAverage
import ColdStartV13.VisitCoefficientSourceAddresses
import ColdStartV13.StandardAxiomAudit

/-! An entering row is its exact predecessor grid row at outIndex.
Its clock, full original reduction, reference radius and physical
center are all unchanged. The old auxiliary coordinate has zero
coefficient; no new estimate for a different controller is needed. -/
namespace ColdStartV13.V0808GainChronologicalPrefixReduce
open Set MeasureTheory ProbabilityTheory
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledPathWords (prefixWord addOutput addCube more_read)
open ClockScheduledRetainedColumn (reads)
open ClockScheduledTableAddresses (Root Prefix)
open VisitGrid (Clock Cube outIndex out_coords last_node mid_node)
open VisitCoefficientSourceAddresses (prefixAddr grid native_read prefix_at grid_at)
open VisitActualPathHessianPrice (pathRadius pathRead)
open ComparisonTableTree (radius_output)
open V0808GainMaximumReadback (Path t₀ Kpath rowZ)
open V0808GainAllChartBook (height)
open VisitLengthOmega (omega)
open VisitLengthDensity (hi)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "rootRow" => VisitCoefficientSourceAddresses.root

def leaf (C : Data d) (j : C.Idx) : Prop :=
  match j with
  | none => True
  | some none => False
  | some (some (_,none)) => True
  | some (some (_,some (_,none))) => False
  | some (some (_,some (_,some _))) => True

theorem word_transfer (C : Data d) (t : ℝ) (u : C.ClockChoice)
    (i : Root C.p) (a : Prefix C.p C.H) :
    ∃ j : C.Idx,leaf C j ∧
      (∀ (r : Path C),r.row=prefixAddr C i a→t₀ C r=t₀ C {r with row:=j}) ∧
      pathRadius (C.w t u (prefixAddr C i a)).d=pathRadius (C.w t u j).d ∧
      ∀ (x : X) (y : C.Y),pathRead x (C.w t u (prefixAddr C i a)).d
        (C.obs t u (prefixAddr C i a) x) y=pathRead x (C.w t u j).d (C.obs t u j x) y := by
  have hLen : (List.ofFn a.2).length<C.H-1 := (show (List.ofFn a.2).length=a.1.val from List.length_ofFn).trans_lt a.1.isLt
  rcases hL : List.ofFn a.2 with _|⟨k,L⟩
  · have hW : C.w t u (prefixAddr C i a)=C.w t u (rootRow C i) := by
      change prefixWord C.q i.val (List.ofFn a.2)=ClockScheduledPathWords.rootWord i.val
      exact (congrArg (prefixWord C.q i.val) hL).trans rfl
    refine ⟨rootRow C i,trivial,?_,congrArg (fun w : ClockScheduledPathWords.Word C.p C.Y X=>pathRadius w.d) hW,?_⟩
    · intro r hr
      change r.row.elim r.start.val (ClockScheduledTableAddresses.time C.p C.H)=
        (rootRow C i).elim r.start.val (ClockScheduledTableAddresses.time C.p C.H)
      exact (congrArg (fun q : C.Idx=>q.elim r.start.val
        (ClockScheduledTableAddresses.time C.p C.H)) hr).trans rfl
    · intro x y
      rw [native_read,native_read,hW]
  have hTail : L.length<C.H-1 := by rw [hL,List.length_cons] at hLen;omega
  let a' : Prefix C.p C.H := ⟨⟨L.length,hTail⟩,L.get⟩
  let v := outIndex k
  let j := grid C i a' v
  have ha' : List.ofFn a'.2=L := List.ofFn_get L
  refine ⟨j,trivial,?_,?_,?_⟩
  · intro r hr
    change r.row.elim r.start.val (ClockScheduledTableAddresses.time C.p C.H)=
      j.elim r.start.val (ClockScheduledTableAddresses.time C.p C.H)
    exact (congrArg (fun q : C.Idx=>q.elim r.start.val
      (ClockScheduledTableAddresses.time C.p C.H)) hr).trans rfl
  · rw [(prefix_at C t u i a 0 0).1,(grid_at C t u i a' v 0 0).1,hL,ha']
    exact (radius_output C.frame.q_pos C.frame.q_ceil C.p1 i.val k L).symm
  · intro x y
    rw [native_read,native_read]
    change ClockScheduledPathWords.read C.frame (reads C.p C.H d)
      (prefixWord C.q i.val (List.ofFn a.2)) (x,y)=
      ClockScheduledPathWords.read C.frame (reads C.p C.H d)
        (addCube (q:=C.q) (L:=C.L) (prefixWord C.q i.val (List.ofFn a'.2)) i.val (List.ofFn a'.2) v) (x,y)
    rw [hL,ha',prefixWord,addOutput,addCube,more_read,more_read,more_read]
    have ht : VisitGrid.tAt C.p (C.q^2) v=VisitShift.endpoint (C.q^2) := (out_coords C.p1 k (C.q^2) C.L).1
    have hz : VisitGrid.θAt C.p (C.q^2) C.L v=0 := (out_coords C.p1 k (C.q^2) C.L).2
    have h₁ : Quadrature.node (2^C.p) v.2.1=1 := last_node C.p
    have h₂ : Quadrature.node (2^C.p) v.2.2=1/2 := mid_node C.p1
    have hv : (v.1 : ℕ)=(k : ℕ) := rfl
    rw [ht,hz,h₁,h₂,mul_zero,zero_smul,add_zero,hv]

set_option maxHeartbeats 1450000 in
theorem transfer (C : Data d) {ξ : ℝ} (hξ : 0<ξ) (hist : ℕ→ℝ×ℝ) (step : ℕ)
    (r : Path C) (i : Root C.p) (a : Prefix C.p C.H) (hr : r.row=prefixAddr C i a) :
    let Λ := phaseLaw C.frame (C.H-1) ξ hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (C.H-1) ξ hist (step+1)).1
    ∃ r' : Path C,leaf C r'.row ∧ t₀ C r=t₀ C r' ∧
      omega d (step+1) (Kpath C Λ r)=omega d (step+1) (Kpath C Λ r') := by
  intro Λ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (C.H-1) ξ hist (step+1)).1
  let h := C.H-1
  let H : C.H=h+1 := height C
  obtain ⟨j,hj,hTime,hRad,hRead⟩ := word_transfer C r.start r.clock i a
  let r' := {r with row:=j}
  refine ⟨r',hj,hTime r hr,?_⟩
  obtain ⟨E,c,_,hE,hI,_,_,_,_,_,hRad₀,hRad₁,hCenter,_⟩ :=
    V0808GainAllChartBook.actual C r.start.property r.clock r.row
  let D := (lift (d:=d) c).adjoint
  let ρ := pathRadius (C.w r.start r.clock r.row).d
  have hRad' : ρ=pathRadius (C.w r.start r.clock j).d := by unfold ρ; rw [hr]; exact hRad
  have hCtr' (x : X) (y : ArraySpace (ClockScheduledRetainedColumn.Total C.p C.H+1) d) :
      (E (VisitStackAuxiliaryFixedLengthObservedLaw.take H (x,y))).1+
        D (E (VisitStackAuxiliaryFixedLengthObservedLaw.take H (x,y))).2=
        pathRead x (C.w r.start r.clock j).d (C.obs r.start r.clock j x) (VisitCoefficientSplitArray.keep y) := by
    refine (hCenter x y).trans ?_
    rw [hr]
    exact hRead x _
  let P := ComparisonMomentStep.beforeNoiseLaw (phaseLaw C.frame h ξ hist step)
    (ScheduledComparisonLaw.baseLaw C.p (h+1) d) (ScheduledComparisonLaw.length (hist step).1 (hist step).2)
    (ComparisonPhysicalDraws.frozenImpulse C.frame h (hist step).1 (hist step).2)
  let k := V0808CanonicalOldLikelihood.canonical P (ScheduledComparisonLaw.length (hist step).1 (hist step).2) ξ
  obtain ⟨_,hk⟩ := V0808CanonicalOldLikelihood.actual C.frame h hξ hist step
  unfold omega
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have hs' : s∈Icc (0:ℝ) (1/16) := ⟨hs.1.le,hs.2.le⟩
  have h₁ := V0808GainCompactStaticRead.actual C H r.start.property r.clock r.row Λ r.red hs' E
    hE.continuous hI.continuous D hRad₀ hRad₁ rfl hCenter k
    (fun p hp=>(hk p hp).1) (fun p hp=>(hk p hp).2.1) (fun p hp=>(hk p hp).2.2)
  have h₂ := V0808GainCompactStaticRead.actual C H r.start.property r.clock j Λ r.red hs' E
    hE.continuous hI.continuous D hRad₀ hRad₁ hRad' hCtr' k
    (fun p hp=>(hk p hp).1) (fun p hp=>(hk p hp).2.1) (fun p hp=>(hk p hp).2.2)
  have he : Kpath C Λ r s=Kpath C Λ r' s := congrArg ENNReal.toReal (h₁.symm.trans h₂)
  exact congrArg (fun v : ℝ=>VisitLengthOmega.timeWeight d (step+1) s * v) he

end
end ColdStartV13.V0808GainChronologicalPrefixReduce
#assert_standard_axioms ColdStartV13.V0808GainChronologicalPrefixReduce.word_transfer
#assert_standard_axioms ColdStartV13.V0808GainChronologicalPrefixReduce.transfer
