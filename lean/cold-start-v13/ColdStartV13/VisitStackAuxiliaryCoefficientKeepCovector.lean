import ColdStartV13.VisitStackAuxiliaryCompactColumnPoint
import ColdStartV13.VisitStackAuxiliaryNonzeroAdjoint

namespace ColdStartV13.VisitStackAuxiliaryCoefficientKeepCovector
open MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitCoefficientFreshRefresh (port port_adj)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select tag select_actualW select_actualG select_root)
open ColdStartV13.VisitStackAuxiliaryFullLabels
open ColdStartV13.VisitCoefficientReadJets (normalizedRead z)
open ColdStartV13.VisitCoefficientPhysicalPath (active)
open ColdStartV13.VisitCoefficientEarlierCenters (noise)
open ColdStartV13.VisitStackAuxiliaryNonzeroAdjoint (pA putPair)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open scoped RealInnerProductSpace
noncomputable section
variable {d m n grid h : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace (Total grid (h+1)+1) d
local notation "Z" => ArraySpace (VisitStackAuxiliaryFullLabels.M grid h) d

/-- A supported rank-one score has exactly the same tested value on
each selected physical port, in particular for root, W and G.
The pointwise transport only uses the actual same-observation column. -/
theorem port_contract (i : Fin n ↪ Fin m) (e : Fin m→ℝ) (v w : X) (j : Fin n) :
    ⟪lift (e ∘ i) v,port j w⟫_ℝ=⟪lift e v,port (i j) w⟫_ℝ := by
  rw [←(port (d:=d) j).adjoint_inner_left,←(port (d:=d) (i j)).adjoint_inner_left,port_adj,port_adj]
  have hRead : readBlock j (lift (e ∘ i) v)=readBlock (i j) (lift e v) := by
    apply PiLp.ext
    intro k
    rfl
  exact congrArg (fun a : X=>⟪a,w⟫_ℝ) hRead

theorem root (e : Fin (Total grid (h+1)+1)→ℝ) (v w : X) :
    let I := select (p:=grid) (h:=h)
    ⟪lift (e ∘ I) v,port (slot (p:=grid) (h:=h) none) w⟫_ℝ=
        ⟪lift e v,port ((0:Fin (Total grid (h+1))).castSucc) w⟫_ℝ := by
  intro I
  rw [port_contract I e v w,show I (slot none)=0 from select_root]
  rfl

theorem pair (e : Fin (Total grid (h+1)+1)→ℝ) (v : X) (w : N grid h) (q : X×X) :
    let I := select (p:=grid) (h:=h)
    let j := tag w
    let c : Z := port (slot (some (.inl w))) q.1+port (slot (some (.inr w))) q.2
    ⟪lift (e ∘ I) v,c⟫_ℝ=⟪lift e v,putPair j q⟫_ℝ := by
  intro I j c
  change ⟪lift (e ∘ I) v,port (slot (some (.inl w))) q.1+port (slot (some (.inr w))) q.2⟫_ℝ=
    ⟪lift e v,port (noise j).castSucc q.1+port (active j).castSucc q.2⟫_ℝ
  simp only [inner_add_right,port_contract,show I (slot (some (.inl w)))=(noise j).castSucc from select_actualW w,
    show I (slot (some (.inr w)))=(active j).castSucc from select_actualG w]

/-- The actual candidate raw derivative may be given almost everywhere
on its physical compact law. At any point where that derivative is
known, this is the full local coefficient mark covector, not the
fresh zero-field specialization. -/
theorem pair_relative (μ : Measure X) (β : ℝ) (e : Fin (Total grid (h+1)+1)→ℝ)
    (w : N grid h) (y : Y) (g : Z→L[ℝ]ℝ) :
    let I := select (p:=grid) (h:=h)
    let v := z μ β (normalizedRead β e y)
    (∀s : Z,g s=⟪lift (e ∘ I) v,s⟫_ℝ) →
    ∀ q : X×X,g (port (slot (some (.inl w))) q.1+port (slot (some (.inr w))) q.2)=
      pA μ β e (tag w) y q := by
  intro I v hg q
  exact (hg _).trans (pair e v w q)

end
end ColdStartV13.VisitStackAuxiliaryCoefficientKeepCovector
#print axioms ColdStartV13.VisitStackAuxiliaryCoefficientKeepCovector.port_contract
#print axioms ColdStartV13.VisitStackAuxiliaryCoefficientKeepCovector.root
#print axioms ColdStartV13.VisitStackAuxiliaryCoefficientKeepCovector.pair
#print axioms ColdStartV13.VisitStackAuxiliaryCoefficientKeepCovector.pair_relative
