import ColdStartV13.VisitStackAuxiliaryCoefficientKeepCovector
import ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress

namespace ColdStartV13.VisitStackAuxiliaryCoefficientWideCovector
open MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitCoefficientReadJets (z normalizedRead)
open ColdStartV13.VisitCoefficientFreshRefresh (port_adj)
open ColdStartV13.VisitCoefficientEarlierCenters (noise)
open ColdStartV13.VisitCoefficientPhysicalPath (active)
open ColdStartV13.VisitCoefficientRetainedRows (nodeSlot)
open ColdStartV13.VisitStackAuxiliaryNonzeroAdjoint (pA putPair)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch wide_ports)
open ColdStartV13.VisitStackAuxiliaryCoefficientKeepCovector (port_contract)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select tag select_actualW select_actualG)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open scoped RealInnerProductSpace
noncomputable section
variable {d n m h : ℕ}
local notation "X" => Space d

theorem lift_cast (e : n=m) (a : Fin n→ℝ) (q : X) :
    (e ▸ lift (d:=d) a q : ArraySpace m d)=lift (e ▸ a : Fin m→ℝ) q := by
  subst m
  rfl

theorem read_cast (e : n=m) (a : Fin n→ℝ) (u : ArraySpace n d) (β : ℝ) :
    normalizedRead β (e ▸ a : Fin m→ℝ) (e ▸ u : ArraySpace m d)=normalizedRead β a u := by
  subst m
  rfl

/-- The native compact relative raw derivative on any true pair port
is the exact same nonzero coefficient p_A at the original scheduled
node. The width equality only transports the physical array indices. -/
theorem actual (C : Data d) (H : C.H=h+1) (w : N C.p h)
    (μ : Measure X) (β : ℝ) (e : Fin (Total C.p C.H+1)→ℝ)
    (y : ArraySpace (Total C.p C.H+1) d)
    (K : ArraySpace (M C.p h) d→L[ℝ]ℝ) :
    let hA : Total C.p C.H+1=Total C.p (h+1)+1 := congrArg (fun j=>Total C.p j+1) H
    let y' : ArraySpace (Total C.p (h+1)+1) d := hA ▸ y
    let e' : Fin (Total C.p (h+1)+1)→ℝ := hA ▸ e
    let I := select (p:=C.p) (h:=h)
    let j := nodeSlot C (root C w) (branch C H w)
    (∀s,K s=inner ℝ (lift (e' ∘ I) (z μ β (normalizedRead β e' y'))) s) →
    ∀q : X×X,K (VisitCoefficientFreshRefresh.port (slot (some (.inl w))) q.1+
      VisitCoefficientFreshRefresh.port (slot (some (.inr w))) q.2)=pA μ β e j y q := by
  intro hA y' e' I j hK q
  let v := z μ β (normalizedRead β e y)
  have hV : z μ β (normalizedRead β e' y')=v := congrArg (z μ β) (read_cast hA e y β)
  have hP := wide_ports C H w (lift (d:=d) e v)
  change (readBlock (noise j).castSucc (lift e v),readBlock (active j).castSucc (lift e v))=
    (readBlock (noise (VisitStackAuxiliaryCoefficientCenter.port w)).castSucc (hA ▸ lift e v),
     readBlock (active (VisitStackAuxiliaryCoefficientCenter.port w)).castSucc (hA ▸ lift e v)) at hP
  rw [lift_cast hA e v] at hP
  have htag : VisitStackAuxiliaryCoefficientCenter.port w=tag w := rfl
  rw [htag] at hP
  rw [hK,hV,inner_add_right,port_contract I e' v q.1,port_contract I e' v q.2]
  change inner ℝ (lift e' v) (VisitCoefficientFreshRefresh.port (I (slot (some (.inl w)))) q.1)+
    inner ℝ (lift e' v) (VisitCoefficientFreshRefresh.port (I (slot (some (.inr w)))) q.2)=_
  rw [show I (slot (some (.inl w)))=(noise (tag w)).castSucc from select_actualW w,
    show I (slot (some (.inr w)))=(active (tag w)).castSucc from select_actualG w]
  change _=inner ℝ (lift e v) (VisitCoefficientFreshRefresh.port (noise j).castSucc q.1+
    VisitCoefficientFreshRefresh.port (active j).castSucc q.2)
  rw [inner_add_right]
  simp only [←ContinuousLinearMap.adjoint_inner_left,port_adj]
  have hW : readBlock (noise j).castSucc (lift e v)=
      readBlock (noise (tag w)).castSucc (lift e' v) := congrArg Prod.fst hP
  have hG : readBlock (active j).castSucc (lift e v)=
      readBlock (active (tag w)).castSucc (lift e' v) := congrArg Prod.snd hP
  rw [hW,hG]

end
end ColdStartV13.VisitStackAuxiliaryCoefficientWideCovector
#print axioms ColdStartV13.VisitStackAuxiliaryCoefficientWideCovector.actual
