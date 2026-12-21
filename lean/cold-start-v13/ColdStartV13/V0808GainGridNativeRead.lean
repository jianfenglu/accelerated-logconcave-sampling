import ColdStartV13.VisitStackAuxiliaryCoefficientKeepCenter
import ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress
import ColdStartV13.VisitCoefficientFreshRefresh

/-! Original physical grid raw triple and rank-one score restriction.
This layer uses the sealed KeepCenter/NodeAddress declarations directly
and does not import perturbative score regularity or fresh-row error. -/
namespace ColdStartV13.V0808GainGridNativeRead
open MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.VisitCoefficientEarlierCenters (noise)
open ColdStartV13.VisitCoefficientPhysicalPath (active)
open ColdStartV13.VisitCoefficientRetainedRows (nodeSlot)
open ColdStartV13.VisitCoefficientFreshPhysicalCenter (center)
open ColdStartV13.VisitCoefficientFreshRefresh (port port_adj)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch wide_ports)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select tag select_actualW select_actualG)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitTerminalFullArrayPack (pack)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitFiniteRayEnvelope (centerRay)
open ColdStartV13.VisitLocalActualRayEnvelope (rayPath actualW actualG)
open ColdStartV13.VisitSubarrayCoordinates (keep)
open scoped RealInnerProductSpace
noncomputable section
variable {d h n m : ℕ}
local notation "X" => Space d
local notation "B" => X×X

def compactPair {p : ℕ} (w : N p h) : B→L[ℝ]ArraySpace (M p h) d :=
  (port (slot (some (.inl w)))).comp (ContinuousLinearMap.fst ℝ X X)+
  (port (slot (some (.inr w)))).comp (ContinuousLinearMap.snd ℝ X X)

def widePair (C : Data d) (H : C.H=h+1) (w : N C.p h) :
    B→L[ℝ]ArraySpace (Total C.p C.H+1) d :=
  let j := nodeSlot C (root C w) (branch C H w)
  (port (noise j).castSucc).comp (ContinuousLinearMap.fst ℝ X X)+
  (port (active j).castSucc).comp (ContinuousLinearMap.snd ℝ X X)

private theorem cast_lift (E : n=m) (e : Fin n→ℝ) (v : X) :
    (E ▸ lift (d:=d) e v : ArraySpace m d)=lift (E ▸ e : Fin m→ℝ) v := by
  subst m
  rfl

private theorem port_contract (i : Fin n ↪ Fin m) (e : Fin m→ℝ) (v w : X) (j : Fin n) :
    ⟪lift (e ∘ i) v,port j w⟫_ℝ=⟪lift e v,port (i j) w⟫_ℝ := by
  rw [←(port (d:=d) j).adjoint_inner_left,←(port (d:=d) (i j)).adjoint_inner_left,port_adj,port_adj]
  have hRead : readBlock j (lift (e ∘ i) v)=readBlock (i j) (lift e v) := by
    apply PiLp.ext
    intro k
    rfl
  exact congrArg (fun a : X=>⟪a,w⟫_ℝ) hRead

/-- The rank-one raw source test restricts exactly to the old wide W/G
ports. The direction v is arbitrary, so no assumptions about fresh vs
charged weight, momentum phase, or likelihood choice enter here. -/
theorem covector (C : Data d) (H : C.H=h+1) (w : N C.p h)
    (e : Fin (Total C.p C.H+1)→ℝ) (v : X)
    (K : ArraySpace (M C.p h) d→L[ℝ]ℝ) :
    let hA : Total C.p C.H+1=Total C.p (h+1)+1 := congrArg (fun j=>Total C.p j+1) H
    let e' : Fin (Total C.p (h+1)+1)→ℝ := hA ▸ e
    let I := select (p:=C.p) (h:=h)
    (∀ s,K s=inner ℝ (lift (e' ∘ I) v) s) →
    K.comp (compactPair w)=(innerSL ℝ (lift e v)).comp (widePair C H w) := by
  intro hA e' I hK
  apply ContinuousLinearMap.ext
  intro q
  let j := nodeSlot C (root C w) (branch C H w)
  have hP := wide_ports C H w (lift (d:=d) e v)
  change (readBlock (noise j).castSucc (lift e v),readBlock (active j).castSucc (lift e v))=
    (readBlock (noise (VisitStackAuxiliaryCoefficientCenter.port w)).castSucc (hA ▸ lift e v),
      readBlock (active (VisitStackAuxiliaryCoefficientCenter.port w)).castSucc (hA ▸ lift e v)) at hP
  rw [cast_lift hA e v] at hP
  have htag : VisitStackAuxiliaryCoefficientCenter.port w=tag w := rfl
  rw [htag] at hP
  change K (port (slot (some (.inl w))) q.1+port (slot (some (.inr w))) q.2)=
    inner ℝ (lift e v) (port (noise j).castSucc q.1+port (active j).castSucc q.2)
  rw [hK,inner_add_right,port_contract I e' v q.1,port_contract I e' v q.2,
    show I (slot (some (.inl w)))=(noise (tag w)).castSucc from select_actualW w,
    show I (slot (some (.inr w)))=(active (tag w)).castSucc from select_actualG w,
    inner_add_right]
  simp only [←ContinuousLinearMap.adjoint_inner_left,port_adj]
  exact congrArg (fun a : B => ⟪a.1,q.1⟫_ℝ+⟪a.2,q.2⟫_ℝ) hP.symm

/-- Exactly the raw chronological triple later read by Marked.append,
with the ancestor centre and W/G addressed on the same native chart. -/
theorem triple (C : Data d) (H : C.H=h+1) (w : N C.p h) (g₀ h₀ : ℝ) (x : X)
    (y : ArraySpace (Total C.p C.H+1) d) :
    let hA : Total C.p C.H+1=Total C.p (h+1)+1 := congrArg (fun j=>Total C.p j+1) H
    let y' : ArraySpace (Total C.p (h+1)+1) d := hA ▸ y
    let I := select (p:=C.p) (h:=h)
    let t := draw g₀ h₀ (pack C.p h d (x,keep I y'))
    let i := root C w
    let a := branch C H w
    let l := List.ofFn a.2
    let j := nodeSlot C i a
    (centerRay C.frame g₀ h₀ w.val t,actualW w.val t,actualG g₀ h₀ w.val t)=
      (center C.frame x i.val l y,readBlock (noise j).castSucc y,readBlock (active j).castSucc y) := by
  intro hA y' I t i a l j
  have ht₀ := VisitStackAuxiliaryCoefficientKeepCenter.actual C.frame g₀ h₀ x y' w
  have hW := wide_ports C H w y
  have hL : l=rayPath w.val := rfl
  have hI : i.val=w.val.2.1 := rfl
  have hCenter :
      center C.frame x w.val.2.1 (rayPath w.val) y'=
        center C.frame x i.val l y := by
    rw [hL,hI]
    have gen (H₀ : ℕ) (e₀ : H₀=h+1) (v : ArraySpace (Total C.p H₀+1) d) :
        center C.frame x w.val.2.1 (rayPath w.val)
          ((congrArg (fun j=>Total C.p j+1) e₀) ▸ v : ArraySpace (Total C.p (h+1)+1) d)=
        center C.frame x w.val.2.1 (rayPath w.val) v := by
      subst H₀
      rfl
    exact gen C.H H y
  exact ht₀.trans (Prod.ext hCenter hW.symm)

end
end ColdStartV13.V0808GainGridNativeRead
