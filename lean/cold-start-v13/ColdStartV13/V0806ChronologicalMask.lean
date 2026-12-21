import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitStackWholeTreeRestriction
import ColdStartV13.VisitNativeTraceReinsertion
import ColdStartV13.V0806TraceSupport

namespace ColdStartV13.V0806ChronologicalMask
open Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitFiniteRayEnvelope
open ColdStartV13.VisitLocalReadoutGrowth ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitAncestralStack ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitTerminalAllNodeTape (B N gather source)
open ColdStartV13.VisitStackAuxiliaryFullChronology (fullSlots rows_nodup atNode)
open ColdStartV13.VisitStackAuxiliaryFullLabels (slot M Ix)
open ColdStartV13.VisitNativeTraceRead (peek Slots pack_fill)
open ColdStartV13.VisitTerminalFullArrayPack (pack native)
open ColdStartV13.VisitTerminalRealizeInput (draw realized)
open ColdStartV13.VisitStackWholeTreeNativeRestriction (pack_draw pack_gather)
open ColdStartV13.VisitNativeTraceReinsertion (chart)
open ColdStartV13.VisitTraceExtension (read_replace)
open scoped BigOperators
noncomputable section
variable {p h d : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "Input₀" => Input p (h+1) d
local notation "S" => State d (M p h)
local notation "F₀" => Frame p q L X

def Spec (F : F₀) (hp : 1≤p) (i : Clock p) (hi : i∈rootIndices p)
    (l : List (Clock p)) (hl : l.length≤h) (f : ℝ→ℝ→Input₀→Tape X l.length)
    (mask : N p h→Option UBox) : Prop :=
  (∀w v,mask w=some v→slot (some (.inl w))∈(fullSlots i hi l hl).rows ∧
                        slot (some (.inr w))∈(fullSlots i hi l hl).rows) ∧
  ∀g₁ g₂ (z : Input₀) (b : B p h d), b.1=obsTrace F hp g₁ g₂ i z [] (by simp) →
    (∀w v,mask w=some v→b.2 w=actualLocalReadout F g₁ g₂ w.val v z) →
    gather i hi l hl b=f g₁ g₂ z

theorem append {F : F₀} {hp : 1≤p} {i : Clock p} {hi : i∈rootIndices p}
    (j : Clock p) (l : List (Clock p)) (hl : l.length+1≤h)
    {f : ℝ→ℝ→Input₀→Tape X l.length} {mask : N p h→Option UBox}
    (hm : Spec F hp i hi l (Nat.le_of_succ_le hl) f mask) (u : UBox) :
    let w := atNode i hi l (by omega)
    Spec F hp i hi (j::l) hl (fun a b z=>(f a b z,actualLocalReadout F a b w.val u z))
      (Function.update mask w (some u)) := by
  classical
  intro w
  let r := fullSlots i hi l (Nat.le_of_succ_le hl)
  let W := slot (some (.inl w))
  let G := slot (some (.inr w))
  have hN : (W::G::r.rows).Nodup := rows_nodup i hi (j::l) hl
  have hfresh : W∉r.rows := fun h=>(List.nodup_cons.mp hN).1 (List.mem_cons_of_mem _ h)
  constructor
  · intro y v hy
    change slot (some (.inl y))∈W::G::r.rows ∧ slot (some (.inr y))∈W::G::r.rows
    by_cases e : y=w
    · subst y
      exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self⟩
    · obtain ⟨hW,hG⟩ := hm.1 y v ((Function.update_of_ne e _ _).symm.trans hy)
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hW),List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hG)⟩
  · intro a b z y hroot hrows
    have hOld (v : N p h) (t : UBox) (hv : mask v=some t) :
        y.2 v=actualLocalReadout F a b v.val t z := by
      have e : v≠w := by intro e; subst v; exact hfresh (hm.1 w t hv).1
      exact hrows v t ((Function.update_of_ne e _ _).trans hv)
    exact Prod.ext (hm.2 a b z y hroot hOld) (hrows w u (Function.update_self ..))

theorem prefix_mask (F : F₀) (hp : 1≤p) (i : Clock p) (hi : i∈rootIndices p)
    (l : List (Clock p)) (hl : l.length≤h) :
    ∃mask,Spec F hp i hi l hl (fun a b z=>obsTrace F hp a b i z l hl) mask := by
  induction l with
  | nil =>
    refine ⟨fun _=>none,?_⟩
    constructor
    · intro _ _ hbad; cases hbad
    · intro a b z y hroot _
      exact hroot
  | cons j l ih =>
    obtain ⟨mask,hM⟩ := ih (Nat.le_of_succ_le hl)
    exact ⟨_,append j l hl hM (boxNode (outIndex j))⟩

theorem root_mem (i : Clock p) (hi : i∈rootIndices p) (l : List (Clock p)) (hl : l.length≤h) :
    slot none∈(fullSlots i hi l hl).rows := by
  induction l with
  | nil => exact List.mem_singleton_self _
  | cons j l ih =>
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih (Nat.le_of_succ_le hl)))

set_option maxHeartbeats 700000 in
/-- Equality of the actual chronological fitted chart with an entire
masked-tree chart, including the untouched coordinates not represented
by any tree label. This upgrades native masked higher-derivative prices
to the already chosen chronological chart, rather than merely selecting
another chart with the desired prices. -/
theorem identify (F : F₀) (hp : 1≤p) (i : Clock p) (hi : i∈rootIndices p)
    (l : List (Clock p)) (hl : l.length≤h) (f : ℝ→ℝ→Input₀→Tape X l.length)
    (mask : N p h→Option UBox) (hm : Spec F hp i hi l hl f mask)
    (e : Tape X l.length≃Tape X l.length)
    (he : ∀a b (z : Input₀),e (rawTrace a b i z l)=f a b z)
    (E : B p h d≃B p h d)
    (hE : ∀ a b (z : Input₀),
      let v := E (source a b z)
      v.1=obsTrace F hp a b i z [] (by simp) ∧
      ∀w,v.2 w=match mask w with
        | none=>(source a b z).2 w
        | some u=>actualLocalReadout F a b w.val u z) :
    chart (fullSlots i hi l hl) (rows_nodup i hi l hl) e=native E := by
  classical
  let r := fullSlots i hi l hl
  let hr := rows_nodup i hi l hl
  apply Equiv.ext
  intro y
  let z := draw 0 0 (pack p h d y)
  let v := E (pack p h d y)
  have hz : source 0 0 z=pack p h d y := realized 0 0 _
  have hfit := hE 0 0 z
  dsimp only at hfit
  rw [hz] at hfit
  have hR : pack p h d (native E y)=v :=
    read_replace _ _ (VisitTerminalFullArrayPack.right_inv p h d) E y
  apply V0806TraceSupport.ext r
  · have h₀ : r.pack (chart r hr e y)=e (r.pack y) := read_replace _ _ (pack_fill r hr) e y
    rw [h₀,pack_draw i hi l hl 0 0 y,he,pack_gather i hi l hl (native E y),hR]
    apply Eq.symm
    exact hm.2 0 0 z v hfit.1 (fun w u hw=>by simpa only [hw] using hfit.2 w)
  · intro k hOff
    have hL : peek k (chart r hr e y)=peek k y :=
      (VisitNativeTraceReinsertion.chart_off r hr e k hOff y).1
    apply hL.trans
    by_cases hj : ∃j : Ix p h,slot j=k
    · obtain ⟨j,rfl⟩ := hj
      cases j with
      | none => exact False.elim (hOff (root_mem i hi l hl))
      | some j =>
        cases j with
        | inl w =>
          cases hx : mask w with
          | none =>
            have hw := hfit.2 w
            rw [hx] at hw
            exact (congrArg Prod.fst hw).symm.trans
              (congrArg (fun y : B p h d=>(y.2 w).1) hR).symm
          | some u => exact False.elim (hOff (hm.1 w u hx).1)
        | inr w =>
          cases hx : mask w with
          | none =>
            have hw := hfit.2 w
            rw [hx] at hw
            exact (congrArg Prod.snd hw).symm.trans
              (congrArg (fun y : B p h d=>(y.2 w).2) hR).symm
          | some u => exact False.elim (hOff (hm.1 w u hx).2)
    · change peek k y=peek k (y+VisitTerminalFullArrayPack.fill p h d (E (pack p h d y)-pack p h d y))
      rw [map_add,VisitTerminalFullArrayPack.outside k (fun j he=>hj ⟨j,he⟩),add_zero]

#print axioms identify
#print axioms prefix_mask
end
end ColdStartV13.V0806ChronologicalMask

#assert_standard_axioms ColdStartV13.V0806ChronologicalMask.identify
#assert_standard_axioms ColdStartV13.V0806ChronologicalMask.prefix_mask
