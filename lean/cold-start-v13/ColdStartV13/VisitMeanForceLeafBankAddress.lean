import ColdStartV13.ClockScheduledPathWords

/-! Exact cover of a physical leaf by the table-price catalogue.
A deepest leaf is the single marked output of its immediate parent,
not an invented deeper discrete prefix. -/
namespace ColdStartV13.VisitMeanForceLeafBankAddress
open Set
open ColdStartV13.Quadrature ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.QuadratureError (node_mem_unitInterval)
open ColdStartV13.ComparisonTableTree ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledPathWords ColdStartV13.ClockScheduledPathRenderer
noncomputable section
variable {p H:ℕ}
variable {E Y:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [CompleteSpace E] in
theorem exact_word (q L:ℝ) (i:Root p) (l:List (Clock p)) (hl:l.length≤H-1):
    ∃ u:Root p→Prefix p H→Icc (0:ℝ) 1, ∃ j:Discrete p H,
      ∀t:ℝ, row (E:=E) (Y:=Y) q L t (fun i a=>(u i a:ℝ)) (some j)=prefixWord q i.val l:=by
  cases l with
  | nil => exact ⟨fun _ _=>⟨0,⟨le_rfl,zero_le_one⟩⟩,some (i,none),fun _=>rfl⟩
  | cons j l =>
    let n:Fin (H-1):=⟨l.length,by simpa only [List.length_cons,Nat.succ_le_iff] using hl⟩
    let a:Prefix p H:=⟨n,l.get⟩
    let u:Root p→Prefix p H→Icc (0:ℝ) 1:=
      fun _ _=>⟨node ((2^p)^2) j,node_mem_unitInterval ((2^p)^2) j⟩
    have hList:List.ofFn a.2=l:=List.ofFn_get _
    refine ⟨u,some (i,some (a,some none)),fun t=>?_⟩
    simp only [row,u,hList,prefixWord]

/-- The chosen address gives both the physical leaf center and its
actual remaining Gaussian scale on the original renderer. -/
theorem actual (q L:ℝ) (F:Frame p q L E) (R:Reads p Y E) (hp:1≤p)
    (i:Root p) (l:List (Clock p)) (hl:l.length≤H-1):
    ∃ u:Root p→Prefix p H→Icc (0:ℝ) 1, ∃ j:Discrete p H,
      ∀t:ℝ, let w:=row q L t (fun i a=>(u i a:ℝ)) (some j)
      (∀xy:E×Y,read F R w xy=(inputs F R i.val l xy).1) ∧
      rem w=(radius q i.val l)^2:=by
  obtain ⟨u,j,hj⟩:=exact_word (E:=E) (Y:=Y) q L i l hl
  refine ⟨u,j,fun t=>?_⟩
  dsimp only
  rw [hj t]
  exact ⟨prefix_read F R hp i.val l,prefix_rem F.q_ceil i.val l⟩

end
end ColdStartV13.VisitMeanForceLeafBankAddress
#print axioms ColdStartV13.VisitMeanForceLeafBankAddress.actual
