import ColdStartV13.VisitGaussianV0704NativeIndexedStamps
import ColdStartV13.VisitGaussianV0704NativeOutputOrdinal
import ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS
import ColdStartV13.VisitGaussianV0704Step54ForestCertificate
import ColdStartV13.VisitGaussianV0704Step21OriginalAncestry

open private ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.entry
  from ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS
namespace ColdStartV13.VisitGaussianV0704Step55FixedCreatorParent
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitStorageBridge
open ColdStartV13.VisitGaussianNativeCreatorStamp (Birth)
open ColdStartV13.VisitGaussianCreatorBlockScale ColdStartV13.VisitGaussianCreatorCausalRank
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse
open ColdStartV13.VisitGaussianV0704Step17FixedTrace ColdStartV13.VisitGaussianV0704Step20WeightedIndex
open ColdStartV13.VisitGaussianV0704Step21OriginalAncestry ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS
open ColdStartV13.VisitGaussianV0704Step51StableStamps ColdStartV13.VisitGaussianV0704Step54ForestCertificate
open ColdStartV13.VisitScales ColdStartV13.VisitErrorWeights ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitArrayConditioning WithLp
open scoped NNReal
noncomputable section
variable {d : ℕ}
local notation "E" => Space d

/-- A *deterministic* coordinate witness at the fixed inputs, using
the zero vector in the original realization space. Creator keys
are proven independent of which realization is inspected, so this
does not place a restriction on the actual comparison noise. -/
def anchor (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) (j : I C B) : Entry C :=
  ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.entry C B g X P t g₁ g₂ j (fun _=>0)

theorem key_actual (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B) (g : Vec d→Vec d)
    {a : ℝ≥0} (hg : LipschitzWith a (fun y : E=>(toLp 2 (g (ofLp y)) : E)))
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) (j : I C B) (w : Realization d) :
    Key (ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.entry C B g X P t g₁ g₂ j w).2.2 =
      Key (anchor C B g X P t g₁ g₂ j).2.2 := by
  obtain ⟨k,b,V,_,stable,_,hV⟩:=
    VisitGaussianV0704NativeIndexedStamps.actual C B bank g hg X P t g₁ g₂ j
  have e (w : Realization d) :
      ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.entry C B g X P t g₁ g₂ j w=⟨k,b,V.run w⟩ := hV w
  unfold anchor
  rw [e w,e (fun _=>0)]
  exact stable _ _

/-- Resolve the true original creator at a fixed index. Its remaining
visit rank is larger, while its all-output terminal weight is smaller.
Both refer to the literal path, not to equality of fitted states. -/
theorem resolve (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) (j : I C B) {birth : Birth C.p}
    (h : (anchor C B g X P t g₁ g₂ j).2.2.stamp.current=some birth) :
    ∃ m : I C B,
      (label ((nominal C B).get m)).path=birth.address ∧
      τ ((nominal C B).get m).2.2.exec.row=birth.scale ∧
      rank j<rank m ∧
      weight ((nominal C B).get m)≤weight ((nominal C B).get j) := by
  let w₀ : Realization d := fun _=>0
  let n := CNoise C P t g₁ g₂ w₀
  let z := CRoot C P t g₁ g₂ w₀
  let v := entryAt C B g n X z j
  have hv : v∈forest C B g n X z := List.get_mem _ _
  have hb : v.2.2.stamp.current=some birth := h
  obtain ⟨u,hu,ha,hs⟩:=parent_present C B g n X z v hv hb
  obtain ⟨m,hm⟩:=VisitGaussianV0704Step38FixedChildIndex.index_of_mem C B g n X z hu
  have hUV : layout u.2.2.exec=layout u.2.2.cmp.cfg := u.2.2.hLayout
  have hVV : layout v.2.2.exec=layout v.2.2.stamp.cfg := by rw [v.2.2.hStamp,v.2.2.hLayout]
  have hPath : (label u).path=birth.address := (congrArg Layout.path hUV).trans ha
  have huPath : u.2.2.exec.path=birth.address := hPath
  have hvPath : v.2.2.exec.path=v.2.2.stamp.cfg.path := congrArg Layout.path hVV
  have hvRadius : v.2.2.exec.row.radius=v.2.2.stamp.cfg.row.radius :=
    congrArg (Label.r ∘ Layout.row) hVV
  have hvSpeed : v.2.2.exec.row.speed=v.2.2.stamp.cfg.row.speed :=
    congrArg (Label.δ ∘ Layout.row) hVV
  have hScale : τ u.2.2.exec.row=birth.scale := by
    have hr : u.2.2.exec.row.radius=u.2.2.cmp.cfg.row.radius := congrArg (Label.r ∘ Layout.row) hUV
    have hδ : u.2.2.exec.row.speed=u.2.2.cmp.cfg.row.speed := congrArg (Label.δ ∘ Layout.row) hUV
    unfold τ
    rw [hr,hδ]
    exact hs
  have huLabel : label u=label ((nominal C B).get m) := hm ▸ at_label C B g n X z m
  have hCert := actual C B g n X z v hv
  have hSuffix : StrictSuffix birth.address v.2.2.stamp.cfg.path := hCert.causal.1 birth hb
  have hLen : u.2.2.exec.path.length<v.2.2.exec.path.length := by
    rw [huPath,hvPath]
    exact hSuffix.2
  have hP := rank_path u
  have hV := rank_path v
  have hUm := rank_actual C B g n X z m
  rw [hm] at hUm
  have hVm := rank_actual C B g n X z j
  change v.1=rank j at hVm
  have hk : rank j<rank m := by
    change u.1+u.2.2.exec.path.length=C.k/2 at hP
    change v.1+v.2.2.exec.path.length=C.k/2 at hV
    omega
  have hA : 90≤C.A:=by have := C.hA;omega
  let P₀:=ColdStartV13.VisitCoefficients.fixed_parameters hA C.k16 (rfl : C.k=2^C.s) C.cut
  obtain ⟨hq,hq'⟩:=P₀.q_range
  have hBounds := (u.2.2.hExec.1.ready P₀ (by omega)).current.shape.bounds hq hq'
  have hPos : 0<birth.scale := by
    rw [←hScale,τ]
    exact mul_pos hBounds.1 (by linarith [hBounds.2.2.1])
  have hCap : birth.scale≤cap C.q := by rw [←hScale,τ];exact hBounds.2.2.2.1
  have hvl : v.2.2.stamp.cfg.path.length≤C.k/2 := by
    rw [←hvPath]
    change v.1+v.2.2.exec.path.length=C.k/2 at hV
    omega
  have hW:=VisitGaussianV0704Step15OwnCreatorScale.original_parent_weight
    hq hq' hCert.own hCert.causal hb (C.k/2) hvl hPos hCap
  have pRank : C.k/2-birth.address.length=u.1 := by
    rw [←huPath]
    change u.1+u.2.2.exec.path.length=C.k/2 at hP
    omega
  have vRank : C.k/2-v.2.2.stamp.cfg.path.length=v.1 := by
    rw [←hvPath]
    change v.1+v.2.2.exec.path.length=C.k/2 at hV
    omega
  have vScale : τ v.2.2.stamp.cfg.row=τ v.2.2.exec.row := by
    unfold τ
    rw [←hvRadius,←hvSpeed]
  rw [pRank,vRank,←hScale,vScale] at hW
  have hwm : weight u=weight ((nominal C B).get m) := hm ▸ weight_fixed C B g n X z m
  have hwj : weight v=weight ((nominal C B).get j) := weight_fixed C B g n X z j
  refine ⟨m,(congrArg Layout.path huLabel).symm.trans hPath,?_,hk,?_⟩
  · have hr : u.2.2.exec.row.radius=((nominal C B).get m).2.2.exec.row.radius :=
      congrArg (Label.r ∘ Layout.row) huLabel
    have hd : u.2.2.exec.row.speed=((nominal C B).get m).2.2.exec.row.speed :=
      congrArg (Label.δ ∘ Layout.row) huLabel
    unfold τ at hScale ⊢
    rw [←hr,←hd]
    exact hScale
  · change weight u≤weight v at hW
    rwa [hwm,hwj] at hW
end
end ColdStartV13.VisitGaussianV0704Step55FixedCreatorParent
#print axioms ColdStartV13.VisitGaussianV0704Step55FixedCreatorParent.key_actual
#print axioms ColdStartV13.VisitGaussianV0704Step55FixedCreatorParent.resolve
