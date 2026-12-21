import ColdStartV13.VisitArrayConditioning
import ColdStartV13.VisitNativeAncestralDensity
import ColdStartV13.VisitNativeTraceReinsertion
import ColdStartV13.VisitPositionFixedStackChart
import ColdStartV13.VisitStackFlatRows
import ColdStartV13.VisitStackPhysicalJetField
import ColdStartV13.VisitStackScalarColumn
import ColdStartV13.VisitStackTapeIso
import Mathlib.Analysis.InnerProductSpace.Adjoint



namespace ColdStartV13.VisitPhysicalDiagonalMark
open Set MeasureTheory ContinuousLinearMap InnerProductSpace WithLp
open scoped RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
noncomputable section
variable {n d : ℕ}

def scaleLinear (r : Fin n→ℝ) : ArraySpace n d→ₗ[ℝ]ArraySpace n d where
  toFun a := WithLp.toLp 2 (fun i=>r i.1*a i)
  map_add' x y := by ext i; change r i.1*(x i+y i)=r i.1*x i+r i.1*y i; ring
  map_smul' c x := by ext i; change r i.1*(c*x i)=c*(r i.1*x i); ring

/-- The literal chronological physical radii multiply both coordinates
in each block and leave the unit spare unchanged when r(last)=1. -/
def scale (r : Fin n→ℝ) (hr : ∀ i,r i≠0) :
    ArraySpace n d≃L[ℝ]ArraySpace n d :=
  ({ scaleLinear r with
      invFun := scaleLinear (fun i=>(r i)⁻¹)
      left_inv := fun a=>by
        ext i
        change (r i.1)⁻¹*(r i.1*a i)=a i
        rw [←mul_assoc,inv_mul_cancel₀ (hr i.1),one_mul]
      right_inv := fun a=>by
        ext i
        change r i.1*((r i.1)⁻¹*a i)=a i
        rw [←mul_assoc,mul_inv_cancel₀ (hr i.1),one_mul] } : ArraySpace n d≃ₗ[ℝ]ArraySpace n d).toContinuousLinearEquiv

@[simp] theorem scale_coord (r : Fin n→ℝ) (hr : ∀ i,r i≠0)
    (a : ArraySpace n d) (i : Fin n×Fin d) :
    scale r hr a i=r i.1*a i := rfl

@[simp] theorem undo_coord (r : Fin n→ℝ) (hr : ∀ i,r i≠0)
    (a : ArraySpace n d) (i : Fin n×Fin d) :
    (scale r hr).symm a i=(r i.1)⁻¹*a i := rfl

theorem undo_adjoint (r : Fin n→ℝ) (hr : ∀ i,r i≠0) :
    (scale (d:=d) r hr).symm.toContinuousLinearMap.adjoint=
      (scale r hr).symm.toContinuousLinearMap := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ContinuousLinearEquiv.coe_coe,undo_coord,RCLike.inner_apply,conj_trivial]
  ring

theorem weighted_lift (r : Fin n→ℝ) (hr : ∀ i,r i≠0) (v : Fin n→ℝ) (z : Space d) :
    scale r hr (lift v z)=lift (fun j=>r j*v j) z := by
  ext i
  rw [scale_coord,lift_apply,lift_apply,mul_assoc]

theorem weighted_read (r : Fin n→ℝ) (hr : ∀ i,r i≠0) (v : Fin n→ℝ) (a : ArraySpace n d) :
    (lift v).adjoint (scale r hr a)=(lift (fun j=>r j*v j)).adjoint a := by
  ext i
  rw [adjoint_apply_coord,adjoint_apply_coord]
  apply Finset.sum_congr rfl
  intro j _
  simp only [scale_coord]; ring


#print axioms undo_adjoint
#print axioms weighted_read
end
end ColdStartV13.VisitPhysicalDiagonalMark


namespace ColdStartV13.VisitNativeChronologicalBridge
open ContinuousLinearMap Set Function
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeTraceReinsertion
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonPhysicalDraws (readBlock readBlock_apply)
open ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackTapeIso
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackArrayRows
open ColdStartV13.VisitStackFlatRows ColdStartV13.VisitStackScalarColumn
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackArrayScale
open scoped ContDiff
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "S" => State d m
local notation "A" n => VisitStackProgramRoutes.Array X n

/-- The true tagged labels, not a cardinality-based arbitrary ordering:
root first, and each appended W/G pair in that order. -/
def label : {n : ℕ}→Slots m n→Idx n→Fin m
  | 0, .root k, _ => k
  | _+1, .next r _ _, .inl i => label r i
  | _+1, .next _ w _, .inr false => w
  | _+1, .next _ _ g, .inr true => g

theorem label_mem {n : ℕ} (r : Slots m n) (i : Idx n) : label r i∈r.rows := by
  induction r with
  | root k => simp [label,Slots.rows]
  | @next n r w g ih =>
    cases i with
    | inl i => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih i))
    | inr b => cases b <;> simp [label,Slots.rows]

theorem rows_label {n : ℕ} (r : Slots m n) (j : Fin m) (hj : j∈r.rows) :
    ∃ i, label r i=j := by
  induction r with
  | root k =>
    have h : j=k := by simpa [Slots.rows] using hj
    exact ⟨(),h.symm⟩
  | @next n r w g ih =>
    rcases List.mem_cons.mp hj with h|h
    · exact ⟨Sum.inr false,h.symm⟩
    rcases List.mem_cons.mp h with h|h
    · exact ⟨Sum.inr true,h.symm⟩
    obtain ⟨i,hi⟩ := ih h
    exact ⟨Sum.inl i,hi⟩

theorem label_injective {n : ℕ} (r : Slots m n) (hr : r.rows.Nodup) :
    Function.Injective (label r) := by
  induction r with
  | root k => intro i j _; cases i; cases j; rfl
  | @next n r w g ih =>
    have hw : w∉g::r.rows := (List.nodup_cons.mp hr).1
    have hg : g∉r.rows := (List.nodup_cons.mp (List.nodup_cons.mp hr).2).1
    have hR : r.rows.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hr).2).2
    have hwr : w∉r.rows := fun h=>hw (List.mem_cons_of_mem _ h)
    have hwg : w≠g := fun h=>hw (List.mem_cons.mpr (Or.inl h))
    intro i j hij
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (ih hR hij)
      | inr j =>
        cases j
        · have hm := label_mem r i
          change label r i=w at hij
          rw [hij] at hm
          exact (hwr hm).elim
        · have hm := label_mem r i
          change label r i=g at hij
          rw [hij] at hm
          exact (hg hm).elim
    | inr i =>
      cases j with
      | inl j =>
        cases i
        · have hm := label_mem r j
          change w=label r j at hij
          rw [←hij] at hm
          exact (hwr hm).elim
        · have hm := label_mem r j
          change g=label r j at hij
          rw [←hij] at hm
          exact (hg hm).elim
      | inr j =>
        cases i <;> cases j
        · rfl
        · exact (hwg hij).elim
        · exact (hwg hij.symm).elim
        · rfl

def relativeRadius : {n : ℕ}→Radii n→Idx n→ℝ
  | 0, .root, _ => 1
  | _+1, .append R _ _, .inl i => relativeRadius R i
  | _+1, .append _ R _, .inr _ => R

theorem relativeRadius_pos {n : ℕ} (R : Radii n) (i : Idx n) : 0<relativeRadius R i := by
  induction R with
  | root => exact zero_lt_one
  | append R r hr ih => cases i with
    | inl i => exact ih i
    | inr i => exact hr

theorem read_forward {n : ℕ} (R : Radii n) (a : A n) (i : Idx n) :
    read i (forward R a)=relativeRadius R i • read i a := by
  induction R with
  | root =>
    change read i a=(1:ℝ) • read i a
    exact (one_smul ℝ _).symm
  | append R r hr ih =>
    cases i with
    | inl i => exact ih a.1 i
    | inr i => cases i <;> rfl

def assignedRadius {n : ℕ} (r : Slots m n) (R : Radii n) (k : Fin m) : ℝ :=
  if h : ∃ i, label r i=k then relativeRadius R (Classical.choose h) else 1

theorem assignedRadius_pos {n : ℕ} (r : Slots m n) (R : Radii n) (k : Fin m) :
    0<assignedRadius r R k := by
  unfold assignedRadius
  split
  · exact relativeRadius_pos R _
  · exact zero_lt_one

theorem assignedRadius_at {n : ℕ} (r : Slots m n) (hr : r.rows.Nodup)
    (R : Radii n) (i : Idx n) : assignedRadius r R (label r i)=relativeRadius R i := by
  unfold assignedRadius
  let h : ∃j,label r j=label r i := ⟨i,rfl⟩
  rw [dite_eq_left h,label_injective r hr (Classical.choose_spec h)]

theorem assignedRadius_off {n : ℕ} (r : Slots m n) (R : Radii n) (k : Fin m) (h : k∉r.rows) :
    assignedRadius r R k=1 := by
  unfold assignedRadius
  apply dite_eq_right
  rintro ⟨i,rfl⟩
  exact h (label_mem r i)

theorem read_pack {n : ℕ} (r : Slots m n) (z : S) (i : Idx n) :
    read i (unpack (r.pack z))=peek (label r i) z := by
  induction r with
  | root k => rfl
  | next r w g ih =>
    cases i with
    | inl i => exact ih i
    | inr i => cases i <;> rfl

theorem packs_position {n : ℕ} (r : Slots m n) (z : S) :
    r.pack z=VisitStackProgramRoutes.pack z.1 (unpack (r.pack z)) := by
  induction r with
  | root k => rfl
  | next r w g ih => exact Prod.ext ih rfl

theorem pack_column {n : ℕ} (r : Slots m n) (b : Fin m→ℝ) (z : X) :
    r.pack (0,lift b z) =
      VisitStackProgramRoutes.pack 0 (colArray (fromRows (fun i=>b (label r i))) z) := by
  have h : unpack (r.pack (0,lift b z))=colArray (fromRows (fun i=>b (label r i))) z := by
    apply rows_ext
    intro i
    rw [read_pack,row_column,read_fromRows]
    apply PiLp.ext
    intro j
    exact lift_apply _ _ _
  exact (packs_position r (0,lift b z)).trans (congrArg (VisitStackProgramRoutes.pack 0) h)

def fillArray {n : ℕ} (r : Slots m n) : (A n)→L[ℝ]ArraySpace m d :=
  (ContinuousLinearMap.snd ℝ X (ArraySpace m d)).comp ((r.fill).comp
    ((packCLM (E:=X) n).comp (ContinuousLinearMap.inr ℝ X (A n))))

theorem fill_capture {n : ℕ} (r : Slots m n) (hr : r.rows.Nodup) (a : A n) (i : Idx n) :
    readBlock (label r i) (fillArray r a)=read i a := by
  have h : r.pack (r.fill (VisitStackProgramRoutes.pack 0 a))=VisitStackProgramRoutes.pack 0 a :=
    DFunLike.congr_fun (pack_fill r hr) _
  have he := read_pack r (r.fill (VisitStackProgramRoutes.pack 0 a)) i
  rw [h,unpack_pack] at he
  change peek (label r i) (r.fill (packCLM n (0,a)))=_
  rw [packCLM_apply]
  exact he.symm

theorem fill_off {n : ℕ} (r : Slots m n) (a : A n) (k : Fin m) (hk : k∉r.rows) :
    readBlock k (fillArray (d:=d) r a)=(0:X) := by
  change peek k (r.fill (packCLM n (0,a)))=0
  exact peek_fill_zero r k hk _

#print axioms label_injective
#print axioms pack_column
#print axioms fill_capture
#print axioms fill_off
#print axioms read_forward
end
end ColdStartV13.VisitNativeChronologicalBridge




namespace ColdStartV13.VisitNativeChronologicalBridge
open Finset MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonPhysicalDraws (readBlock readBlock_apply)
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeTraceReinsertion
open ColdStartV13.VisitTraceExtension
open ColdStartV13.VisitStackTapeIso ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackArrayRows
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackFlatRows ColdStartV13.VisitStackScalarColumn
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackArrayScale ColdStartV13.VisitStackPhysicalJetField
open ColdStartV13.VisitPositionFixedStackChart (input)
open ColdStartV13.VisitGramGeometry ColdStartV13.VisitPhysicalDiagonalMark
noncomputable section
set_option maxHeartbeats 1700000
variable {m n d : ℕ}
local notation "X" => Space d
local notation "S" => State d m
local notation "A" => Array X n
local notation "T" => Tape X n

theorem full_energy (a : ArraySpace m d) :
    ‖a‖^2=∑ k : Fin m, ‖readBlock k a‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  simp only [EuclideanSpace.real_norm_sq_eq,readBlock_apply]

/-- Reinsertion adds only zeros, so the chronological Euclidean
HS test is unchanged, irrespective of unused or spare array count. -/
theorem fill_energy (r : Slots m n) (hr : r.rows.Nodup) (a : A) :
    ‖fillArray r a‖^2=‖flatten (d:=d) a‖^2 := by
  classical
  rw [full_energy,flatten_energy]
  let L := (univ : Finset (Idx n)).image (label r)
  have hL : L ⊆ (univ : Finset (Fin m)) := subset_univ L
  have hOff (k : Fin m) (_hk : k∈(univ : Finset (Fin m))) (h : k∉L) :
      ‖readBlock k (fillArray r a)‖^2=0 := by
    have hn : k∉r.rows := by
      intro hk
      obtain ⟨i,hi⟩ := rows_label r k hk
      exact h (mem_image.mpr ⟨i,mem_univ _,hi⟩)
    rw [fill_off r a k hn]
    simp
  rw [←sum_subset hL hOff]
  unfold L
  rw [sum_image (label_injective r hr).injOn]
  simp only [fill_capture r hr]

theorem scaled_read (r : Fin m→ℝ) (hr : ∀ i,r i≠0) (a : ArraySpace m d) (k : Fin m) :
    readBlock k (scale r hr a)=r k • readBlock k a := by
  apply PiLp.ext
  intro i
  change scale r hr a (k,i)=r k*a (k,i)
  exact scale_coord r hr _ _

/-- The real diagonal L is the original recursive radius map relabeled
by the program's Slots. Nonvisited rows, including the spare, are not
assigned a fictitious radius. -/
theorem scale_filled (r : Slots m n) (hr : r.rows.Nodup) (R : Radii n) (a : A) :
    let s := assignedRadius r R
    let hs := fun k=>(assignedRadius_pos r R k).ne'
    scale s hs (fillArray r a)=fillArray r (forward R a) := by
  intro s hs
  apply PiLp.ext
  rintro ⟨j,k⟩
  change readBlock j (scale s hs (fillArray r a)) k=readBlock j (fillArray r (forward R a)) k
  rw [scaled_read]
  by_cases hj : j∈r.rows
  · obtain ⟨i,rfl⟩ := rows_label r j hj
    rw [fill_capture r hr,fill_capture r hr]
    dsimp only [s]
    rw [assignedRadius_at r hr,read_forward]
  · rw [fill_off r _ j hj,fill_off r _ j hj,smul_zero]

def selectPair (r : Slots m n) : S→L[ℝ]X×A := (splitCLM n).comp r.pack

def selectArray (r : Slots m n) : ArraySpace m d→L[ℝ]A :=
  (ContinuousLinearMap.snd ℝ X A).comp ((selectPair r).comp (ContinuousLinearMap.inr ℝ X (ArraySpace m d)))

theorem select_pair (r : Slots m n) (x : X) (a : ArraySpace m d) :
    selectPair r (x,a)=(x,selectArray r a) := by
  have h₂ (u : X) : (selectPair r (u,a)).2=unpack (r.pack (u,a)) := split_second n _
  have h₁ : (selectPair r (x,a)).1=x := by
    change (splitCLM n (r.pack (x,a))).1=x
    rw [packs_position r (x,a),split_pack]
  refine Prod.ext h₁ ?_
  change (selectPair r (x,a)).2=(selectPair r (0,a)).2
  rw [h₂,h₂]
  apply rows_ext
  intro i
  rw [read_pack,read_pack]
  rfl

theorem select_lift (r : Slots m n) (b : Fin m→ℝ) (z : X) :
    selectArray r (lift b z)=colArray (fromRows (fun i=>b (label r i))) z := by
  change (splitCLM n (r.pack (0,lift b z))).2=_
  rw [pack_column,split_pack]

def fullFor (r : Slots m n) (hr : r.rows.Nodup) (e : X×A≃X×A) : S≃S :=
  VisitNativeTraceReinsertion.chart r hr
    ((tapeIso (E:=X) n).symm.toEquiv.trans (e.trans (tapeIso (E:=X) n).toEquiv))

theorem select_full (r : Slots m n) (hr : r.rows.Nodup) (e : X×A≃X×A) (y : S) :
    selectPair r (fullFor r hr e y)=e (selectPair r y) := by
  have hE := VisitTraceExtension.read_replace r.pack r.fill (pack_fill r hr)
    ((tapeIso (E:=X) n).symm.toEquiv.trans (e.trans (tapeIso (E:=X) n).toEquiv)) y
  have h := congrArg (splitCLM n) hE
  change selectPair r (fullFor r hr e y)=splitCLM n (packCLM n (e (selectPair r y))) at h
  have he : splitCLM n (packCLM n (e (selectPair r y)))=e (selectPair r y) :=
    (tapeIso (E:=X) n).symm_apply_apply _
  exact h.trans he

theorem select_full_inverse (r : Slots m n) (hr : r.rows.Nodup) (e : X×A≃X×A) (y : S) :
    selectPair r ((fullFor r hr e).symm y)=e.symm (selectPair r y) := by
  have h := select_full r hr e ((fullFor r hr e).symm y)
  rw [Equiv.apply_symm_apply] at h
  rw [h,Equiv.symm_apply_apply]

theorem full_array (r : Slots m n) (hr : r.rows.Nodup) (e : X×A≃X×A)
    (hpos : ∀ y,(e y).1=y.1) (x : X) (a : ArraySpace m d) :
    (fullFor r hr e (x,a)).2=a+fillArray r ((e (x,selectArray r a)).2-selectArray r a) := by
  change ((x,a)+r.fill (packCLM n (e (selectPair r (x,a)))-r.pack (x,a))).2=_
  have hR : r.pack (x,a)=packCLM n (selectPair r (x,a)) := by
    change r.pack (x,a)=packCLM n (splitCLM n (r.pack (x,a)))
    rw [←show (tapeIso (E:=X) n) ((tapeIso (E:=X) n).symm (r.pack (x,a)))=
      packCLM n (splitCLM n (r.pack (x,a))) from rfl,ContinuousLinearEquiv.apply_symm_apply]
  rw [hR,←map_sub,select_pair]
  have hΔ : e (x,selectArray r a)-(x,selectArray r a)=
      ((0:X),(e (x,selectArray r a)).2-selectArray r a) := by
    apply Prod.ext
    · change (e (x,selectArray r a)).1-x=0
      rw [hpos,sub_self]
    · rfl
  rw [hΔ]
  rfl

/-- Literal fixed-position array derivative of the original full chart.
This is definally VisitActualAngularMixed.arrayJac when that module
is also imported; the slice below only picks its array output. -/
def dArray (C : S≃S) (y : S) : ArraySpace m d→L[ℝ]ArraySpace m d :=
  (ContinuousLinearMap.snd ℝ X (ArraySpace m d)).comp
    ((fderiv ℝ C y).comp (ContinuousLinearMap.inr ℝ X (ArraySpace m d)))

theorem dArray_slice (C : S≃S) (hC : Differentiable ℝ C) (y : S) :
    dArray C y=fderiv ℝ (fun a=>(C (y.1,a)).2) y.2 := by
  exact (((ContinuousLinearMap.snd ℝ X (ArraySpace m d)).hasFDerivAt.comp y.2
    ((hC y).hasFDerivAt.comp y.2 (hasFDerivAt_prodMk_right _ _))).fderiv).symm

theorem full_array_displacement (r : Slots m n) (hr : r.rows.Nodup) (e : X×A≃X×A)
    (hpos : ∀ y,(e y).1=y.1) (hE : Differentiable ℝ e)
    (hC : Differentiable ℝ (fullFor r hr e)) (x : X) (a : ArraySpace m d) (z : X) (b : Fin m→ℝ) :
    dArray (fullFor r hr e) (x,a) (lift b z)-lift b z =
      fillArray r ((fderiv ℝ (fun t=>(e (x,t)).2) (selectArray r a))
                  (colArray (fromRows (fun i=>b (label r i))) z)-
                     colArray (fromRows (fun i=>b (label r i))) z) := by
  let Q := selectArray (d:=d) r
  let G := fun t : A=>(e (x,t)).2
  let F := fillArray (d:=d) r
  have hG : DifferentiableAt ℝ G (Q a) := by
    unfold G
    exact ((ContinuousLinearMap.snd ℝ X A).hasFDerivAt.comp (Q a)
      ((hE (x,Q a)).hasFDerivAt.comp (Q a) (hasFDerivAt_prodMk_right _ _))).differentiableAt
  have hEq : (fun t=>(fullFor r hr e (x,t)).2) = fun t=>t+F (G (Q t)-Q t) :=
    funext (full_array r hr e hpos x)
  have hD : HasFDerivAt (fun t : ArraySpace m d=>t+F (G (Q t)-Q t))
      (ContinuousLinearMap.id ℝ (ArraySpace m d)+F.comp ((fderiv ℝ G (Q a)).comp Q-Q)) a :=
    (hasFDerivAt_id a).add
      (F.hasFDerivAt.comp a ((hG.hasFDerivAt.comp a Q.hasFDerivAt).sub Q.hasFDerivAt))
  rw [dArray_slice _ hC,hEq]
  change fderiv ℝ (fun t : ArraySpace m d=>t+F (G (Q t)-Q t)) a (lift b z)-lift b z=_
  rw [hD.fderiv]
  simp only [add_apply,ContinuousLinearMap.comp_apply,sub_apply,
    ContinuousLinearMap.id_apply,Q,G,F,select_lift]
  abel

#print axioms fill_energy
#print axioms scale_filled
#print axioms select_full_inverse
#print axioms full_array_displacement
end
end ColdStartV13.VisitNativeChronologicalBridge

namespace ColdStartV13.VisitNativeChronologicalBridge
open Finset MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackArrayRows ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackFlatRows ColdStartV13.VisitStackScalarColumn
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackArrayScale
open ColdStartV13.VisitStackPhysicalJetField ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitPositionFixedStackChart (input)
open ColdStartV13.VisitGramGeometry ColdStartV13.VisitPhysicalDiagonalMark
noncomputable section
set_option maxHeartbeats 1600000
variable {m n d : ℕ}
local notation "X" => Space d
local notation "S" => State d m
local notation "A" => Array X n

theorem full_fixed_observation_test (r : Slots m n) (hr : r.rows.Nodup)
    (P : Program X n) (e : X×A≃X×A)
    (hpos : ∀ y,(e y).1=y.1) (hObs : ∀ y,(e y).2=observedArray P y)
    (hE : Differentiable ℝ e) (hC : Differentiable ℝ (fullFor r hr e))
    (a' : ArraySpace m d) (x z : X) (b : Fin m→ℝ) :
    let C := fullFor r hr e
    let y := C.symm (x,a')
    let v := colArray (fromRows (fun i=>b (label r i))) z
    dArray C y (lift b z)-lift b z =
      fillArray r (liftField P v (x,input e x (selectArray r a'))) := by
  intro C y v
  have hY := select_full_inverse r hr e (x,a')
  change selectPair r y=e.symm (selectPair r (x,a')) at hY
  rw [select_pair,select_pair] at hY
  have hX : y.1=x := by
    have h := hpos (e.symm (x,selectArray r a'))
    rw [e.apply_symm_apply] at h
    exact (congrArg Prod.fst hY).trans h.symm
  have hA := congrArg (fun w : X×A=>w.2) hY
  change selectArray r y.2=input e x (selectArray r a') at hA
  have h := full_array_displacement r hr e hpos hE hC y.1 y.2 z b
  change dArray C y (lift b z)-lift b z =
    fillArray r (fderiv ℝ (fun t=>(e (y.1,t)).2) (selectArray r y.2) v-v) at h
  rw [hX,hA] at h
  have hf : (fun t : A=>(e (x,t)).2)=fun t=>observedArray P (x,t) :=
    funext (fun t=>hObs (x,t))
  rwa [hf] at h

/-- Exact transfer of the same fixed-observation HS price under the
original radius diagonal and Slots. The original chart can have
arbitrarily many unused rows; those contribute zero. -/
theorem scaled_fixed_hs {J : Type*} [Fintype J] (basis : OrthonormalBasis J ℝ X)
    (r : Slots m n) (hr : r.rows.Nodup) (R : Radii n) (W : X→A)
    (x : X) (hW : DifferentiableAt ℝ W x) :
    let s := assignedRadius r R
    let hs := fun k=>(assignedRadius_pos r R k).ne'
    hsSq basis (fderiv ℝ (fun y=>scale s hs (fillArray r (W y))) x) =
      hsSq basis ((flatten (d:=d)).comp ((forward R).comp (fderiv ℝ W x))) := by
  intro s hs
  have hEq : (fun y=>scale s hs (fillArray r (W y))) =
      (fun y=>fillArray r (forward R (W y))) :=
    funext (fun y=>scale_filled r hr R (W y))
  have h : fderiv ℝ (fun y=>fillArray r (forward R (W y))) x=
      (fillArray r).comp ((forward R).comp (fderiv ℝ W x)) :=
    ((fillArray (d:=d) r).hasFDerivAt.comp x
      ((forward R).hasFDerivAt.comp x hW.hasFDerivAt)).fderiv
  rw [hEq,h]
  unfold hsSq
  apply sum_congr rfl
  intro j _
  simp only [ContinuousLinearMap.comp_apply,fill_energy r hr]

theorem full_native_stack_prices {J : Type*} [Fintype J] (basis : OrthonormalBasis J ℝ X)
    (r : Slots m n) (hr : r.rows.Nodup) (R : Radii n)
    (P : Program X n) (e : X×A≃X×A)
    (hpos : ∀ y,(e y).1=y.1) (hObs : ∀ y,(e y).2=observedArray P y)
    (hE : Differentiable ℝ e) (hI : Differentiable ℝ e.symm)
    (hC : Differentiable ℝ (fullFor r hr e)) (hP : smooth 2 P)
    (a' : ArraySpace m d) (x z : X) (b : Fin m→ℝ) :
    let C := fullFor r hr e
    let s := assignedRadius r R
    let hs := fun k=>(assignedRadius_pos r R k).ne'
    let v := colArray (fromRows (fun i=>b (label r i))) z
    let W₀ := fun y=>liftField P v (y,input e y (selectArray r a'))
    let W₁ := fun y=>dArray C (C.symm (y,a')) (lift b z)-lift b z
    (‖W₁ x‖^2=‖flatten (d:=d) (W₀ x)‖^2) ∧
    hsSq basis (fderiv ℝ (fun y=>scale s hs (W₁ y)) x) =
      hsSq basis ((flatten (d:=d)).comp ((forward R).comp (fderiv ℝ W₀ x))) := by
  intro C s hs v W₀ W₁
  have hEq : W₁=(fun y=>fillArray r (W₀ y)) :=
    funext (fun y=>full_fixed_observation_test r hr P e hpos hObs hE hC a' y z b)
  have hi : DifferentiableAt ℝ (fun y=>input e y (selectArray r a')) x := by
    unfold input
    exact ((hasFDerivAt_snd (p:=e.symm (x,selectArray r a'))).comp x
      ((hI (x,selectArray r a')).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_left x (selectArray r a')))).differentiableAt
  have hW₀ : DifferentiableAt ℝ W₀ x := by
    change DifferentiableAt ℝ (liftField P v ∘ (fun y : X=>(y,input e y (selectArray r a')))) x
    exact ((liftField_reg P hP v).differentiable one_ne_zero
      (x,input e x (selectArray r a'))).comp x (differentiableAt_id.prodMk hi)
  rw [hEq]
  exact ⟨fill_energy r hr (W₀ x),scaled_fixed_hs basis r hr R W₀ x hW₀⟩

#print axioms full_fixed_observation_test
#print axioms full_native_stack_prices
end
end ColdStartV13.VisitNativeChronologicalBridge

