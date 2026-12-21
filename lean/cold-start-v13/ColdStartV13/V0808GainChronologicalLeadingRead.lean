import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalSideFrames
import ColdStartV13.V0808GainLiteralEnteringBook
import ColdStartV13.V0808GainLiteralRootBook
import ColdStartV13.VisitCoefficientRetainedRows
import ColdStartV13.V0808GainLiteralLocalBookAddress
import ColdStartV13.V0808UniformGainColumn

/-! The exact leading multiplier in the chronological gain derivative.
The original padded prefix has no physical G coefficients and the
length/uniform tangent has no physical W coefficients. Only the root
and the last original auxiliary G can therefore contribute. -/
namespace ColdStartV13.V0808GainChronologicalLeadingRead
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (Slots peek)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M N size slot not_spare key key_injective)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction
  (body tag select select_cast select_root select_actualW select_actualG)
open ColdStartV13.VisitNativeChronologicalBridge (label read_pack)
open ColdStartV13.VisitStackArrayRows (Idx)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch wide_ports)
open ColdStartV13.VisitCoefficientRetainedRows (nodeSlot)
open ColdStartV13.VisitStackAuxiliaryCoefficientCenter (port)
open ColdStartV13.VisitCoefficientEarlierCenters (noise)
open ColdStartV13.VisitCoefficientPhysicalPath (active retained)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total Reduction bare reduced)
open ColdStartV13.V0808GainPhysicalSlots (atNode fullSlots)
open ColdStartV13.V0808GainLiteralLocalK (addPair prefixCoeff observed)
open ColdStartV13.V0808GainLiteralLocalAddress (box)
open ColdStartV13.V0808GainChronologicalSideFrames (testedVector)
open ColdStartV13.V0808GainChronologicalMixedMarks (direction)
open ColdStartV13.V0808UniformGainColumn (uniformDirection)
open ColdStartV13.VisitAncestralStack (rayAt rayPath_rayAt)
open ColdStartV13.ComparisonTableTree (radius)
open ColdStartV13.ComparisonTableTree.Frame (nodePath)
open ColdStartV13.VisitController (rootIndices)
open ColdStartV13.VisitGrid (Clock Cube tilt θAt outIndex out_coords)
open ColdStartV13.VisitLocalActualRayEnvelope (boxNode rayPath)
open ColdStartV13.ComparisonPhysicalDraws (readBlock readBlock_apply)
open ColdStartV13.Quadrature (node)
open ColdStartV13.VisitSparePhysical (precisionGain)
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000
variable {d h m n : ℕ}
local notation "X" => Space d
local notation "Tn" => ClockScheduledRetainedColumn.size
local notation "Ntot" C:max => physicalCount (Data.p C) h+size (Data.p C) h

private theorem restrict (C : Data d) (u : Fin (Total C.p (h+1))→ℝ)
    (j : Fin (M C.p h)) (k : Fin (Total C.p (h+1)))
    (hk : select (p:=C.p) (h:=h) j=k.castSucc)
    (hj : j≠Fin.last (Ntot C)) : testedVector C u j=u k := by
  induction j using Fin.lastCases with
  | last => exact False.elim (hj rfl)
  | cast j =>
    rw [select_cast] at hk
    simpa only [testedVector,Fin.snoc_castSucc] using congrArg u (Fin.castSucc_injective _ hk)

private def wide (C : Data d) (z : ℝ) (a : Fin (Tn C.p (h+1))→ℝ) :
    Fin (Total C.p (h+1))→ℝ := Fin.cases z (Fin.addCases a (fun _=>0))

private theorem compact_root (C : Data d) (z : ℝ) (a : Fin (Tn C.p (h+1))→ℝ) :
    testedVector C (wide C z a) (slot (p:=C.p) (h:=h) none)=z := by
  rw [restrict C _ _ 0 (by simpa using select_root (p:=C.p) (h:=h)) (not_spare none)]
  rfl

private theorem compact_W (C : Data d) (z : ℝ) (a : Fin (Tn C.p (h+1))→ℝ)
    (w : N C.p h) : testedVector C (wide C z a) (slot (some (.inl w)))=0 := by
  rw [restrict C _ _ (noise (tag w)) (select_actualW w) (not_spare (some (.inl w)))]
  simp only [wide,noise,Fin.cases_succ,Fin.addCases_right]

private theorem compact_G (C : Data d) (z : ℝ) (a : Fin (Tn C.p (h+1))→ℝ)
    (w : N C.p h) : testedVector C (wide C z a) (slot (some (.inr w)))=a (tag w) := by
  rw [restrict C _ _ (active (tag w)) (select_actualG w) (not_spare (some (.inr w)))]
  simp only [wide,active,Fin.cases_succ,Fin.addCases_left]

private theorem pair_eval (dpos : 0<d) (s : Slots m n) (b : Idx n→ℝ)
    (c v : Fin m→ℝ)
    (hRead : ∀ y : State d m,(lift (d:=d) c).adjoint y.2=observed b (s.pack y)) :
    (∑ j,c j*v j)=∑ j,b j*v (label s j) := by
  let k : Fin d := ⟨0,dpos⟩
  let x : X := EuclideanSpace.single k 1
  let y : State d m := (0,lift v x)
  have hx : x k=1 := by simp [x,EuclideanSpace.single]
  have hl := congrArg (fun a : X=>a k) (hRead y)
  have ha : (lift (d:=d) c).adjoint y.2 k=∑ j,c j*v j := by
    rw [adjoint_apply_coord]
    simp only [y,lift_apply,hx,mul_one]
  have hp (j : Idx n) : peek (label s j) y k=v (label s j) := by
    change readBlock (label s j) (lift v x) k=_
    rw [readBlock_apply,lift_apply,hx,mul_one]
  have hb : observed b (s.pack y) k=∑ j,b j*v (label s j) := by
    unfold observed
    rw [WithLp.ofLp_sum,Finset.sum_apply]
    simp only [read_pack,PiLp.smul_apply,smul_eq_mul,hp]
  exact ha.symm.trans (hl.trans hb)

private theorem prefix_read (C : Data d) (i : Clock C.p) (hi : i∈rootIndices C.p)
    (l : List (Clock C.p)) (hl : l.length≤h)
    (z : ℝ) (a : Fin (Tn C.p (h+1))→ℝ) :
    (∑ j,prefixCoeff C.q i l j*
      testedVector C (wide C z a) (label (fullSlots i hi l hl) j))=
        (node ((2^C.p)^2) i/2)*z := by
  induction l with
  | nil =>
    change (∑ _ : Unit,(node ((2^C.p)^2) i/2)*
      testedVector C (wide C z a) (slot (p:=C.p) (h:=h) none))=_
    simp only [compact_root,Fintype.sum_unique]
  | cons j l ih =>
    have hl' : l.length<h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    let w := atNode i hi l hl'
    let s := fullSlots i hi l hl'.le
    let v := testedVector C (wide C z a)
    change (∑ k : Idx l.length ⊕ Bool,
      addPair (prefixCoeff C.q i l) (radius C.q i l*VisitShift.endpoint (C.q^2)) 0 k*
        v (label (.next s (slot (some (.inl w))) (slot (some (.inr w)))) k))=_
    rw [Fintype.sum_sum_type,Fintype.sum_bool]
    simp only [label,addPair,v,compact_W,mul_zero,zero_mul,add_zero]
    exact ih hl'.le

private theorem appended (C : Data d) (dpos : 0<d) (i : Clock C.p)
    (hi : i∈rootIndices C.p) (l : List (Clock C.p)) (hl : l.length<h)
    (c : Fin (M C.p h)→ℝ) (uW uG z : ℝ) (a : Fin (Tn C.p (h+1))→ℝ)
    (hRead :
      let hh : (i::l).length≤h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
      ∀ y : State d (M C.p h),(lift (d:=d) c).adjoint y.2=
        observed (addPair (prefixCoeff C.q i l) uW uG) ((fullSlots i hi (i::l) hh).pack y)) :
    (∑ j,c j*testedVector C (wide C z a) j)=
      (node ((2^C.p)^2) i/2)*z+uG*a (tag (atNode i hi l hl)) := by
  let s := fullSlots i hi l hl.le
  let w := atNode i hi l hl
  let v := testedVector C (wide C z a)
  have he := pair_eval dpos (.next s (slot (some (.inl w))) (slot (some (.inr w))))
    (addPair (prefixCoeff C.q i l) uW uG) c v hRead
  rw [he]
  change (∑ k : Idx l.length ⊕ Bool,
    addPair (prefixCoeff C.q i l) uW uG k*
      v (label (.next s (slot (some (.inl w))) (slot (some (.inr w)))) k))=_
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  simp only [label,addPair,v,compact_W,compact_G,mul_zero,add_zero]
  rw [show (∑ j,prefixCoeff C.q i l j*testedVector C (wide C z a) (label s j))=
    (node ((2^C.p)^2) i/2)*z from prefix_read C i hi l hl.le z a]

/-- The same originally chosen chart, without reselecting a witness,
has just one contributing non-root physical G direction. -/
theorem localRead (C : Data d) (dpos : 0<d) (H : C.H=h+1) (w : N C.p h)
    (u : C.ClockChoice) (b : Option (Cube C.p))
    (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ)
    (hm : V0808GainLiteralLocalBookAddress.LocalMaterial C H w u b E c)
    (z : ℝ) (a : Fin (Tn C.p (h+1))→ℝ) :
    (∑ j,c j*testedVector C (wide C z a) j)=
      (node ((2^C.p)^2) (root C w).val/2)*z+
        radius C.q (root C w).val (List.ofFn (branch C H w).2)*
          (b.elim 0 (θAt C.p (C.q^2) C.L))*a (tag w) := by
  let i := root C w
  let l := List.ofFn (branch C H w).2
  let v := box C H w u b
  have hl : l.length<h := by rw [show l.length=w.val.1.val from List.length_ofFn];exact w.property.1
  have hw : atNode i.val i.property l hl=w := by
    apply key_injective
    change nodePath i.val (rayPath (rayAt i.val l hl.le))=key w
    rw [rayPath_rayAt]
    exact VisitStackAuxiliaryCoefficientNodeAddress.label C H w
  obtain ⟨e,_,_,hRead⟩ := hm
  have he := appended C dpos i.val i.property l hl c
    (radius C.q i.val l*VisitGrid.time C.p (C.q^2) v.2.1)
    (radius C.q i.val l*tilt (C.q^2) C.L v.2.2) z a hRead
  have hθ : tilt (C.q^2) C.L v.2.2=b.elim 0 (θAt C.p (C.q^2) C.L) := by
    cases b with
    | none => change tilt (C.q^2) C.L (1/2)=0; simp only [tilt,sub_self,mul_zero]
    | some k => rfl
  rwa [hθ,hw] at he

/-- Original positive entering path uses the true predecessor, whose
terminal G coefficient is zero. -/
theorem entering (C : Data d) (dpos : 0<d) (H : C.H=h+1) (w : N C.p h)
    (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ)
    (hm : V0808GainLiteralEnteringBook.EnteringMaterial C H w E c)
    (z : ℝ) (a : Fin (Tn C.p (h+1))→ℝ) :
    (∑ j,c j*testedVector C (wide C z a) j)=
      (node ((2^C.p)^2) (root C w).val/2)*z := by
  obtain ⟨k,l,_,hh,e,_,_,hRead⟩ := hm
  have hl : l.length<h := by simpa only [List.length_cons,Nat.succ_le_iff] using hh
  let i := root C w
  let v := boxNode (outIndex k)
  have he := appended C dpos i.val i.property l hl c
    (radius C.q i.val l*VisitGrid.time C.p (C.q^2) v.2.1)
    (radius C.q i.val l*tilt (C.q^2) C.L v.2.2) z a hRead
  have hθ : tilt (C.q^2) C.L v.2.2=0 := (out_coords C.p1 k (C.q^2) C.L).2
  simpa only [hθ,mul_zero,zero_mul,add_zero] using he

/-- The leading dot product of the ambient derivative uses only the
compact physical part, since the actual chart coefficient is zero on
its spare. -/
theorem tangent (C : Data d) (ζ : Reduction C.p (h+1))
    (u : Fin (Total C.p (h+1))→ℝ) (s : ℝ) {p : ℝ} (hp : 10≤p)
    (c : Fin (M C.p h)→ℝ) (hc : c (Fin.last (Ntot C))=0) :
    (∑i,c i*(precisionGain p*direction ζ u s p i))=
      ∑i,c i*testedVector C u i := by
  let j := Fin.last (Ntot C)
  have h := V0808GainFixedPhysicalColumns.actual (retained C.p (h+1) ζ s) u hp
  change V0808GainNormalizedAngularMarks.physical j (precisionGain p) (direction ζ u s p)=
    testedVector C u at h
  rw [←h]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i=j
  · rw [hi,show c j=0 from hc,zero_mul,zero_mul]
  · simp only [V0808GainNormalizedAngularMarks.physical,ite_eq_right hi]

theorem length (C : Data d) (dpos : 0<d) (H : C.H=h+1) (w : N C.p h)
    (u : C.ClockChoice) (b : Option (Cube C.p))
    (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ)
    (hm : V0808GainLiteralLocalBookAddress.LocalMaterial C H w u b E c)
    (ζ : Reduction C.p (h+1)) (s : ℝ) {p : ℝ} (hp : 10≤p)
    (hc : c (Fin.last (Ntot C))=0) :
    (∑i,c i*(precisionGain p*direction ζ (bare C.p (h+1) ζ) s p i))=
      node ((2^C.p)^2) (root C w).val/2+
        radius C.q (root C w).val (List.ofFn (branch C H w).2)*
          (b.elim 0 (θAt C.p (C.q^2) C.L))*reduced C.p (h+1) ζ (tag w) := by
  rw [tangent C ζ _ s hp c hc]
  rw [show bare C.p (h+1) ζ=wide C 1 (reduced C.p (h+1) ζ) from rfl]
  simpa only [mul_one] using localRead C dpos H w u b E c hm 1 (reduced C.p (h+1) ζ)

theorem uniform (C : Data d) (dpos : 0<d) (H : C.H=h+1) (w : N C.p h)
    (u : C.ClockChoice) (b : Option (Cube C.p))
    (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ)
    (hm : V0808GainLiteralLocalBookAddress.LocalMaterial C H w u b E c)
    (ζ ζ' : Reduction C.p (h+1)) (s : ℝ) {p : ℝ} (hp : 10≤p)
    (hc : c (Fin.last (Ntot C))=0) :
    (∑i,c i*(precisionGain p*direction ζ' (uniformDirection ζ s) s p i))=
      s*(radius C.q (root C w).val (List.ofFn (branch C H w).2)*
        (b.elim 0 (θAt C.p (C.q^2) C.L))*reduced C.p (h+1) ζ (tag w)) := by
  rw [tangent C ζ' _ s hp c hc]
  have he := localRead C dpos H w u b E c hm 0 (fun i=>s*reduced C.p (h+1) ζ i)
  rw [show uniformDirection ζ s=wide C 0 (fun i=>s*reduced C.p (h+1) ζ i) from rfl]
  rw [he]
  ring


private theorem cast_index_lift {m n : ℕ} (e : m=n) (x : X) :
    (e ▸ (lift (fun j : Fin m=>(j.val:ℝ)) x) : ArraySpace n d)=
      lift (fun j : Fin n=>(j.val:ℝ)) x := by
  subst n
  rfl

/-- The exact compact G tag is the original chosen retained slot. The
comparison uses the sealed physical W/G read equality, not a new
choice of address. A single genuine coordinate distinguishes slots. -/
theorem tag_cast (C : Data d) (dpos : 0<d) (H : C.H=h+1) (w : N C.p h) :
    Fin.cast (congrArg (Tn C.p) H) (nodeSlot C (root C w) (branch C H w))=tag w := by
  let k : Fin d := ⟨0,dpos⟩
  let x : X := EuclideanSpace.single k 1
  let j := nodeSlot C (root C w) (branch C H w)
  let y := lift (fun t : Fin (Total C.p C.H+1)=>(t.val:ℝ)) x
  have hx : x k=1 := by simp [x,EuclideanSpace.single]
  have hr := congrArg (fun z : X×X=>z.2) (wide_ports C H w y)
  change readBlock (active j).castSucc y=
    readBlock (active (port w)).castSucc
      ((congrArg (fun n=>Total C.p n+1) H) ▸ y) at hr
  rw [show port w=tag w from rfl,show y=lift (fun t : Fin (Total C.p C.H+1)=>(t.val:ℝ)) x from rfl,
    cast_index_lift] at hr
  have he := congrArg (fun z : X=>z k) hr
  simp only [readBlock_apply,lift_apply,hx,mul_one,Fin.val_castSucc,active,Fin.val_succ,
    Fin.val_castAdd] at he
  apply Fin.ext
  change j.val=(tag w).val
  have he' : j.val+1=(tag w).val+1 := by exact_mod_cast he
  omega

private theorem reduced_cast {p m n : ℕ} (H : m=n) (ζ : Reduction p m) (j : Fin (Tn p m)) :
    reduced p n (H ▸ ζ) (Fin.cast (congrArg (Tn p) H) j)=reduced p m ζ j := by
  subst n
  rfl

/-- Exact auxiliary coefficient in terms of the original retained row
nodeSlot, not the compact index or a numerical majorant. -/
theorem original_reduced (C : Data d) (dpos : 0<d) (H : C.H=h+1)
    (w : N C.p h) (ζ : Reduction C.p C.H) :
    reduced C.p (h+1) (H ▸ ζ) (tag w)=
      reduced C.p C.H ζ (nodeSlot C (root C w) (branch C H w)) := by
  rw [←tag_cast C dpos H w]
  exact reduced_cast H ζ _

/-- No angular contribution arises on the original root chart. -/
theorem rootOnly (C : Data d) (dpos : 0<d) (τ : ℝ)
    (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ)
    (hm : V0808GainLiteralRootBook.RootMaterial C E c τ)
    (z : ℝ) (a : Fin (Tn C.p (h+1))→ℝ) :
    (∑ j,c j*testedVector C (wide C z a) j)=τ*z := by
  let s : Slots (M C.p h) 0 := .root (slot (p:=C.p) (h:=h) none)
  obtain ⟨b,e,_,_,_,_,_,hRead,_⟩ := hm
  have he (y : State d (M C.p h)) :
      (lift (d:=d) c).adjoint y.2=observed (fun _ : Idx 0=>τ) (s.pack y) := by
    have h := hRead y
    change y.1+τ • (s.pack y).2=y.1+(lift (d:=d) c).adjoint y.2 at h
    have h' := add_left_cancel h
    rw [←h']
    change τ • (s.pack y).2=∑ _ : Unit,τ • (s.pack y).2
    simp only [Fintype.sum_unique]
  rw [pair_eval dpos s (fun _=>τ) c _ he]
  change (∑ _ : Unit,τ*testedVector C (wide C z a) (slot (p:=C.p) (h:=h) none))=_
  simp only [compact_root,Fintype.sum_unique]


theorem root_length (C : Data d) (dpos : 0<d) (τ : ℝ)
    (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ)
    (hm : V0808GainLiteralRootBook.RootMaterial C E c τ)
    (ζ : Reduction C.p (h+1)) (s : ℝ) {p : ℝ} (hp : 10≤p)
    (hc : c (Fin.last (Ntot C))=0) :
    (∑i,c i*(precisionGain p*direction ζ (bare C.p (h+1) ζ) s p i))=τ := by
  rw [tangent C ζ _ s hp c hc]
  rw [show bare C.p (h+1) ζ=wide C 1 (reduced C.p (h+1) ζ) from rfl]
  simpa only [mul_one] using rootOnly C dpos τ E c hm 1 (reduced C.p (h+1) ζ)

theorem root_uniform (C : Data d) (dpos : 0<d) (τ : ℝ)
    (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ)
    (hm : V0808GainLiteralRootBook.RootMaterial C E c τ)
    (ζ ζ' : Reduction C.p (h+1)) (s : ℝ) {p : ℝ} (hp : 10≤p)
    (hc : c (Fin.last (Ntot C))=0) :
    (∑i,c i*(precisionGain p*direction ζ' (uniformDirection ζ s) s p i))=0 := by
  rw [tangent C ζ' _ s hp c hc]
  rw [show uniformDirection ζ s=wide C 0 (fun i=>s*reduced C.p (h+1) ζ i) from rfl]
  simpa only [mul_zero] using
    rootOnly C dpos τ E c hm 0 (fun j=>s*reduced C.p (h+1) ζ j)

theorem entering_length (C : Data d) (dpos : 0<d) (H : C.H=h+1)
    (w : N C.p h) (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ)
    (hm : V0808GainLiteralEnteringBook.EnteringMaterial C H w E c)
    (ζ : Reduction C.p (h+1)) (s : ℝ) {p : ℝ} (hp : 10≤p)
    (hc : c (Fin.last (Ntot C))=0) :
    (∑i,c i*(precisionGain p*direction ζ (bare C.p (h+1) ζ) s p i))=
      node ((2^C.p)^2) (root C w).val/2 := by
  rw [tangent C ζ _ s hp c hc]
  rw [show bare C.p (h+1) ζ=wide C 1 (reduced C.p (h+1) ζ) from rfl]
  simpa only [mul_one] using entering C dpos H w E c hm 1 (reduced C.p (h+1) ζ)

theorem entering_uniform (C : Data d) (dpos : 0<d) (H : C.H=h+1)
    (w : N C.p h) (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ)
    (hm : V0808GainLiteralEnteringBook.EnteringMaterial C H w E c)
    (ζ ζ' : Reduction C.p (h+1)) (s : ℝ) {p : ℝ} (hp : 10≤p)
    (hc : c (Fin.last (Ntot C))=0) :
    (∑i,c i*(precisionGain p*direction ζ' (uniformDirection ζ s) s p i))=0 := by
  rw [tangent C ζ' _ s hp c hc]
  rw [show uniformDirection ζ s=wide C 0 (fun i=>s*reduced C.p (h+1) ζ i) from rfl]
  simpa only [mul_zero] using
    entering C dpos H w E c hm 0 (fun j=>s*reduced C.p (h+1) ζ j)

#assert_standard_axioms ColdStartV13.V0808GainChronologicalLeadingRead.localRead
#assert_standard_axioms ColdStartV13.V0808GainChronologicalLeadingRead.entering
#assert_standard_axioms ColdStartV13.V0808GainChronologicalLeadingRead.original_reduced
#assert_standard_axioms ColdStartV13.V0808GainChronologicalLeadingRead.rootOnly
#assert_standard_axioms ColdStartV13.V0808GainChronologicalLeadingRead.length
#assert_standard_axioms ColdStartV13.V0808GainChronologicalLeadingRead.uniform
#assert_standard_axioms ColdStartV13.V0808GainChronologicalLeadingRead.root_length
#assert_standard_axioms ColdStartV13.V0808GainChronologicalLeadingRead.entering_uniform
end
end ColdStartV13.V0808GainChronologicalLeadingRead
