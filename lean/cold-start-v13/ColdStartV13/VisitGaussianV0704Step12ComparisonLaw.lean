import ColdStartV13.VisitGaussianV0704Step11CanonicalMarks

namespace ColdStartV13.VisitGaussianV0704Step12ComparisonLaw
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeHistoryState
open ColdStartV13.VisitGaussianPhysicalLabels ColdStartV13.VisitGaussianPhysicalPrefixReplay
open ColdStartV13.VisitGaussianPhysicalBranch ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitGaussianV0704Step06JointCache ColdStartV13.VisitGaussianV0704Step08CacheRead
open ColdStartV13.VisitGaussianV0704Step09Chronology ColdStartV13.VisitGaussianV0704Step11CanonicalMarks
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableRead ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitProjectionWeights
open MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

open Classical in
def read (C : Data d) (w : I C→E) (path : List (Edge C.p)) : E :=
  let k := (pickSlot (C.k/2) path).val-1
  if h : k<count C then w ⟨k,h⟩ else 0

private theorem label_slot (C : Data d) {p : List (Edge C.p)}
    (hp : ∃ a,(p,a)∈physicalWeights C.p (C.k/2)) :
    ∃ i : I C,addr (nodeAt C i)=p := by
  obtain ⟨a,ha⟩:=hp
  have hL : p∈(published C).map addr := by
    rw [published_addresses C]
    exact List.mem_map_of_mem (f:=Prod.fst) ha
  obtain ⟨x,hx,he⟩:=List.mem_map.mp hL
  obtain ⟨i,hi⟩:=List.mem_iff_get.mp hx
  exact ⟨i,(congrArg addr hi).trans he⟩

theorem read_node (C : Data d) (w : I C→E) (i : I C) :
    read C w (addr (nodeAt C i))=w i := by
  simp only [read,canonical_slot,Nat.add_sub_cancel,dite_eq_left i.isLt]

theorem read_canonical (C : Data d) (z : A C) (path : List (Edge C.p))
    (hp : ∃ a,(path,a)∈physicalWeights C.p (C.k/2)) :
    read C (restrict C z) path=readBlock (pickSlot (C.k/2) path) z := by
  obtain ⟨i,he⟩:=label_slot C hp
  rw [←he,read_node]
  rfl

theorem read_actual (C : Data d) (W : List (Edge C.p)→E) (path : List (Edge C.p))
    (hp : ∃ a,(path,a)∈physicalWeights C.p (C.k/2)) :
    read C (fun i=>W (addr (nodeAt C i))) path=W path := by
  obtain ⟨i,he⟩:=label_slot C hp
  rw [←he,read_node]

private theorem ancestor_drop {p : ℕ} {a l : List (Clock p)} (h : a∈ancestors l) :
    a=l.drop (l.length-a.length) := by
  induction l with
  | nil => simp [ancestors] at h
  | cons j l ih =>
    rw [ancestors,List.mem_cons] at h
    rcases h with rfl | h
    · simp only [List.length_cons,Nat.add_sub_cancel_left,List.drop_succ_cons,List.drop_zero]
    · have hl := ancestor_length h
      rw [List.length_cons,show l.length+1-a.length=(l.length-a.length)+1 by omega,
        List.drop_succ_cons]
      exact ih h

private theorem force_congr (C : Data d) (X Z : E) (W W' G G' : List (Edge C.p)→E)
    (i : Clock C.p) (l : List (Clock C.p))
    (hw : ∀ a∈ancestors l,W (nodePath i a)=W' (nodePath i a))
    (hg : ∀ a∈ancestors l,G (nodePath i a)=G' (nodePath i a)) :
    C.frame.physicalForce X Z W G i l=C.frame.physicalForce X Z W' G' i l := by
  unfold physicalForce
  congr 1
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hw₀ := hw l (by simp [ancestors])
    have hg₀ := hg l (by simp [ancestors])
    have hPrev := ih (fun a ha=>hw a (by simp [ancestors,ha])) (fun a ha=>hg a (by simp [ancestors,ha]))
    simp only [physicalCenter,hPrev,hw₀,hg₀]

/-- Both force readers inspect only published physical ancestors of
actual terminal rows. The two unused coordinates of the full
canonical W-array do not affect this impulse. -/
theorem impulse_congr (C : Data d) (b : ℝ) (X P Z : E) (W W' G G' : List (Edge C.p)→E)
    (hW : ∀ p,(∃ a,(p,a)∈physicalWeights C.p (C.k/2))→W p=W' p)
    (hG : ∀ p,(∃ a,(p,a)∈physicalWeights C.p (C.k/2))→G p=G' p) :
    impulse C.frame (C.k/2-1) b X P Z W G=impulse C.frame (C.k/2-1) b X P Z W' G' := by
  unfold impulse readForce
  apply congrArg (fun x : E=>P-b • x)
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  congr 1
  have he : C.k/2-1+1=C.k/2 := by have := C.k16;omega
  have hf a (ha : a∈ancestors j.1.2) :
      ∃ w,(nodePath j.1.1 a,w)∈physicalWeights C.p (C.k/2) := by
    have hD := frontier_depth hj
    have hh := ancestor_length ha
    have hL : a.length<C.k/2-1 := hh.trans_eq hD
    obtain ⟨w,hw⟩:=ancestor_exact_physical_label hj hL
    have hDrop : j.1.2.drop (C.k/2-1-a.length)=a := by
      rw [←hD,←ancestor_drop ha]
    exact ⟨w,by rwa [hDrop,he] at hw⟩
  exact force_congr C X Z W W' G G' j.1.1 j.1.2 (fun a ha=>hW _ (hf a ha)) (fun a ha=>hG _ (hf a ha))

def short (C : Data d) (b : ℝ) (X P : E) (q : A C×(I C→E)) : E :=
  impulse C.frame (C.k/2-1) b X P (rootDraw C q.1) (read C q.2) (fun path=>cachedGain path q.1)

def ideal (C : Data d) (b : ℝ) (X P : E) (q : A C×A C) : E :=
  impulse C.frame (C.k/2-1) b X P (rootDraw C q.1)
    (fun path=>readBlock (pickSlot (C.k/2) path) q.2)
    (fun path=>readBlock (pickSlot (C.k/2) path) q.1)

theorem ideal_eq (C : Data d) (b : ℝ) (X P : E) (a w : A C) :
    short C b X P (a,restrict C w)=ideal C b X P (a,w) := by
  exact impulse_congr C b X P (rootDraw C a) _ _ _ _
    (fun p hp=>read_canonical C w p hp) (fun p hp=>by
      simp only [cachedGain,gain a p hp,Option.getD_some,WithLp.toLp_ofLp])

/-- Pointwise native exact comparison impulse, before comparison
against the numerical executable force. -/
theorem native_eq (C : Data d) (b : ℝ) (X P : E) (B : ClockBank d) (a : A C) (n : Noise C.p d) :
    let W := Wmap C B (decorate C a n) X (rootDraw C a)
    short C b X P (a,fun i=>W (addr (nodeAt C i))) =
      impulse C.frame (C.k/2-1) b X P (rootDraw C a) W (Gmap C (decorate C a n)) := by
  intro W
  exact impulse_congr C b X P (rootDraw C a) _ _ _ _ (fun p hp=>read_actual C W p hp)
    (fun p _=>rfl)

theorem short_measurable (C : Data d) (b : ℝ) (X P : E) :
    Measurable (short C b X P) := by
  classical
  have hW (p : List (Edge C.p)) : ∃ k : NNReal,LipschitzWith k
      (fun q : A C×(I C→E)=>read C q.2 p) := by
    let j := (pickSlot (C.k/2) p).val-1
    by_cases h : j<count C
    · let i : I C := ⟨j,h⟩
      have he : (fun q : A C×(I C→E)=>read C q.2 p)=(fun q=>q.2 i) := by
        funext q
        change (if u : j<count C then q.2 ⟨j,u⟩ else 0)=q.2 i
        rw [dite_eq_left h]
      rw [he]
      have hEval : LipschitzWith 1 (fun z : I C→E=>z i) :=
        ComparisonTableTree.Frame.pi_eval_lipschitz i
      exact ⟨_,hEval.comp LipschitzWith.prod_snd⟩
    · have he : (fun q : A C×(I C→E)=>read C q.2 p)=(fun _=>0) := by
        funext q
        change (if u : j<count C then q.2 ⟨j,u⟩ else 0)=0
        rw [dite_eq_right h]
      rw [he]
      exact ⟨_,LipschitzWith.const _⟩
  have hG (p : List (Edge C.p)) : ∃ k : NNReal,LipschitzWith k
      (fun q : A C×(I C→E)=>cachedGain p q.1) := by
    by_cases hp : ∃ a,(p,a)∈physicalWeights C.p (C.k/2)
    · have he : (fun q : A C×(I C→E)=>cachedGain p q.1)=
          (fun q=>readBlock (pickSlot (C.k/2) p) q.1) := by
        funext q
        simp only [cachedGain,gain _ p hp,Option.getD_some,WithLp.toLp_ofLp]
      rw [he]
      exact ⟨_,(readBlock (pickSlot (C.k/2) p)).lipschitzWith.comp LipschitzWith.prod_fst⟩
    · have e : (fun q : A C×(I C→E)=>cachedGain p q.1)=(fun _=>0) := by
        funext q
        simp only [cachedGain,absent q.1 p hp,Option.getD_none,WithLp.toLp_zero]
      rw [e]
      exact ⟨_,LipschitzWith.const _⟩
  obtain ⟨_,h⟩ := impulse_lipschitz C.frame (C.k/2-1) b
    (LipschitzWith.const (α:=A C×(I C→E)) X) (LipschitzWith.const P)
    ((readBlock (rootSlot C.p (C.k/2))).lipschitzWith.comp LipschitzWith.prod_fst) hW hG
  exact h.continuous.measurable

/-- The exact corrected comparison iterate has the original canonical
physical impulse law at every fixed X, P and gain/length choice.
This is only the comparison law; the weighted numerical-error
certificate is a separate part of V07.04. -/
theorem actual (C : Data d) (B : ClockBank d) (bank : GenuineBank C B) (X P : E)
    (b : ℝ) (t : ℕ) (g₁ g₂ : ℝ) :
    let μ := (stdGaussian (A C)).map
      (replaceProjection (lift (actualDirection C.p (C.k/2) g₁ g₂)) P)
    HasLaw (fun w : Realization d=>
      let a := conditionedPhysicalArray C.p (C.k/2) t g₁ g₂ (ofLp P) w
      let n := decorate C a ((VisitGaussianSupply.source w).step C.p t).fresh
      impulse C.frame (C.k/2-1) b X P (rootDraw C a)
        (Wmap C B n X (rootDraw C a)) (Gmap C n))
      ((μ.prod (stdGaussian (A C))).map (ideal C b X P)) (baseMeasure d) := by
  intro μ
  let f := short C b X P
  have hf := short_measurable C b X P
  have H := VisitGaussianV0704Step10PhysicalLaw.actual C B bank X t g₁ g₂ (ofLp P)
  simp only [WithLp.toLp_ofLp] at H
  have hF : HasLaw f ((μ.prod (Measure.pi (fun _ : I C=>stdGaussian E))).map f)
      (μ.prod (Measure.pi (fun _ : I C=>stdGaussian E))) := ⟨hf.aemeasurable,rfl⟩
  have hLaw := hF.comp H
  have hPull := ((MeasurePreserving.id μ).prod (VisitGaussianV0704Step11CanonicalMarks.law C)).map_eq
  have he : f ∘ Prod.map id (restrict C)=ideal C b X P := by
    funext q
    exact ideal_eq C b X P q.1 q.2
  have hGroup : (μ.prod (Measure.pi (fun _ : I C=>stdGaussian E))).map f =
      (μ.prod (stdGaussian (A C))).map (ideal C b X P) := by
    rw [←hPull,Measure.map_map hf (measurable_id.prodMap (VisitGaussianV0704Step11CanonicalMarks.law C).measurable),he]
  rw [←hGroup]
  convert hLaw using 1
  funext w
  exact (native_eq C b X P B _ _).symm
end
end ColdStartV13.VisitGaussianV0704Step12ComparisonLaw
#print axioms ColdStartV13.VisitGaussianV0704Step12ComparisonLaw.actual
