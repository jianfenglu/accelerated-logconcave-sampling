import ColdStartV13.ClockScheduledPathWords
/-! Exact reduced physical column in the concatenated retained Z,G,W array.
Unvisited rows stay independent or receive zero gain. The spare is outside
this array, and is given its canonical conditional law by the phase bracket. -/
namespace ColdStartV13.ClockScheduledRetainedColumn
open Finset MeasureTheory Real
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.VisitProjectionWeights
open ColdStartV13.VisitGaussianDirection ColdStartV13.VisitArrayConditioning
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ClockScheduledPathRenderer
noncomputable section

abbrev size (p H : ℕ) := (physicalWeights p H).length
abbrev Total (p H : ℕ) := (size p H+size p H)+1
abbrev Retained (p H d : ℕ) := ArraySpace (Total p H) d
abbrev Reduction (p H : ℕ) := Fin (size p H) → Set.Icc (0:ℝ) 1
def reduced (p H : ℕ) (z : Reduction p H) (i : Fin (size p H)) : ℝ :=
  (z i:ℝ)*((physicalWeights p H).get i).2

def bare (p H : ℕ) (z : Reduction p H) : Fin (Total p H)→ℝ :=
  Fin.cases 1 (Fin.addCases (reduced p H z) (fun _ => 0))
def normFactor (p H : ℕ) (z : Reduction p H) : ℝ := √(∑ i,(bare p H z i)^2)
def direction (p H : ℕ) (z : Reduction p H) (i : Fin (Total p H)) : ℝ :=
  bare p H z i/normFactor p H z

theorem bare_sq (p H : ℕ) (z : Reduction p H) :
    (∑ i,(bare p H z i)^2) = 1+∑ i,(reduced p H z i)^2 := by
  unfold Total bare
  rw [Fin.sum_univ_succ,Fin.sum_univ_add]
  simp
  apply Finset.sum_eq_zero
  intro i _
  have hn : i.addNat (size p H)=Fin.natAdd (size p H) i := Fin.ext (Nat.add_comm _ _)
  rw [hn,Fin.addCases_right]; norm_num

theorem norm_sq_bounds {p : ℕ} (hp : 1≤p) (H : ℕ) (z : Reduction p H) :
    0<normFactor p H z ∧ (normFactor p H z)^2≤2 := by
  have hg (i : Fin (size p H)) : (reduced p H z i)^2≤((physicalWeights p H).get i).2^2 := by
    unfold reduced
    rw [mul_pow]
    apply mul_le_of_le_one_left (sq_nonneg _)
    exact pow_le_one₀ (z i).2.1 (z i).2.2
  have hs : (∑ i : Fin (size p H),((physicalWeights p H).get i).2^2) =
      squares Prod.snd (physicalWeights p H) := by
    unfold squares
    conv_rhs => rw [← List.ofFn_get (physicalWeights p H),List.map_ofFn,List.sum_ofFn]
    rfl
  have hred := (Finset.sum_le_sum (fun i _ => hg i)).trans (hs.le.trans (physicalWeights_sq_le_one hp H))
  have hpos : 0<1+∑ i,(reduced p H z i)^2 := by positivity
  unfold normFactor
  rw [bare_sq]
  exact ⟨Real.sqrt_pos.mpr hpos,(Real.sq_sqrt hpos.le).trans_le (by linarith)⟩

theorem normalized_unit {p : ℕ} (hp : 1≤p) (H : ℕ) (z : Reduction p H) :
    (∑ i,(direction p H z i)^2)=1 := by
  have h := (norm_sq_bounds hp H z).1
  have hsq : (normFactor p H z)^2=∑ i,(bare p H z i)^2 := Real.sq_sqrt (by positivity)
  simp only [direction,div_pow,← Finset.sum_div,← hsq,div_self (pow_ne_zero 2 h.ne')]

def embedding {d : ℕ} (p H : ℕ) (z : Reduction p H) : Space d→L[ℝ]Retained p H d :=
  lift (direction p H z)

theorem embedding_unit {d p : ℕ} (hp : 1≤p) (H : ℕ) (z : Reduction p H) :
    (embedding (d:=d) p H z).adjoint.comp (embedding p H z)=ContinuousLinearMap.id ℝ (Space d) :=
  lift_isometry _ (normalized_unit hp H z)

theorem length_coefficient {p : ℕ} (hp : 1≤p) (H : ℕ) (z : Reduction p H) (s : ℝ)
    (hs : s∈Set.Ioo (0:ℝ) (1/16)) (i : Fin (Total p H)) :
    amplitude (normFactor p H z) s*direction p H z i=s*bare p H z i := by
  unfold amplitude direction
  rw [clipped_eq hs]
  field_simp [(norm_sq_bounds hp H z).1.ne']

def readLabel (p H d : ℕ) (isW : Bool) (path : List (Edge p)) : Retained p H d→L[ℝ]Space d :=
  let n := (pickSlot H path).val-1
  if h : n<size p H then
    let i : Fin (size p H) := ⟨n,h⟩
    readBlock (Fin.succ (if isW then Fin.natAdd (size p H) i else Fin.castAdd (size p H) i))
  else 0

def reads (p H d : ℕ) : Reads p (Retained p H d) (Space d) :=
  ⟨readBlock 0, readLabel p H d true, readLabel p H d false⟩

theorem readLabel_physical {p H d : ℕ} (isW : Bool) (path : List (Edge p))
    (h : ∃ w,(path,w)∈physicalWeights p H) :
    ∃ i : Fin (size p H), ((physicalWeights p H).get i).1=path ∧
      readLabel p H d isW path=readBlock
        (Fin.succ (if isW then Fin.natAdd (size p H) i else Fin.castAdd (size p H) i)) := by
  obtain ⟨hi,he⟩ := pickSlot_exact h
  let n := (pickSlot H path).val-1
  have hn : n<size p H := hi
  refine ⟨⟨n,hn⟩,?_,?_⟩
  · exact he
  · unfold readLabel
    rw [dite_eq_left hn]

end
end ColdStartV13.ClockScheduledRetainedColumn
