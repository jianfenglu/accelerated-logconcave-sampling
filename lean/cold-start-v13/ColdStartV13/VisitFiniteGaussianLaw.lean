import ColdStartV13.VisitDeterministicDraws
import ColdStartV13.VisitArrayConditioning

/-!
# One finite IID Gaussian cylinder for the entire scheduled driver

The physical and final decoder request lists are static after precision
selection. The cylinder includes every initial, per-step base, length,
visit, refresh, and terminal draw, with one coordinate per scalar draw.
-/ 

namespace ColdStartV13.VisitFiniteGaussianLaw

open VisitController VisitGaussianSupply VisitNoisePathTrace VisitDeterministicDraws
open VisitArrayConditioning MeasureTheory ProbabilityTheory

noncomputable section

def physRequests (p d : ℕ) (q L : ℝ) (k : ℕ) : List (List (Edge p) × NoiseRole) :=
  requests (physicalInternalConfigs q L (fun _ : Vec d => 0) (fun _ _ => 0) k 0 0)

def decRequests (p d : ℕ) (q L : ℝ) (k : ℕ) : List (List (Edge p) × NoiseRole) :=
  requests (internalConfigs q L (fun _ : Vec d => 0) (fun _ _ => 0) k (initialCfg .decode 0 0 (firstRoot p)))

theorem physRequests_actual {p d : ℕ} (q L : ℝ) (k : ℕ) (gradient : Vec d → Vec d)
    (noise : Noise p d) (X Z : Vec d) :
    requests (physicalInternalConfigs q L gradient noise k X Z) = physRequests p d q L k :=
  physicalRequests_deterministic q L _ _ _ _ k _ _ _ _

theorem decRequests_actual {p d : ℕ} (q L : ℝ) (k : ℕ) (gradient : Vec d → Vec d)
    (noise : Noise p d) (X Z : Vec d) :
    requests (internalConfigs q L gradient noise k (initialCfg .decode X Z (firstRoot p))) =
      decRequests p d q L k :=
  decoderRequests_deterministic q L _ _ _ _ k _ _ _ _

theorem physRequests_nodup (p d : ℕ) (q L : ℝ) (k : ℕ) : (physRequests p d q L k).Nodup :=
  physicalRequests_distinct q L _ _ k _ _

theorem decRequests_nodup (p d : ℕ) (q L : ℝ) (k : ℕ) : (decRequests p d q L k).Nodup :=
  decoderRequests_distinct q L _ _ k _ _

abbrev PhysSlot (p d : ℕ) (q L : ℝ) (k : ℕ) :=
  (Fin (actualCount p (k+1)) ⊕ (Fin ((physRequests p d q L k).length) ⊕ (Unit ⊕ Unit)))

abbrev DecSlot (p d : ℕ) (q L : ℝ) (k : ℕ) :=
  Fin k ⊕ (Fin ((decRequests p d q L k).length) ⊕ (Unit ⊕ Unit))

abbrev FullVectorSlot (p d N : ℕ) (q L : ℝ) (k : ℕ) :=
  (Unit ⊕ Unit) ⊕ ((Fin N × PhysSlot p d q L k) ⊕ DecSlot p d q L k)

abbrev FullScalarSlot (p d N : ℕ) (q L : ℝ) (k : ℕ) :=
  (Fin N × Fin 2) ⊕ (FullVectorSlot p d N q L k × Fin d)

def physTag {p d : ℕ} {q L : ℝ} {k : ℕ} (t : ℕ) : PhysSlot p d q L k → VectorTag p
  | .inl i => .physicalBase t i.val
  | .inr (.inl i) =>
    let a := (physRequests p d q L k).get i
    .physicalVisit t a.1 a.2
  | .inr (.inr (.inl ())) => .position t
  | .inr (.inr (.inr ())) => .refresh t

def decTag {p d : ℕ} {q L : ℝ} {k : ℕ} : DecSlot p d q L k → VectorTag p
  | .inl i => .decoderBase i.val
  | .inr (.inl i) =>
    let a := (decRequests p d q L k).get i
    .decoderVisit a.1 a.2
  | .inr (.inr (.inl ())) => .decoderRoot
  | .inr (.inr (.inr ())) => .decoderSmooth

def fullVectorTag {p d N : ℕ} {q L : ℝ} {k : ℕ} : FullVectorSlot p d N q L k → VectorTag p
  | .inl (.inl ()) => .firstX
  | .inl (.inr ()) => .firstP
  | .inr (.inl tx) => physTag tx.1.val tx.2
  | .inr (.inr x) => decTag x

def fullAddress {p d N : ℕ} {q L : ℝ} {k : ℕ} : FullScalarSlot p d N q L k → Address d
  | .inl tside => .inl (tside.1.val,tside.2)
  | .inr tx => .inr (⟨p,fullVectorTag tx.1⟩,tx.2)

private theorem fullVectorTag_injective {p d N : ℕ} {q L : ℝ} {k : ℕ} :
    Function.Injective (fullVectorTag (p:=p) (d:=d) (N:=N) (q:=q) (L:=L) (k:=k)) := by
  rintro (a|⟨t,i⟩|a) (b|⟨u,j⟩|b) h
  · cases a <;> cases b <;> simp_all [fullVectorTag]
  · rcases j with _|_|(_|_) <;> cases a <;> simp [fullVectorTag,physTag] at h
  · rcases b with _|_|(_|_) <;> cases a <;> simp [fullVectorTag,decTag] at h
  · rcases i with _|_|(_|_) <;> cases b <;> simp [fullVectorTag,physTag] at h
  · rcases i with i|i|(_|_) <;> rcases j with j|j|(_|_) <;> simp_all [fullVectorTag,physTag,Fin.ext_iff]
    have hh : (physRequests p d q L k).get i = (physRequests p d q L k).get j := Prod.ext h.2.1 h.2.2
    exact congrArg Fin.val ((physRequests_nodup p d q L k).injective_get hh)
  · rcases i with _|_|(_|_) <;> rcases b with _|_|(_|_) <;>
      simp [fullVectorTag,physTag,decTag] at h
  · rcases a with _|_|(_|_) <;> cases b <;> simp [fullVectorTag,decTag] at h
  · rcases a with _|_|(_|_) <;> rcases j with _|_|(_|_) <;>
      simp [fullVectorTag,physTag,decTag] at h
  · rcases a with a|a|(_|_) <;> rcases b with b|b|(_|_) <;> simp_all [fullVectorTag,decTag,Fin.ext_iff]
    have hh : (decRequests p d q L k).get a = (decRequests p d q L k).get b := Prod.ext h.1 h.2
    exact congrArg Fin.val ((decRequests_nodup p d q L k).injective_get hh)

theorem fullAddress_injective {p d N : ℕ} {q L : ℝ} {k : ℕ} :
    Function.Injective (fullAddress (p:=p) (d:=d) (N:=N) (q:=q) (L:=L) (k:=k)) := by
  intro a b hab
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      have h := Sum.inl.inj hab
      exact congrArg Sum.inl (Prod.ext (Fin.ext (congrArg Prod.fst h)) (congrArg (fun x : ℕ × Fin 2 => x.2) h))
    | inr j => cases hab
  | inr i =>
    cases b with
    | inl j => cases hab
    | inr j =>
      have h := Sum.inr.inj hab
      have htag : fullVectorTag i.1 = fullVectorTag j.1 := eq_of_heq
        ((Sigma.mk.inj_iff (β:=fun p => VectorTag p)).mp (congrArg Prod.fst h)).2
      have hc : i.2 = j.2 := congrArg (fun x : VectorAddress × Fin d => x.2) h
      exact congrArg Sum.inr (Prod.ext (fullVectorTag_injective htag) hc)

theorem fullCylinder_law (p d N : ℕ) (q L : ℝ) (k : ℕ) :
    HasLaw (fun ω : Realization d => fun i : FullScalarSlot p d N q L k => ω (fullAddress i))
      (Measure.pi (fun _ : FullScalarSlot p d N q L k => gaussianReal 0 1)) (baseMeasure d) :=
  indexed_cylinder_gaussian fullAddress fullAddress_injective

end
end ColdStartV13.VisitFiniteGaussianLaw
