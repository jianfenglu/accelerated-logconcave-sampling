import ColdStartV13.VisitActualPositionSourceLaw
namespace ColdStartV13.VisitTriangularTrace
open Set
noncomputable section
variable {S X B : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Add a block behind a fully observed prefix. Its center is computed
from the observed prefix, hence the inverse reads the same center.
This keeps all preceding Jacobians rather than working in isolation. -/
def extend (e : S≃S) (C : S→X) (f : X→B≃B) : S×B ≃ S×B where
  toFun z := (e z.1, f (C (e z.1)) z.2)
  invFun y := (e.symm y.1,(f (C y.1)).symm y.2)
  left_inv z := by simp
  right_inv z := by simp

/-- Actual finite ancestry can be appended with no loss of jet order. -/
theorem extend_jets (e : S≃S) (C : S→X) (f : X→B≃B)
    (he : ContDiff ℝ 3 e) (hi : ContDiff ℝ 3 e.symm)
    (hC : ContDiff ℝ 3 C) (hF : ContDiff ℝ 3 (fun z : X×B => f z.1 z.2))
    (hI : ContDiff ℝ 3 (fun z : X×B => (f z.1).symm z.2)) :
    ContDiff ℝ 3 (extend e C f) ∧ ContDiff ℝ 3 (extend e C f).symm := by
  have hf := he.comp (contDiff_fst (E:=S) (F:=B))
  exact ⟨hf.prodMk (hF.comp ((hC.comp hf).prodMk contDiff_snd)),
    (hi.comp contDiff_fst).prodMk (hI.comp ((hC.comp contDiff_fst).prodMk contDiff_snd))⟩

/-- The next center is the stated linear combination of the observed
pair, not a new nonlinear input coordinate after substitution. -/
def nextCenter (C : S→X) (a b : ℝ) (z : S×(X×X)) : X :=
  C z.1 + a • z.2.1 + b • z.2.2

theorem nextCenter_jets (C : S→X) (a b : ℝ) (hC : ContDiff ℝ 3 C) :
    ContDiff ℝ 3 (nextCenter C a b) :=
  ((hC.comp contDiff_fst).add ((contDiff_fst.comp contDiff_snd).const_smul _)).add
    ((contDiff_snd.comp contDiff_snd).const_smul _)

end
end ColdStartV13.VisitTriangularTrace
#print axioms ColdStartV13.VisitTriangularTrace.extend_jets
namespace ColdStartV13.VisitTriangularTrace
noncomputable section
def Tape (E : Type*) : ℕ→Type _
  | 0 => E×E
  | n+1 => Tape E n × (E×E)

@[instance_reducible] def tapeGroup (E : Type*) [NormedAddCommGroup E] : (n : ℕ)→NormedAddCommGroup (Tape E n)
  | 0 => inferInstanceAs (NormedAddCommGroup (E×E))
  | n+1 => letI := tapeGroup E n; inferInstanceAs (NormedAddCommGroup (Tape E n × (E×E)))
attribute [instance] tapeGroup

@[instance_reducible] def tapeNormed (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : (n : ℕ)→NormedSpace ℝ (Tape E n)
  | 0 => inferInstanceAs (NormedSpace ℝ (E×E))
  | n+1 => letI := tapeNormed E n; inferInstanceAs (NormedSpace ℝ (Tape E n × (E×E)))
attribute [instance] tapeNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem tape_extend_jets {n : ℕ} (e : Tape E n ≃ Tape E n) (C : Tape E n→E) (f : E→(E×E)≃(E×E))
    (he : ContDiff ℝ 3 e) (hi : ContDiff ℝ 3 e.symm) (hC : ContDiff ℝ 3 C)
    (hF : ContDiff ℝ 3 (fun z : E×(E×E) => f z.1 z.2))
    (hI : ContDiff ℝ 3 (fun z : E×(E×E) => (f z.1).symm z.2)) :
    let T : Tape E (n+1) ≃ Tape E (n+1) := extend e C f
    ContDiff ℝ 3 T ∧ ContDiff ℝ 3 T.symm := by
  exact extend_jets e C f he hi hC hF hI
end
end ColdStartV13.VisitTriangularTrace
#print axioms ColdStartV13.VisitTriangularTrace.tape_extend_jets