import ColdStartV13.VisitStackProgramRoutes
import ColdStartV13.VisitStackProgramLinearRoutes

namespace ColdStartV13.VisitStackTapeIso
open ContinuousLinearMap
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackProgramRoutes
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def packCLM : (n : ℕ)→E×Array E n→L[ℝ]Tape E n
  | 0 => ContinuousLinearMap.id ℝ (E×E)
  | n+1 =>
    let Q := ContinuousLinearMap.snd ℝ E (Array E n×(E×E))
    let pre := (ContinuousLinearMap.fst ℝ E (Array E n×(E×E))).prod
      ((ContinuousLinearMap.fst ℝ (Array E n) (E×E)).comp Q)
    ((packCLM n).comp pre).prod ((ContinuousLinearMap.snd ℝ (Array E n) (E×E)).comp Q)

theorem packCLM_apply (n : ℕ) (x : E) (a : Array E n) : packCLM n (x,a)=pack x a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (packCLM n (x,a.1),a.2)=(pack x a.1,a.2)
    rw [ih]

def splitCLM : (n : ℕ)→Tape E n→L[ℝ]E×Array E n
  | 0 => ContinuousLinearMap.id ℝ (E×E)
  | n+1 =>
    let pre := (splitCLM n).comp (ContinuousLinearMap.fst ℝ (Tape E n) (E×E))
    ((ContinuousLinearMap.fst ℝ E (Array E n)).comp pre).prod
      (((ContinuousLinearMap.snd ℝ E (Array E n)).comp pre).prod
        (ContinuousLinearMap.snd ℝ (Tape E n) (E×E)))

theorem split_pack (n : ℕ) (x : E) (a : Array E n) : splitCLM n (pack x a)=(x,a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((splitCLM n (pack x a.1)).1,(splitCLM n (pack x a.1)).2,a.2)=(x,a)
    rw [ih]
    rfl

theorem pack_split (n : ℕ) (a : Tape E n) :
    pack (splitCLM n a).1 (splitCLM n a).2=a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (pack (splitCLM n a.1).1 (splitCLM n a.1).2,a.2)=a
    exact Prod.ext (ih a.1) rfl

theorem split_second (n : ℕ) (a : Tape E n) : (splitCLM n a).2=unpack a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((splitCLM n a.1).2,a.2)=(unpack a.1,a.2)
    rw [ih]

omit [NormedSpace ℝ E] in
theorem pack_norm (n : ℕ) (x : E) (a : Array E n) : ‖pack x a‖=‖(x,a)‖ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ‖(pack x a.1,a.2)‖=‖(x,(a.1,a.2))‖
    simp only [Prod.norm_def,ih,max_assoc]

theorem packCLM_norm_le (n : ℕ) : ‖packCLM (E:=E) n‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  rintro ⟨x,a⟩
  rw [one_mul,packCLM_apply,pack_norm]

theorem splitCLM_norm_le (n : ℕ) : ‖splitCLM (E:=E) n‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro a
  rw [one_mul]
  have hp := pack_norm n (splitCLM n a).1 (splitCLM n a).2
  rw [pack_split] at hp
  exact hp.ge

/-- Isomorphism between the exact chronological tape and the
position/array product used by the fixed-observation derivative. -/
def tapeIso (n : ℕ) : (E×Array E n) ≃L[ℝ] Tape E n where
  toFun := packCLM n
  invFun := splitCLM n
  left_inv := fun ⟨z,a⟩=>by
    rw [packCLM_apply,split_pack]
  right_inv := fun z=>by
    change packCLM n ((splitCLM n z).1,(splitCLM n z).2)=z
    rw [packCLM_apply,pack_split]
  map_add' := (packCLM n).map_add
  map_smul' := (packCLM n).map_smul
  continuous_toFun := (packCLM n).continuous
  continuous_invFun := (splitCLM n).continuous

#print axioms tapeIso
end
end ColdStartV13.VisitStackTapeIso
