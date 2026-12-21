import ColdStartV13.VisitStackScaledExtension
import ColdStartV13.VisitStackActualAncestralLip

namespace ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackScaledExtension
open ColdStartV13.VisitStackDisplacement
open scoped NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Prefix chart data in the original chronological order. Every
subsequent block acts in its own pair and takes the accumulated
observed center from the already observed prefix. -/
inductive Program (E : Type*) : ℕ→Type _
  | root (a : ℝ) (f : E×E→E) : Program E 0
  | block {n : ℕ} (s : Program E n) (a b : ℝ) (f : E×(E×E)→E×E) : Program E (n+1)

def center : {n : ℕ}→Program E n→Tape E n→E
  | _, .root a _ => fun z=>z.1+a • z.2
  | _, .block s a b _ => nextCenter (center s) a b

def chart : {n : ℕ}→Program E n→Tape E n→Tape E n
  | _, .root _ f => fun z=>(z.1,f z)
  | _, .block s _ _ f => scaledExtend (chart s) (center s) f

def weightsOk : {n : ℕ}→Program E n→Prop
  | _, .root a _ => |a|≤1
  | _, .block s a b _ => weightsOk s ∧ |a|≤1 ∧ |b|≤1

def smallBlocks (B : NNReal) : {n : ℕ}→Program E n→Prop
  | _, .root _ f => LipschitzWith B (fun z=>f z-z.2)
  | _, .block s _ _ f => smallBlocks B s ∧ LipschitzWith B (fun z=>f z-z.2)

private theorem lip_scaled {S : Type*} [PseudoMetricSpace S]
    {L : NNReal} {f : S→E} (h : LipschitzWith L f) {a : ℝ} (ha : |a|≤1) :
    LipschitzWith L (fun z=>a • f z) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) ha).trans ?_
  rw [←dist_eq_norm]
  exact h.dist_le_mul x y

theorem center_affine_price {n : ℕ} (s : Program E n) (h : weightsOk s) :
    LipschitzWith (2+2*(n:NNReal)) (center s) := by
  induction s with
  | root a f =>
    change LipschitzWith (2+2*((0:ℕ):NNReal)) (fun z : E×E=>z.1+a • z.2)
    simpa only [Nat.cast_zero,mul_zero,add_zero,one_add_one_eq_two] using
      (LipschitzWith.prod_fst (α:=E) (β:=E)).add
        (lip_scaled (LipschitzWith.prod_snd (α:=E) (β:=E)) h)
  | @block n s a b f ih =>
    obtain ⟨hs,ha,hb⟩ := h
    have hS := (ih hs).comp (LipschitzWith.prod_fst (α:=Tape E n) (β:=E×E))
    have hP := LipschitzWith.prod_snd (α:=Tape E n) (β:=E×E)
    have ha' := lip_scaled ((LipschitzWith.prod_fst (α:=E) (β:=E)).comp hP) ha
    have hb' := lip_scaled ((LipschitzWith.prod_snd (α:=E) (β:=E)).comp hP) hb
    have hsum := (hS.add ha').add hb'
    simp only [mul_one] at hsum
    have he : (2+2*(n:NNReal))+1+1=2+2*((n+1:ℕ):NNReal) := by push_cast; ring
    rw [he] at hsum
    exact hsum

/-- This is a genuinely common global bound for every prefix up to
a specified depth. Building the native stack does not consume depth
by multiplying independently estimated full chart constants. -/
theorem uniform_prefix {n N : ℕ} (s : Program E n) (hn : n≤N) {B T : NNReal}
    (hW : weightsOk s) (hB : smallBlocks B s)
    (hT : T≤1) (hTB : B≤T) (hCap : B*(2*(2+2*(N:NNReal)))≤T) :
    LipschitzWith T (displacement (chart s)) := by
  induction s with
  | root a f =>
    have he : displacement (chart (.root a f))=(fun z : E×E=>(0,f z-z.2)) := by
      funext z
      exact Prod.ext (sub_self z.1) rfl
    rw [he]
    apply ((LipschitzWith.const (0:E)).prodMk hB).weaken
    simpa only [max_eq_right (show 0≤B from zero_le)] using hTB
  | @block n s a b f ih =>
    obtain ⟨hWs,_,_⟩ := hW
    obtain ⟨hBs,hBf⟩ := hB
    have he := ih (by omega) hWs hBs
    have hc := center_affine_price s hWs
    have hcast : (n:NNReal)≤(N:NNReal) := by exact_mod_cast (show n≤N by omega)
    have h₂ : 1≤2+2*(n:NNReal) := by
      exact (by norm_num : (1:NNReal)≤2).trans (le_add_of_nonneg_right zero_le)
    change LipschitzWith T (displacement (scaledExtend (chart s) (center s) f))
    apply append_common _ _ _ he hc hBf hT h₂ le_rfl
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hcast zero_le))
        zero_le) zero_le).trans hCap

#print axioms uniform_prefix
end
end ColdStartV13.VisitStackScaledPath
