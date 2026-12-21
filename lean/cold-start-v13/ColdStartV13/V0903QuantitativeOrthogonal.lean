import ColdStartV13.VisitTerminalBPPaddedMomentum
import ColdStartV13.V0903QuantitativeRotation
import ColdStartV13.StandardAxiomAudit

/-! The literal spare/fresh rotation as an orthogonal equivalence of the
full padded momentum array, leaving every ordinary row fixed. -/
namespace ColdStartV13.V0903QuantitativeOrthogonal
open WithLp Real VisitTerminalBPPaddedMomentum VisitTerminalPaddedFrame
open VisitTerminalComplementLift (vec lift)
open V0903QuantitativeRotation
noncomputable section
variable {m d : ℕ}

def axis (a b : ℝ) (x : Option (Fin (m+1))→ℝ) : Option (Fin (m+1))→ℝ
  | none => b*x (some (Fin.last m))-a*x none
  | some i => if i=Fin.last m then a*x (some (Fin.last m))+b*x none else x (some i)

theorem invol (a b : ℝ) (e : a^2+b^2=1) (x : Option (Fin (m+1))→ℝ) (i) :
    axis a b (axis a b x) i=x i := by
  rcases i with _|j
  · simp only [axis,ite_true]
    linear_combination (x none)*e
  · by_cases hs:j=Fin.last m
    · subst j
      simp only [axis,ite_true]
      linear_combination (x (some (Fin.last m)))*e
    · simp only [axis,ite_eq_right hs]

theorem add (a b : ℝ) (x y : Option (Fin (m+1))→ℝ) (i) :
    axis a b (fun k=>x k+y k) i=axis a b x i+axis a b y i := by
  rcases i with _|j
  · dsimp only [axis];ring
  · by_cases h:j=Fin.last m
    · simp only [axis,ite_eq_left h];ring
    · simp only [axis,ite_eq_right h]

theorem smul (a b c : ℝ) (x : Option (Fin (m+1))→ℝ) (i) :
    axis a b (fun k=>c*x k) i=c*axis a b x i := by
  rcases i with _|j
  · dsimp only [axis];ring
  · by_cases h:j=Fin.last m
    · simp only [axis,ite_eq_left h];ring
    · simp only [axis,ite_eq_right h]

def op (a b : ℝ) (x : New m d) : New m d :=
  toLp 2 (fun ij=>axis a b (fun i=>x (i,ij.2)) ij.1)

def iso (a b : ℝ) (e : a^2+b^2=1) : New m d ≃ₗᵢ[ℝ] New m d where
  toLinearEquiv :=
    { toFun := op a b
      invFun := op a b
      left_inv := by intro x;apply PiLp.ext;intro ⟨i,j⟩;exact invol a b e (fun v=>x (v,j)) i
      right_inv := by intro x;apply PiLp.ext;intro ⟨i,j⟩;exact invol a b e (fun v=>x (v,j)) i
      map_add' := by
        intro x y;apply PiLp.ext;intro ⟨i,j⟩
        exact add a b (fun k=>x (k,j)) (fun k=>y (k,j)) i
      map_smul' := by
        intro c x;apply PiLp.ext;intro ⟨i,j⟩
        exact smul a b c (fun k=>x (k,j)) i }
  norm_map' := by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    have pair (j : Fin d) :
        (axis a b (fun i=>x (i,j)) none)^2+
          (axis a b (fun i=>x (i,j)) (some (Fin.last m)))^2=
          (x (none,j))^2+(x (some (Fin.last m),j))^2 := by
      simp only [axis,ite_true]
      linear_combination ((x (none,j))^2+(x (some (Fin.last m),j))^2)*e
    change ∑ i : Option (Fin (m+1))×Fin d,(axis a b (fun k=>x (k,i.2)) i.1)^2=_
    simp only [Fintype.sum_prod_type,Fintype.sum_option,Fin.sum_univ_castSucc]
    simp only [axis,Fin.castSucc_ne_last,ite_false,ite_true]
    have eq:=Finset.sum_congr (s₁:=(Finset.univ : Finset (Fin d))) rfl (fun j _=>pair j)
    simp only [Finset.sum_add_distrib,axis,ite_true] at eq
    linarith only [eq]

theorem column (a b : ℝ) (η : Fin m→ℝ) (σ : ℝ) (z : vec (Fin d)) :
    op a b (lift (upperColumn η σ) z)=lift (rotateColumn a b (upperColumn η σ)) z := by
  apply PiLp.ext
  intro ij
  rcases ij with ⟨i,j⟩
  let q:=upperColumn η σ
  have hsp : inner ℝ (sp m) q=q (some (Fin.last m)) := axread _ _
  have hgs : inner ℝ (gs m) q=q none := axread _ _
  change axis a b (fun k=>q k*z j) i=(rotateColumn a b q i)*z j
  simp only [rotateColumn,hsp,hgs,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  rcases i with _|i
  · simp [axis,sp,gs,ax];ring
  · by_cases hi:i=Fin.last m
    · subst i;simp [axis,sp,gs,ax];ring
    · simp [axis,sp,gs,ax,hi]

end
end ColdStartV13.V0903QuantitativeOrthogonal
#assert_standard_axioms ColdStartV13.V0903QuantitativeOrthogonal.iso
#assert_standard_axioms ColdStartV13.V0903QuantitativeOrthogonal.column
