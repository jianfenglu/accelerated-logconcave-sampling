import ColdStartV13.VisitActualPositionSourceLaw
namespace ColdStartV13.VisitTraceExtension
noncomputable section
variable {S T : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
def replace (P : S→L[ℝ]T) (I : T→L[ℝ]S) (f : T→T) (z : S) := z + I (f (P z)-P z)
theorem read_replace (P : S→L[ℝ]T) (I : T→L[ℝ]S) (h : P.comp I = ContinuousLinearMap.id ℝ T)
    (f : T→T) (z : S) : P (replace P I f z) = f (P z) := by
  have h' (w : T) : P (I w) = w := DFunLike.congr_fun h w
  simp [replace,h']
theorem untouched_replace (P : S→L[ℝ]T) (I : T→L[ℝ]S) (f : T→T) (z : S)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (L : S→L[ℝ]X) (h : L.comp I = 0) :
    L (replace P I f z) = L z := by
  have h' (y : T) : L (I y) = 0 := DFunLike.congr_fun h y
  simp [replace,h']
theorem replace_inverse (P : S→L[ℝ]T) (I : T→L[ℝ]S) (h : P.comp I = ContinuousLinearMap.id ℝ T)
    (f g : T→T) (hi : Function.LeftInverse g f) (z : S) : replace P I g (replace P I f z) = z := by
  change z + I (f (P z)-P z) + I (g (P (replace P I f z))-P (replace P I f z)) = _
  rw [read_replace P I h,hi]
  simp only [map_sub]; abel
def parallelChart (P : S→L[ℝ]T) (I : T→L[ℝ]S) (h : P.comp I = ContinuousLinearMap.id ℝ T)
    (e : T≃T) : S≃S where
  toFun := replace P I e
  invFun := replace P I e.symm
  left_inv := replace_inverse P I h _ _ e.left_inv
  right_inv := replace_inverse P I h _ _ e.right_inv
theorem replace_jets (P : S→L[ℝ]T) (I : T→L[ℝ]S) (f : T→T) (hf : ContDiff ℝ 3 f) :
    ContDiff ℝ 3 (replace P I f) := contDiff_id.add (I.contDiff.comp ((hf.comp P.contDiff).sub P.contDiff))
theorem parallelChart_jets (P : S→L[ℝ]T) (I : T→L[ℝ]S) (h : P.comp I = ContinuousLinearMap.id ℝ T)
    (e : T≃T) (he : ContDiff ℝ 3 e) (hi : ContDiff ℝ 3 e.symm) :
    ContDiff ℝ 3 (parallelChart P I h e) ∧ ContDiff ℝ 3 (parallelChart P I h e).symm :=
  ⟨replace_jets _ _ _ he,replace_jets _ _ _ hi⟩
end
end ColdStartV13.VisitTraceExtension
#print axioms ColdStartV13.VisitTraceExtension.parallelChart_jets