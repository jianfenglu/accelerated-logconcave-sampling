import ColdStartV13.VisitJetPolyPrice
namespace ColdStartV13.VisitFamilyPoly
open ColdStartV13.VisitJetPolyPrice ColdStartV13.VisitNativePairAdjoints ColdStartV13.VisitTranslatedPolyIntegral
noncomputable section
variable {I E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
/-- One scalar polynomial bound, independent of the parameter. The index can
be the subtype of any closed or open parameter interval. -/
def Family (f : I→E→F) : Prop := ∃ h : E→ℝ, Poly h ∧ ∀ i x, ‖f i x‖ ≤ h x
namespace Family
theorem fixed {f : E→F} (h : Grows f) : Family (fun (_ : I) x=>f x) :=
  ⟨fun x=>‖f x‖,h,fun _ _=>le_rfl⟩
theorem param {f : I→F} {C : ℝ} (hC : 0≤C) (h : ∀ i, ‖f i‖≤C) : Family (fun i (_ : E)=>f i) :=
  ⟨fun _=>C,⟨C,hC,0,fun _=>by simp [Real.norm_of_nonneg hC]⟩,fun i _=>h i⟩
theorem one : Family (fun (_ : I) (_ : E)=>(1:ℝ)) := param (C:=1) zero_le_one (by simp)
theorem add {f g : I→E→F} (hf : Family f) (hg : Family g) : Family (fun i x=>f i x+g i x) := by
  obtain ⟨a,ha,ha'⟩ := hf; obtain ⟨b,hb,hb'⟩ := hg
  exact ⟨_,poly_add ha hb,fun i x=>(norm_add_le _ _).trans (add_le_add (ha' i x) (hb' i x))⟩
theorem norm {f : I→E→F} (hf : Family f) : Family (fun i x=>‖f i x‖) := by
  obtain ⟨a,ha,ha'⟩ := hf; exact ⟨a,ha,fun i x=>by simpa using ha' i x⟩
theorem mul {f g : I→E→ℝ} (hf : Family f) (hg : Family g) : Family (fun i x=>f i x*g i x) := by
  obtain ⟨a,ha,ha'⟩ := hf; obtain ⟨b,hb,hb'⟩ := hg
  exact ⟨_,ha.mul hb,fun i x=>by rw [norm_mul]; exact mul_le_mul (ha' i x) (hb' i x) (norm_nonneg _) ((norm_nonneg _).trans (ha' i x))⟩
theorem pow {f : I→E→ℝ} (h : Family f) (n : ℕ) : Family (fun i x=>f i x^n) := by
  induction n with
  | zero => simpa using (one (I:=I) (E:=E))
  | succ n H => simpa only [pow_succ] using H.mul h
theorem id : Family (fun (_ : I) (x : E)=>x) :=
  fixed ⟨1,zero_le_one,1,fun x=>by simp⟩
theorem comp {f : I→E→F} (hf : Family f) {g : F→G} (hg : Grows g) :
    Family (fun i x=>g (f i x)) := by
  obtain ⟨C,hC,k,h⟩ := hg
  have hK : Family (fun (_ : I) (_ : E)=>C) := param hC (fun _=>by simp [Real.norm_of_nonneg hC])
  obtain ⟨a,ha,ha'⟩ := hK.mul ((one.add hf.norm).pow k)
  refine ⟨a,ha,fun i x=>?_⟩
  have hh : ‖g (f i x)‖ ≤ C*(1+‖f i x‖)^k := by simpa using h (f i x)
  exact hh.trans ((le_abs_self _).trans (ha' i x))
theorem apply [NormedSpace ℝ F] [NormedSpace ℝ G] {f : I→E→F→L[ℝ]G} {g : I→E→F}
    (hf : Family f) (hg : Family g) : Family (fun i x=>f i x (g i x)) := by
  obtain ⟨a,ha,ha'⟩ := hf; obtain ⟨b,hb,hb'⟩ := hg
  exact ⟨_,ha.mul hb,fun i x=>(ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (ha' i x) (hb' i x) (norm_nonneg _) ((norm_nonneg _).trans (ha' i x)))⟩
theorem bound {f : I→E→F} (h : Family f) : ∃ C ≥ (0:ℝ), ∃ n : ℕ, ∀ i x, ‖f i x‖ ≤ C*(1+‖x‖)^n := by
  obtain ⟨_,⟨C,hC,n,H⟩,h⟩:=h
  exact ⟨C,hC,n,fun i x=>(h i x).trans ((le_abs_self _).trans (H x))⟩
end Family
end
end ColdStartV13.VisitFamilyPoly
#print axioms ColdStartV13.VisitFamilyPoly.Family.comp
