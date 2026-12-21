import ColdStartV13.VisitFamilyPoly
import ColdStartV13.VisitPricedObservedScore
namespace ColdStartV13.VisitFamilyPoly.Family
open ColdStartV13.VisitNativePairAdjoints ColdStartV13.VisitJetPolyPrice ColdStartV13.VisitTranslatedPolyIntegral
noncomputable section
variable {I X E F G : Type*} [NormedAddCommGroup X] [NormedAddCommGroup E]
  [NormedAddCommGroup F] [NormedAddCommGroup G]
theorem of_pow {f : I→E→F} (C : ℝ) (hC : 0≤C) (j : ℕ)
    (h : ∀ i x, ‖f i x‖ ≤ C*(1+‖x‖)^j) : Family f := by
  exact ⟨_,⟨C,hC,j,fun x=>by rw [Real.norm_of_nonneg (by positivity : 0≤C*(1+‖x‖)^j)]⟩,h⟩
theorem bounded {f : I→E→F} (C : ℝ) (hC : 0≤C) (h : ∀i x,‖f i x‖≤C) : Family f :=
  of_pow C hC 0 (by simpa using h)
theorem const (v : F) : Family (fun (_ : I) (_ : E)=>v) := bounded ‖v‖ (norm_nonneg _) (fun _ _=>le_rfl)
theorem sub {f g : I→E→F} (h : Family f) (k : Family g) : Family (fun i x=>f i x-g i x) := by
  obtain ⟨a,ha,hh⟩ := h
  obtain ⟨b,hb,hb'⟩ := k
  exact ⟨_,poly_add ha hb,fun i x=>(norm_sub_le _ _).trans (add_le_add (hh i x) (hb' i x))⟩
theorem pull {f : I→E→F} (hf : Family f) {g : I→X→E} (hg : Family g) : Family (fun i x=>f i (g i x)) := by
  obtain ⟨C,hC,k,h⟩ := hf.bound
  obtain ⟨a,ha,ha'⟩ := (const (I:=I) (E:=X) C).mul ((one.add hg.norm).pow k)
  exact ⟨a,ha,fun i x=>(h i (g i x)).trans ((le_abs_self _).trans (ha' i x))⟩
theorem compCLM [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    {a : I→X→F→L[ℝ]G} {b : I→X→E→L[ℝ]F} (ha : Family a) (hb : Family b) :
    Family (fun i x=>(a i x).comp (b i x)) := by
  obtain ⟨l,hl,hla⟩ := ha; obtain ⟨m,hm,hmb⟩ := hb
  exact ⟨_,hl.mul hm,fun i x=>((a i x).opNorm_comp_le (b i x)).trans
    (mul_le_mul (hla i x) (hmb i x) (norm_nonneg _) ((norm_nonneg _).trans (hla i x)))⟩
theorem each {f : I→E→F} (h : Family f) (i : I) : Grows (f i) := by
  obtain ⟨C,hC,k,H⟩ := h.bound
  exact ⟨C,hC,k,fun x=>by simpa using H i x⟩
end
end ColdStartV13.VisitFamilyPoly.Family
#print axioms ColdStartV13.VisitFamilyPoly.Family.pull
