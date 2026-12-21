import ColdStartV13.VisitRelativePairAdjoint
import ColdStartV13.VisitUniformFamilyLift
namespace ColdStartV13.VisitRelativePairUniform
open ColdStartV13.VisitFamilyPoly ColdStartV13.VisitNativePairAdjoints ColdStartV13.VisitJointPairAdjoint
open ColdStartV13.VisitRelativePairAdjoint ColdStartV13.VisitChartDivergence
noncomputable section
set_option maxHeartbeats 800000
variable {I K E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
omit [NormedSpace ℝ E] in
theorem reindex {f : I→E→F} (h : Family f) (k : K→I) : Family (fun i=>f (k i)) := by
  obtain ⟨g,hg,hg'⟩ := h; exact ⟨g,hg,fun i=>hg' _⟩
omit [NormedSpace ℝ E] in
theorem neg {f : I→E→F} (h : Family f) : Family (fun i x=>-f i x) := by
  obtain ⟨g,hg,hg'⟩ := h; exact ⟨g,hg,fun i x=>by simpa only [norm_neg] using hg' i x⟩
structure Fields (p q L : I→E→ℝ) (B V : I→E→E) : Prop where
  score : Family (fun i=>fderiv ℝ (L i))
  absScore : Family (fun i=>fderiv ℝ (Real.log ∘ p i))
  hess : Family (fun i=>fderiv ℝ (fderiv ℝ (Real.log ∘ q i)))
  relVel : Family V
  dB : Family (fun i=>fderiv ℝ (B i))
  dV : Family (fun i=>fderiv ℝ (V i))
  dDiv : Family (fun i=>fderiv ℝ (div (V i)))
theorem Fields.re {p q L : I→E→ℝ} {B V : I→E→E} (h : Fields p q L B V) (f : K→I) :
    Fields (p ∘ f) (q ∘ f) (L ∘ f) (B ∘ f) (V ∘ f) :=
  ⟨reindex h.score _,reindex h.absScore _,reindex h.hess _,reindex h.relVel _,reindex h.dB _,reindex h.dV _,reindex h.dDiv _⟩
theorem product {p q L : I→E→ℝ} {B V : I→E→E} (h : Fields p q L B V)
    (u du v dv : I→E) (hu : Family (fun i (_ : E)=>u i)) (hdu : Family (fun i (_ : E)=>du i))
    (hv : Family (fun i (_ : E)=>v i)) (hdv : Family (fun i (_ : E)=>dv i)) :
    Family (fun i x=>dir (L i) (u i) x * dir (L i) (v i) x) ∧
      Family (fun i=>pre (p i) (q i) (L i) (B i) (V i) (u i) (du i) (v i) (dv i)) := by
  have hU := h.score.apply hu; have hV := h.score.apply hv
  have hH (a : I→E) (ha : Family (fun i (_ : E)=>a i)) :=
    neg ((h.hess.apply ha).apply h.relVel)
  have hR (a : I→E) (ha : Family (fun i (_ : E)=>a i)) :=
    (neg (h.dDiv.apply ha)).sub (h.absScore.apply (h.dV.apply ha))
  have hP := (((((h.score.apply hdu).mul hV).add (hU.mul (h.score.apply hdv))).add (hV.mul (hH u hu))).add (hU.mul (hH v hv)))
  have hExtra := (hV.mul (h.score.apply (h.dB.apply hu))).add (hU.mul (h.score.apply (h.dB.apply hv)))
  exact ⟨hU.mul hV,((hP.add (hV.mul (hR u hu))).add (hU.mul (hR v hv))).sub hExtra⟩
end
end ColdStartV13.VisitRelativePairUniform
#print axioms ColdStartV13.VisitRelativePairUniform.product
