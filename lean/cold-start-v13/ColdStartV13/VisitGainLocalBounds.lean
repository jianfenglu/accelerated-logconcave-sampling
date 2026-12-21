import ColdStartV13.VisitGainOperatorJet
import ColdStartV13.VisitNativeGainReadJet
namespace ColdStartV13.VisitGainLocalBounds
open Filter Set
open scoped Topology
open ColdStartV13.VisitGainOperatorJet ColdStartV13.VisitMovingGainScore ColdStartV13.VisitNativeGainReadJet
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem local_bounds (v : ℝ→E) (t : ℝ) (h : ContDiffAt ℝ 1 v t) :
    ∃ B≥(0:ℝ), ∀ᶠ s in 𝓝 t, HasDerivAt v (deriv v s) s ∧ ‖v s‖≤B ∧ ‖deriv v s‖≤B := by
  let B := 1+‖v t‖+‖deriv v t‖
  have hb : ‖v t‖<B := by dsimp [B]; linarith [norm_nonneg (deriv v t)]
  have hd : ‖deriv v t‖<B := by dsimp [B]; linarith [norm_nonneg (v t)]
  have hdc : ContinuousAt (deriv v) t :=
    (h.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  filter_upwards [h.eventually (by simp), h.continuousAt.norm (Iio_mem_nhds hb),
    hdc.norm (Iio_mem_nhds hd)] with s h1 h2 h3
  exact ⟨(h1.differentiableAt one_ne_zero).hasDerivAt,le_of_lt h2,le_of_lt h3⟩
theorem read_C1 {n d : ℕ} (b : ℝ→Fin n→ℝ) (t : ℝ) (hb : ∀ i,ContDiffAt ℝ 1 (fun s=>b s i) t) :
    ContDiffAt ℝ 1 (fun s=>readL (d:=d) (b s)) t := by
  rw [show (fun s=>readL (d:=d) (b s))=fun s=>readL (d:=d) 0+velCoeffs (b s) from funext (fun s=>read_split (b s))]
  exact contDiffAt_const.add ((velCoeffs (n:=n) (d:=d)).contDiff.contDiffAt.comp t (contDiffAt_pi.mpr hb))
end
end ColdStartV13.VisitGainLocalBounds
#print axioms ColdStartV13.VisitGainLocalBounds.local_bounds
#print axioms ColdStartV13.VisitGainLocalBounds.read_C1
