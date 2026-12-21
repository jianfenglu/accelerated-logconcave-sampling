import ColdStartV13.VisitHeatJointLogTransport
import ColdStartV13.FisherHeatTime
namespace ColdStartV13.VisitTimeHeatScorePrice
open Set Filter MeasureTheory
open scoped Topology
open ColdStartV13.RelativeDeBruijn ColdStartV13.HeatMixedJets ColdStartV13.FisherHeatPointwise
open ColdStartV13.FisherHeatTime ColdStartV13.HeatTail ColdStartV13.VisitHeatJointLogTransport
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
set_option maxHeartbeats 650000
def sc (P : Measure E) (u : ℝ) (x : E) := fderiv ℝ (logDensity P u) x
def rate (P : Measure E) (u : ℝ) (x : E) := deriv (fun r=>sc P r x) u
theorem diff (P : Measure E) [IsProbabilityMeasure P] (u : ℝ) (hu : 0<u) (x : E) :
    DifferentiableAt ℝ (fun w : ℝ×E=>sc P w.1 w.2) (u,x) := by
  let G := fun w : ℝ×E=>logDensity P w.1 w.2
  let R := ContinuousLinearMap.inr ℝ ℝ E
  have hd := ((log_joint P 2 (u,x) hu).fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have hd' : DifferentiableAt ℝ (fun w=>(fderiv ℝ G w).comp R) (u,x) := hd.clm_comp (differentiableAt_const R)
  apply hd'.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst (Ioi_mem_nhds hu)] with w hw
  have hg : DifferentiableAt ℝ G w := (log_joint P 1 w hw).differentiableAt (by norm_num)
  have hr : HasFDerivAt (fun y : E=>(w.1,y)) R w.2 := hasFDerivAt_prodMk_right _ _
  exact (hg.hasFDerivAt.comp w.2 (g:=G) hr).fderiv

theorem rate_apply (P : Measure E) [IsProbabilityMeasure P] {u : ℝ} (hu : 0<u) (x e : E) :
    rate P u x e=scoreTangent P u x e := by
  have hd := (diff P u hu x).comp u (f:=fun s=>(s,x)) (g:=fun w : ℝ×E=>sc P w.1 w.2)
    (differentiableAt_id.prodMk (differentiableAt_const x))
  have h : HasDerivAt (fun r=>sc P r x) (rate P u x) u := hd.hasDerivAt
  have h' := h.clm_apply (hasDerivAt_const u e)
  have hh := log_density_directional_time_hasDerivAt P hu x e
  simpa only [scoreTangent,map_zero,add_zero] using h'.unique hh

/-- Cubic variance-derivative price on the entire compact positive window,
in operator norm and therefore for arbitrary jointly varying directions. -/
theorem window (P : Measure E) [IsProbabilityMeasure P] {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    ∃ K≥(0:ℝ),∀ u∈Icc a b,∀ x,‖rate P u x‖≤K*(1+‖x‖)^3 := by
  classical
  let e := Module.finBasis ℝ E
  choose C hC hs using (fun i=>scoreTangent_window P ha hab (e i))
  let K := ∑ i,‖(e.coord i).toContinuousLinearMap‖*C i
  have hK : 0≤K := Finset.sum_nonneg (fun i _=>mul_nonneg (norm_nonneg _) (hC i))
  refine ⟨K,hK,?_⟩
  intro u hu x
  have hPrice (i) : ‖rate P u x (e i)‖ ≤ C i*(1+‖x‖)^3 := by
    rw [rate_apply P (ha.trans_le hu.1)]; exact hs i u hu x
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have hE : rate P u x z = ∑ i,(e.repr z i) • (rate P u x (e i)) := by
    conv_lhs => rw [← e.sum_repr z]
    simp only [map_sum,map_smul]
  rw [hE]
  calc
    _ ≤ ∑ i,‖(e.repr z i) • (rate P u x (e i))‖ := norm_sum_le _ _
    _ ≤ ∑ i,(‖(e.coord i).toContinuousLinearMap‖*‖z‖)*(C i*(1+‖x‖)^3) := by
      apply Finset.sum_le_sum; intro i _
      rw [norm_smul]
      exact mul_le_mul ((e.coord i).toContinuousLinearMap.le_opNorm z) (hPrice i) (norm_nonneg _) (by positivity)
    _ = K*(1+‖x‖)^3*‖z‖ := by
      dsimp only [K]
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _; ring
end
end ColdStartV13.VisitTimeHeatScorePrice
#print axioms ColdStartV13.VisitTimeHeatScorePrice.window
