import ColdStartV13.VisitInitialTrueMarkPrices
namespace ColdStartV13.VisitInitialArrayMarkPrices
open Set
open ColdStartV13.GaussianSobolev ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitInitialTrueMarkPrices ColdStartV13.VisitFreshPhysicalSplit
open ColdStartV13.VisitLiteralTimeVelocity ColdStartV13.VisitFullArrayChart ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTimeChartJacobi
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.Precision ColdStartV13.GibbsCurvature ColdStartV13.VisitArrayConditioning
open scoped ContDiff BigOperators
noncomputable section
set_option maxHeartbeats 650000
def proj {d n : ℕ} (R : Space d→L[ℝ]ArraySpace n d) : State d n→L[ℝ](Space d×Space d) :=
  (ContinuousLinearMap.fst ℝ _ _).prod (R.adjoint.comp (ContinuousLinearMap.snd ℝ _ _))
def inj {d n : ℕ} (R : Space d→L[ℝ]ArraySpace n d) : Space d→L[ℝ]State d n :=
  (ContinuousLinearMap.inr ℝ _ _).comp R
def mark {p d n : ℕ} {q L : ℝ} (F : Frame p q L (Space d)) (hp : 1≤p)
    (R : Space d→L[ℝ]ArraySpace n d) (t : ℝ) (b : Bool) :=
  (inj R) ∘ ((term F hp t b) ∘ proj R)
theorem chart_displacement {p d n : ℕ} {q L : ℝ} (F : Frame p q L (Space d)) (hp : 1≤p)
    (R : Space d→L[ℝ]ArraySpace n d) (t : ℝ) (z : State d n) :
    chartT F hp R (t,z)=z+mark F hp R t false z := by
  apply Prod.ext
  · change z.1=z.1+0; simp
  · change z.2+R ((R.adjoint z.2 - _)-R.adjoint z.2)=z.2+R (-_)
    congr 2; abel
theorem chart_speed {p d n : ℕ} {q L : ℝ} (F : Frame p q L (Space d)) (hp : 1≤p)
    (R : Space d→L[ℝ]ArraySpace n d) (hF : ∀ j, ContDiff ℝ 3 (F.force (rootRadius p j))) (t : ℝ) (z : State d n) :
    vel (chartT F hp R) t z=mark F hp R t true z := by
  rw [chart_velocity F hp hF R t z]
  change (0,-R _)=((0:Space d),R (-_)); rw [map_neg]; rfl

/-- Explicit gain-independent uniform source-coordinate derivative prices for
the physical array displacement and its actual instantaneous time speed. -/
theorem uniform {A K s d n : ℕ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : Space d→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x,U x₀≤U x) (R : Space d→L[ℝ]ArraySpace n d)
    (t : ℝ) (ht : t∈Icc (0:ℝ) (1/2)) (b : Bool) (j : ℕ) (hj : 0<j) (hj3 : j≤3) (z : State d n) :
    let F := posteriorFrame hA hK hdy hCut hk hsc hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    let C := 14680064*(q A K)⁻¹^5*a A K
    ContDiff ℝ ω (mark F hp R t b) ∧
    ‖iteratedFDeriv ℝ j (mark F hp R t b) z‖≤‖inj R‖*((j.factorial:ℝ)*C*2^j*‖proj R‖^j) := by
  intro F hp C
  let g := term F hp t b
  have H := uniform_marks hA hK hdy hCut hk hU hsc hLip x₀ hmode t ht b j hj hj3 (proj R z)
  have hg : ContDiff ℝ ω g := H.1
  have hpre := hg.comp (proj R).contDiff
  refine ⟨(inj R).contDiff.comp hpre,?_⟩
  have hy := (inj R).norm_iteratedFDeriv_comp_left (n:=j) (x:=z) hpre.contDiffAt (by simp)
  apply hy.trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [(proj R).iteratedFDeriv_comp_right hg z (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right H.2 (by positivity)
end
end ColdStartV13.VisitInitialArrayMarkPrices
#print axioms ColdStartV13.VisitInitialArrayMarkPrices.chart_displacement
#print axioms ColdStartV13.VisitInitialArrayMarkPrices.uniform
