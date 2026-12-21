import ColdStartV13.VisitTimeChartJacobi
import ColdStartV13.VisitActualMovingInitialScore
import ColdStartV13.VisitNativeAncestralDensity
namespace ColdStartV13.VisitLiteralTimeVelocity
open Set Filter MeasureTheory
open scoped Topology
open ColdStartV13.VisitTimeChartJacobi ColdStartV13.VisitChartDivergence
open ColdStartV13.VisitRootMomentumInverse ColdStartV13.VisitFullArrayChart
open ColdStartV13.Quadrature ColdStartV13.QuadratureFit ColdStartV13.VisitController
open ColdStartV13.QuadratureError ColdStartV13.QuadratureFitTransfer
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree ColdStartV13.VisitGrid
noncomputable section
set_option maxHeartbeats 600000

def cardPoly (p : ℕ) (hp : 1≤p) (j : Clock p) : Polynomial ℝ :=
  let i : Grid (gridN p) := ⟨j.val, by rw [order_gridN p hp]; exact j.isLt⟩
  weightedFit (gridN p) (2^p) (Pi.single i 1)

theorem physical_weight (p : ℕ) (hp : 1≤p) (j : Clock p) (t : ℝ) :
    HasDerivAt (fun s => primitiveWeight p hp (2*s) j) ((cardPoly p hp j).eval (2*t)) t := by
  let P := cardPoly p hp j
  have hP : Continuous (fun u : ℝ => P.eval u) := P.continuous
  have hI : HasDerivAt (fun v : ℝ => ∫ x in (0:ℝ)..v,P.eval x) (P.eval (2*t)) (2*t) :=
    intervalIntegral.integral_hasDerivAt_right (hP.intervalIntegrable _ _)
      hP.aestronglyMeasurable.stronglyMeasurableAtFilter hP.continuousAt
  have ht : HasDerivAt (fun s : ℝ => 2*s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
  have h := (hI.comp t ht).const_mul (1/2:ℝ)
  convert h using 1
  · rfl
  · ring

def fitted {p d : ℕ} {q L : ℝ} (F : Frame p q L (Space d)) (hp : 1≤p) (t : ℝ) (x z : Space d) :=
  ∑ j, (cardPoly p hp j).eval (2*t) • F.force (rootRadius p j) (F.rootSolve x z j)

def chartT {p d n : ℕ} {q L : ℝ} (F : Frame p q L (Space d)) (hp : 1≤p)
    (R : Space d→L[ℝ]ArraySpace n d) (z : ℝ×State d n) : State d n :=
  replaceRow R (fun x a => initialMomentumAt F hp ((2*z.1,x),a)) z.2

theorem chart_smooth {p d n : ℕ} {q L : ℝ} (F : Frame p q L (Space d)) (hp : 1≤p)
    (hF : ∀ j, ContDiff ℝ 3 (F.force (rootRadius p j))) (R : Space d→L[ℝ]ArraySpace n d) :
    ContDiff ℝ 3 (chartT F hp R) := by
  have hR : ContDiff ℝ 3 (fun z : ℝ×State d n => R.adjoint z.2.2) := R.adjoint.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have hB := (initialMomentumAt_contDiff_three F hp hF).comp
    ((((contDiff_const (c:=(2:ℝ))).mul contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)).prodMk hR)
  exact (contDiff_fst.comp contDiff_snd).prodMk
    ((contDiff_snd.comp contDiff_snd).add (R.contDiff.comp (hB.sub hR)))

theorem chart_time {p d n : ℕ} {q L : ℝ} (F : Frame p q L (Space d)) (hp : 1≤p)
    (R : Space d→L[ℝ]ArraySpace n d) (t : ℝ) (z : State d n) :
    HasDerivAt (fun s=>chartT F hp R (s,z))
      (0,-R (fitted F hp t z.1 (R.adjoint z.2))) t := by
  let a := R.adjoint z.2
  let f := fun j => F.force (rootRadius p j) (F.rootSolve z.1 a j)
  have hS := HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => (physical_weight p hp j t).smul_const (f j))
  have hB := ((hS.const_sub a).sub_const a)
  have hR := R.hasFDerivAt.comp_hasDerivAt t hB
  have h := (hasDerivAt_const t z.1).prodMk (hR.const_add z.2)
  simpa only [chartT,replaceRow,initialMomentumAt,fitted,a,f,Function.comp_apply,map_neg] using h

theorem chart_velocity {p d n : ℕ} {q L : ℝ} (F : Frame p q L (Space d)) (hp : 1≤p)
    (hF : ∀ j, ContDiff ℝ 3 (F.force (rootRadius p j))) (R : Space d→L[ℝ]ArraySpace n d)
    (t : ℝ) (z : State d n) :
    vel (chartT F hp R) t z = (0,-R (fitted F hp t z.1 (R.adjoint z.2))) := by
  have h := ((chart_smooth F hp hF R).differentiable (by norm_num) (t,z)).hasFDerivAt.comp_hasDerivAt
    t ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
  exact h.unique (chart_time F hp R t z)
end
end ColdStartV13.VisitLiteralTimeVelocity
#print axioms ColdStartV13.VisitLiteralTimeVelocity.chart_velocity
