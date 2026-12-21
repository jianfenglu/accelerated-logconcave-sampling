import ColdStartV13.VisitEulerianFluxCancellation
namespace ColdStartV13.VisitEulerianDensityPair
open Set Filter MeasureTheory
open scoped Topology
open ColdStartV13.VisitNativePairAdjoints ColdStartV13.VisitChartDivergence
open ColdStartV13.RelativeDeBruijn ColdStartV13.VisitNativeDensityIBP
open ColdStartV13.VisitTranslatedPolyIntegral ColdStartV13.ExponentialSquareMoment
open ColdStartV13.VisitAggregateAdjoint ColdStartV13.VisitEulerianFluxCancellation
noncomputable section
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxHeartbeats 650000
def slice (T : ℝ×E→ℝ) (t : ℝ) (x : E) := T (t,x)
def tangent (t : ℝ) (x w : E) (s : ℝ) := x+(s-t) • w

theorem split_tangent (T : ℝ×E→ℝ) (t : ℝ) (x w : E) (M : ℝ)
    (hT : DifferentiableAt ℝ T (t,x)) (hM : HasDerivAt (fun s=>T (s,tangent t x w s)) M t) :
    HasDerivAt (fun s=>T (s,x)) (M-fderiv ℝ (slice T t) x w) t := by
  let l := fderiv ℝ T (t,x)
  have hy : HasDerivAt (tangent t x w) w t := by
    change HasDerivAt (fun s => x+(s-t) • w) w t
    simpa using (((hasDerivAt_id t).sub_const t).smul_const w).const_add x
  have hh : HasFDerivAt T l (t,tangent t x w t) := by simpa [tangent] using hT.hasFDerivAt
  have h := hh.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hy)
  have ha : l (1,w) = M := h.unique hM
  have hs : l (0,w) = fderiv ℝ (slice T t) x w :=
    (congrArg (fun A : E→L[ℝ]ℝ => A w) ((hT.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv)).symm
  have ht : HasDerivAt (fun s=>T (s,x)) (l (1,0)) t := HasFDerivAt.comp_hasDerivAt
    (l:=T) (f:=fun s : ℝ => (s,x)) t hT.hasFDerivAt ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  rw [show ((1:ℝ),w)=(1,0)+(0,w) from by simp,map_add,hs] at ha
  exact ht.congr_deriv (by linarith)

theorem weighted (p T : ℝ×E→ℝ) (t : ℝ) (x : E) (W : E→E) (M : ℝ)
    (hp : DifferentiableAt ℝ p (t,x)) (hT : DifferentiableAt ℝ T (t,x)) (hpos : 0<p (t,x))
    (hP : HasDerivAt (fun s=>Real.log (p (s,x)))
      (-div W x - fderiv ℝ (Real.log ∘ slice p t) x (W x)) t)
    (hM : HasDerivAt (fun s=>T (s,tangent t x (W x) s)) M t) :
    HasDerivAt (fun s=>p (s,x)*T (s,x)) (p (t,x)*(M-conv (slice p t) (slice T t) W x)) t := by
  let l := fderiv ℝ p (t,x) (1,0)
  have hρ : HasDerivAt (fun s=>p (s,x)) l t := HasFDerivAt.comp_hasDerivAt
    (l:=p) (f:=fun s : ℝ => (s,x)) t hp.hasFDerivAt ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have ha := (hρ.log hpos.ne').unique hP
  have hv : l = (-div W x - fderiv ℝ (Real.log ∘ slice p t) x (W x))*p (t,x) := (div_eq_iff hpos.ne').mp ha
  have h := hρ.mul (split_tangent T t x (W x) M hT hM)
  apply h.congr_deriv
  rw [hv]; unfold conv slice; ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype I]

/-- Eulerian expectation derivative. Only an instantaneous tangent is
required; the sample generating path need not be the score transport
flow. Local domination is phrased as a polynomial price against one
fixed density with finite Gaussian moment, not a pre-assumed integral
identity or compact support of either density or test. -/
theorem expectation (m : Measure E) [m.IsAddHaarMeasure] (p T : ℝ×E→ℝ) (W : ℝ→E→E) (M : ℝ→E→ℝ)
    (t : ℝ) (D : Set ℝ) (hD : D ∈ 𝓝 t) (b : Module.Basis I ℝ E)
    (hp : ∀ s∈D, ∀ x,DifferentiableAt ℝ p (s,x)) (hT : ∀ s∈D, ∀ x,DifferentiableAt ℝ T (s,x))
    (hpos : ∀ s∈D, ∀ x,0<p (s,x)) (hp1 : ContDiff ℝ 1 (slice p t)) (hT1 : ContDiff ℝ 1 (slice T t))
    (hW : ContDiff ℝ 1 (W t))
    (hPDE : ∀ s∈D, ∀ x,HasDerivAt (fun r=>Real.log (p (r,x)))
      (-div (W s) x - fderiv ℝ (Real.log ∘ slice p s) x (W s x)) s)
    (hMat : ∀ s∈D, ∀ x,HasDerivAt (fun r=>T (r,tangent s x (W s x) r)) (M s x) s)
    [IsFiniteMeasure (densityLaw m (slice p t))] (hm : HasMoment (densityLaw m (slice p t)))
    (hP : ∀ i,Poly (dir (Real.log ∘ slice p t) (b i))) (hF : Poly (slice T t))
    (hDF : ∀ i,Poly (dir (slice T t) (b i))) (hF0 : ∀ i,Poly (coord b (W t) i))
    (hF1 : ∀ i,Poly (dir (coord b (W t) i) (b i)))
    (hM : Integrable (M t) (densityLaw m (slice p t)))
    (g : E→ℝ) (hg : Continuous g) (hgp : ∀ x,0≤g x)
    [IsFiniteMeasure (densityLaw m g)] (hmg : HasMoment (densityLaw m g))
    (C : ℝ) (hC : 0≤C) (k : ℕ)
    (hBound : ∀ s∈D, ∀ x, ‖p (s,x)*(M s x-conv (slice p s) (slice T s) (W s) x)‖ ≤ g x*(C*(1+‖x‖)^k))
    (hDM : AEStronglyMeasurable (fun x=>p (t,x)*(M t x-conv (slice p t) (slice T t) (W t) x)) m) :
    HasDerivAt (fun s=>∫ x,T (s,x) ∂densityLaw m (slice p s))
      (∫ x,M t x ∂densityLaw m (slice p t)) t := by
  let μ := densityLaw m (slice p t)
  let F := fun (s : ℝ) (x : E) => p (s,x)*T (s,x)
  let F' := fun (s : ℝ) (x : E) => p (s,x)*(M s x-conv (slice p s) (slice T s) (W s) x)
  have hc (Q : ℝ×E→ℝ) (h : ∀ s∈D,∀ x,DifferentiableAt ℝ Q (s,x)) (s) (hs : s∈D) :
      Continuous (slice Q s) := continuous_iff_continuousAt.mpr (fun x =>
    ((h s hs x).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)))
  have ht := mem_of_mem_nhds hD
  have hNear : ∀ᶠ s in 𝓝 t, s∈D := hD
  have hFint := (density_integrable m (slice p t) (slice T t) (hc p hp t ht).measurable
    (fun x=>(hpos t ht x).le)).mp (poly_int hm hF hT1.continuous)
  let B := fun x : E => C*(1+‖x‖)^k
  have hB : Poly B := ⟨C,hC,k,fun x => by change ‖C*(1+‖x‖)^k‖≤_; rw [Real.norm_of_nonneg (by positivity)]⟩
  have hBi := (density_integrable m g B hg.measurable hgp).mp
    (poly_int hmg hB (continuous_const.mul ((continuous_const.add continuous_norm).pow k)))
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=m) (F:=F) (F':=F') hD
    (hNear.mono (fun s hs=>( (hc p hp s hs).mul (hc T hT s hs)).aestronglyMeasurable)) hFint hDM
    (ae_of_all _ (fun x s hs=>hBound s hs x)) hBi
    (ae_of_all _ (fun x s hs=>weighted p T s x (W s) (M s x) (hp s hs x) (hT s hs x) (hpos s hs x)
      (hPDE s hs x) (hMat s hs x)))
  have hnow := hd.2.congr_of_eventuallyEq (hNear.mono (fun s hs=>
    integral_density m (slice p s) (slice T s) (hc p hp s hs).measurable (fun x=>(hpos s hs x).le)))
  apply hnow.congr_deriv
  obtain ⟨hCI,hCZ⟩ := cancel m (slice p t) (slice T t) (W t) b hp1 (hpos t ht) hT1 hW hm hP hF hDF hF0 hF1
  have he := integral_density m (slice p t) (fun x=>M t x - conv (slice p t) (slice T t) (W t) x)
    (hc p hp t ht).measurable (fun x=>(hpos t ht x).le)
  change (∫ x,slice p t x*(M t x-conv (slice p t) (slice T t) (W t) x) ∂m)=_
  rw [← he,integral_sub hM hCI,hCZ,sub_zero]
end
end ColdStartV13.VisitEulerianDensityPair
#print axioms ColdStartV13.VisitEulerianDensityPair.expectation
