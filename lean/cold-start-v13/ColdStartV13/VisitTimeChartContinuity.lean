import ColdStartV13.VisitTimeChartJacobi
import ColdStartV13.VisitMovingDensityScore
namespace ColdStartV13.VisitTimeChartContinuity
open Set Filter MeasureTheory
open scoped Topology
open ColdStartV13.VisitTimeChartJacobi ColdStartV13.VisitChartDivergence ColdStartV13.VisitChartContinuity
open ColdStartV13.VisitMovingDensityScore ColdStartV13.RelativeDeBruijn
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
set_option maxHeartbeats 600000

/-- Differential form of the change of variables for a time-dependent
diffeomorphism on an open time interval. The actual Eulerian velocity uses
the true time derivative of the chart, evaluated at the inverse image. -/
theorem moving_log_continuity (F : ℝ×E→E) (hF : ContDiff ℝ 2 F) (e : ℝ→E≃E)
    (D : Set ℝ) (hD : IsOpen D) (he : ∀ t∈D, ∀ x,e t x=F (t,x))
    (hi : ∀ t∈D,Differentiable ℝ (e t).symm) (p : E→ℝ) (hpos : ∀ z,0<p z)
    (t : ℝ) (ht : t∈D) (y : E)
    (hL : DifferentiableAt ℝ (fun z : ℝ×E => Real.log (obs (e z.1) p z.2)) (t,y)) :
    HasDerivAt (fun u => Real.log (obs (e u) p y))
      (-div (adv F (e t) t) y - fderiv ℝ (Real.log ∘ obs (e t) p) y (adv F (e t) t y)) t := by
  let x := (e t).symm y
  have hex : e t x = y := (e t).apply_symm_apply _
  have hFx : F (t,x) = y := (he t ht x).symm.trans hex
  have hFd := hF.differentiable (by norm_num)
  have hs (u : ℝ) (hu : u∈D) : Differentiable ℝ (e u) := by
    rw [show ⇑(e u) = fun z => F (u,z) from funext (he u hu)]
    exact hFd.comp ((contDiff_const.prodMk contDiff_id : ContDiff ℝ 1 (fun z : E => (u,z))).differentiable_one)
  let L := fun z : ℝ×E => Real.log (obs (e z.1) p z.2)
  let l := fderiv ℝ L (t,y)
  have hJac := (time_jacobi F hF t x (e t) (he t ht) (hi t ht)).const_sub (Real.log (p x))
  rw [hex] at hJac
  have hmat : HasDerivAt (fun s => L (s,F (s,x))) (-div (adv F (e t) t) y) t := by
    apply hJac.congr_of_eventuallyEq
    filter_upwards [hD.mem_nhds ht] with u hu
    have h := congrFun (log_pull (hs u hu) (hi u hu) p (fun z => (hpos z).ne')) x
    change Real.log (obs (e u) p (F (u,x))) = _
    rw [← he u hu x]
    change Real.log (obs (e u) p ((e u) x)) = Real.log (p x)-Real.log |(jac F u x).det|
    change Real.log (obs (e u) p ((e u) x)) = Real.log (p x)-Real.log |(fderiv ℝ (e u) x).det| at h
    rw [show fderiv ℝ (e u) x = jac F u x from (show ⇑(e u) = fun z => F (u,z) from funext (he u hu)) ▸ jac_slice hFd u x] at h
    exact h
  have hL' : HasFDerivAt L l (t,F (t,x)) := hFx ▸ hL.hasFDerivAt
  have hv : HasDerivAt (fun s => F (s,x)) (vel F t x) t :=
    (hFd (t,x)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have hchain := hL'.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hv)
  have hval : l (1,vel F t x) = -div (adv F (e t) t) y := hchain.unique hmat
  have hspace := (hL.hasFDerivAt.comp y (hasFDerivAt_prodMk_right t y)).fderiv
  have hpart : l (0,vel F t x) = fderiv ℝ (Real.log ∘ obs (e t) p) y (vel F t x) :=
    (congrArg (fun B : E→L[ℝ]ℝ => B (vel F t x)) hspace).symm
  have htime : HasDerivAt (fun s => L (s,y)) (l (1,0)) t :=
    HasFDerivAt.comp_hasDerivAt (l := L) (f := fun s : ℝ => (s,y)) t hL.hasFDerivAt ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
  rw [show ((1:ℝ),vel F t x) = (1,0)+(0,vel F t x) from by simp,map_add,hpart] at hval
  convert htime using 1
  change _ - fderiv ℝ (Real.log ∘ obs (e t) p) y (vel F t x) = l (1,0)
  linarith

theorem moving_density_continuity [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (F : ℝ×E→E) (hF : ContDiff ℝ 3 F) (e : ℝ→E≃E)
    (D : Set ℝ) (hD : IsOpen D) (he : ∀ t∈D, ∀ x,e t x=F (t,x))
    (hf : ∀ t∈D,ContDiff ℝ 3 (e t)) (hi : ∀ t∈D,ContDiff ℝ 3 (e t).symm)
    (p : E→ℝ) (hp : ContDiff ℝ 2 p) (hpos : ∀ z,0<p z) :
    (∀ t∈D,(densityLaw μ p).map (e t) = densityLaw μ (obs (e t) p)) ∧
    ∀ t∈D, ∀ y, HasDerivAt (fun s => Real.log (obs (e s) p y))
      (-div (adv F (e t) t) y - fderiv ℝ (Real.log ∘ obs (e t) p) y (adv F (e t) t y)) t := by
  obtain ⟨hLaw,hReg,_⟩ := moving_density_score μ F hF e D hD he hf hi p hp hpos
  refine ⟨hLaw,fun t ht y => moving_log_continuity F (hF.of_le (by norm_num)) e D hD he
    (fun u hu => (hi u hu).differentiable (by norm_num)) p hpos t ht y ?_⟩
  obtain ⟨hd,hP,_⟩ := hReg t ht y
  exact (hd.log hP.ne').differentiableAt (by norm_num)
end
end ColdStartV13.VisitTimeChartContinuity
#print axioms ColdStartV13.VisitTimeChartContinuity.moving_density_continuity
