import ColdStartV13.InitialFittedObservations
import ColdStartV13.InitialBlockJacobian
import ColdStartV13.LocalOutputClockEnergy
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Exact continuous initial comparison-clock source: the same padded
Fejér root forces define B_t at every intermediate time. The time
derivative reads that fit, not the force at the moving centre. The
tested continuous-row Hessian has the physical t² budget in §6.2. -/
namespace ColdStartV13.VisitInitialFittedClockHessian
open Filter Set MeasureTheory Function InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.Quadrature ColdStartV13.QuadratureFit ColdStartV13.QuadratureFitTransfer
open ColdStartV13.InitialFittedObservations ColdStartV13.InitialBlockJacobian
open ColdStartV13.InitialBlockCoordinates (initialBlock)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.SmoothGibbsCurvature ColdStartV13.GainActualForwardClock
open ColdStartV13.LocalOutputClockEnergy
open scoped ContDiff RealInnerProductSpace
noncomputable section

section Initial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p : ℕ} {q L : ℝ}

def rootFitSamples (F : Frame p q L E) (hp : 1≤p) (X Z : E) : Grid (gridN p)→E :=
  let e : Grid (gridN p) ≃ Clock p := finCongr (by rw [order_gridN p hp])
  fun j => F.force (rootRadius p (e j)) (F.rootSolve X Z (e j))

def fittedInitialVelocity (F : Frame p q L E) (hp : 1≤p) (X Z : E) (t : ℝ) : E :=
  fitFunction (gridN p) (2^p) (rootFitSamples F hp X Z) (t/(1/2))

def fittedInitialPath (F : Frame p q L E) (hp : 1≤p) (X Z : E) (t : ℝ) : E :=
  Z-forcePrimitive (2^p) (rootFitSamples F hp X Z) t

def fittedInitialCentre (F : Frame p q L E) (hp : 1≤p) (X Z : E) (t : ℝ) : E :=
  X+t • fittedInitialPath F hp X Z t

theorem fittedInitialCentre_at_root (F : Frame p q L E) (hp : 1≤p) (X Z : E) (j : Clock p) :
    fittedInitialCentre F hp X Z (node ((2^p)^2) j/2) = F.rootSolve X Z j :=
  (actual_root_polynomial hp F X Z j).symm

theorem fittedInitialPath_zero (F : Frame p q L E) (hp : 1≤p) (X Z : E) :
    fittedInitialPath F hp X Z 0 = Z := by
  simp [fittedInitialPath,forcePrimitive]

theorem fittedInitialPath_endpoint (F : Frame p q L E) (hp : 1≤p) (X Z : E) :
    fittedInitialPath F hp X Z (1/2) = initialBlock F (X,Z) := by
  have h := fittedInitialCentre_at_root F hp X Z (lastRoot p)
  rw [lastRoot_node,initialBlock_exact_endpoint F hp X Z] at h
  change X+(1/2:ℝ) • fittedInitialPath F hp X Z (1/2) = X+(1/2:ℝ) • initialBlock F (X,Z) at h
  exact (smul_right_injective E (by norm_num : (1/2:ℝ) ≠ 0)) (add_left_cancel h)

/-- Exact time derivative of the numerical initial B_t, on its actual
implicit source table, before any limit or comparison to the true flow. -/
theorem fittedInitialPath_hasDerivAt (F : Frame p q L E) (hp : 1≤p) (X Z : E) (t : ℝ) :
    HasDerivAt (fittedInitialPath F hp X Z) (-fittedInitialVelocity F hp X Z t) t := by
  let f := fitFunction (gridN p) (2^p) (rootFitSamples F hp X Z)
  have hf : Continuous f := continuous_iff_continuousAt.mpr
    (fun u => (fitFunction_hasDerivAt _ _ _ u).continuousAt)
  have h := hf.comp (continuous_id.div_const (1/2:ℝ))
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).const_sub Z

theorem fittedInitialCentre_hasDerivAt (F : Frame p q L E) (hp : 1≤p) (X Z : E) (t : ℝ) :
    HasDerivAt (fittedInitialCentre F hp X Z)
      (fittedInitialPath F hp X Z t-t • fittedInitialVelocity F hp X Z t) t := by
  have hh := ((hasDerivAt_id t).smul (fittedInitialPath_hasDerivAt F hp X Z t)).const_add X
  change HasDerivAt (fun s => X+s • fittedInitialPath F hp X Z s) _ t at hh
  change HasDerivAt (fun s => X+s • fittedInitialPath F hp X Z s) _ t
  simpa only [id_eq,one_smul,smul_neg,sub_eq_add_neg,add_comm] using hh

end Initial

def fittedInitialRadius (t : ℝ) : ℝ := Real.sqrt (1-t^2)

theorem fittedInitialRadius_bounds {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) :
    0 < fittedInitialRadius t ∧ fittedInitialRadius t ≤ 1 := by
  have ht2 : t^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ ht.1 ht.2 2
  unfold fittedInitialRadius
  exact ⟨Real.sqrt_pos.mpr (by linarith),
    (Real.sqrt_le_sqrt (show 1-t^2 ≤ 1 by nlinarith [sq_nonneg t])).trans_eq Real.sqrt_one⟩

theorem fittedInitialRadius_hasDerivAt {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) :
    HasDerivAt fittedInitialRadius (-t/fittedInitialRadius t) t := by
  have ht2 : t^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ ht.1 ht.2 2
  have h : HasDerivAt (fun u : ℝ => 1-u^2) (-2*t) t := by
    have hh := ((hasDerivAt_id t).pow 2).const_sub 1
    change HasDerivAt (fun u => 1-u^2) _ t at hh
    convert hh using 1
    simp [id]
  have hd := h.sqrt (show (1-t^2:ℝ) ≠ 0 by linarith)
  change HasDerivAt fittedInitialRadius _ t at hd
  have he : -2*t/(2*Real.sqrt (1-t^2)) = -t/fittedInitialRadius t := by
    unfold fittedInitialRadius
    field_simp [(Real.sqrt_pos.mpr (show 0<1-t^2 by linarith)).ne']
  rw [he] at hd
  exact hd

section Physical
variable {ι : Type} [Fintype ι]
variable {p : ℕ} {q L : ℝ}

def fittedInitialObservedForce (F : Frame p q L (V ι)) (t : ℝ) (X B : V ι) : V ι :=
  F.force (fittedInitialRadius t) (X+t • B)

set_option maxHeartbeats 800000 in
/-- The actual force evaluated along the fitted clock has exactly the
radius read −t/r_t and the fitted-centre velocity. -/
theorem physical_fittedInitialObservedForce_time {U : V ι→ℝ} {κ a : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hU : ContDiff ℝ 1 U)
    (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x, U x₀≤U x)
    (F : Frame p q L (V ι)) (hp : 1≤p)
    (hForce : ∀ r,F.force r=meanForce (gibbs (scaledPotential U a)) (scaledPotential U a) r)
    (X Z : V ι) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) :
    let r := fittedInitialRadius t
    let Y := fittedInitialCentre F hp X Z
    let B := fittedInitialPath F hp X Z t
    let b := fittedInitialVelocity F hp X Z t
    HasDerivAt (fun s => fittedInitialObservedForce F s X (fittedInitialPath F hp X Z s))
      (fderiv ℝ (uncurry F.force) (r,Y t) (-t/r,B-t • b)) t := by
  intro r Y B b
  have hPt : (r,Y t) ∈ Ioi (0:ℝ) ×ˢ (univ : Set (V ι)) :=
    ⟨(fittedInitialRadius_bounds ht).1,mem_univ _⟩
  have hEq : uncurry F.force = uncurry (meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)) := by
    funext z
    exact congrFun (hForce z.1) z.2
  have hDiff : ContDiffOn ℝ 1 (uncurry F.force) (Ioi (0:ℝ) ×ˢ (univ : Set (V ι))) := by
    rw [hEq]
    exact actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 1
  have hD := ((hDiff (r,Y t) hPt).contDiffAt
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds hPt)).differentiableAt one_ne_zero
  change HasDerivAt ((uncurry F.force) ∘ fun s => (fittedInitialRadius s,Y s)) _ t
  exact hD.hasFDerivAt.comp_hasDerivAt t
    ((fittedInitialRadius_hasDerivAt ht).prodMk (fittedInitialCentre_hasDerivAt F hp X Z t))

set_option maxHeartbeats 800000 in
/-- The only continuous initial Hessian weight required in §6.2 is
literally t² H_*(t), evaluated at the actual numerical centre. -/
theorem physical_fittedInitial_hessian_energy {U : V ι→ℝ} {κ a : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hU : ContDiff ℝ 1 U)
    (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x, U x₀≤U x)
    (F : Frame p q L (V ι)) (hp : 1≤p)
    (hForce : ∀ r,F.force r=meanForce (gibbs (scaledPotential U a)) (scaledPotential U a) r)
    (X Z z : V ι) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) :
    let r := fittedInitialRadius t
    let B := fittedInitialPath F hp X Z t
    let Y := fittedInitialCentre F hp X Z t
    let μ := gibbs (scaledPotential U a)
    let J := fderiv ℝ (F.force r) Y
    let D := fderiv ℝ (fittedInitialObservedForce F t X) B
    D = t • J ∧ ‖D.adjoint z‖^2 ≤ a*t^2*smoothHessian μ r Y z z := by
  intro r B Y μ J D
  have hr := (fittedInitialRadius_bounds ht).1
  have hr₁ := (fittedInitialRadius_bounds ht).2
  have hf : ContDiff ℝ 1 (F.force r) := by
    rw [hForce]
    exact ColdStartV13.ClockTableHessian.actual_physical_force_smooth
      hk ha hU hsc hLip x₀ hmode r hr 1
  have hJ : D = t • J := by
    have hLin := ((hasFDerivAt_id (𝕜:=ℝ) B).const_smul t).const_add X
    have hComp := (hf.differentiable one_ne_zero Y).hasFDerivAt.comp B hLin
    change fderiv ℝ ((F.force r) ∘ fun z : V ι => X+(t • id) z) B = _
    rw [hComp.fderiv]
    apply ContinuousLinearMap.ext
    intro z'
    change J (t • z') = t • J z'
    exact map_smul J t z'
  refine ⟨hJ,?_⟩
  let Adj := (ContinuousLinearMap.adjoint : (V ι→L[ℝ]V ι) ≃ₗᵢ[ℝ] (V ι→L[ℝ]V ι))
  have hAdj : (t • J).adjoint = t • J.adjoint := map_smul Adj t J
  have hGood := actual_meanForce_adjoint_energy hk ha hr hr₁ hU hsc hLip x₀ hmode Y z
  have hForce' : ‖J.adjoint z‖^2 ≤ a*smoothHessian μ r Y z z := by
    change ‖(fderiv ℝ (F.force r) Y).adjoint z‖^2 ≤ _
    rw [hForce]
    exact hGood
  rw [hJ,hAdj,smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  exact (mul_le_mul_of_nonneg_left hForce' (sq_nonneg t)).trans_eq (by ring)

end Physical
end
end ColdStartV13.VisitInitialFittedClockHessian

open ColdStartV13.VisitInitialFittedClockHessian
#print axioms fittedInitialCentre_at_root
#print axioms fittedInitialPath_endpoint
#print axioms fittedInitialPath_hasDerivAt
#print axioms fittedInitialCentre_hasDerivAt
#print axioms physical_fittedInitialObservedForce_time
#print axioms physical_fittedInitial_hessian_energy
