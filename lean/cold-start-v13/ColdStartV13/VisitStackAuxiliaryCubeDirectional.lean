import ColdStartV13.VisitStackAuxiliaryCubeOutput
import ColdStartV13.VisitStackAuxiliaryCubeMotion
import ColdStartV13.ClockScheduledHstarPrice

namespace ColdStartV13.VisitStackAuxiliaryCubeDirectional
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshLocalRows
open ColdStartV13.VisitStackAuxiliaryPreadjoint ColdStartV13.VisitStackAuxiliaryCubeOutput
open ColdStartV13.VisitStackScheduledReference ColdStartV13.VisitLocalOutputTableEnergy
open ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.ComparisonTableBounds ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.GaussianObservationTwo
open ColdStartV13.GainActualForwardClock
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X

theorem fitted (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1)
    (u : Times) (x : X) (z : B) (v : X) :
    let Θ := fun w : B=>w+correction C.frame hr hr₁ u x w
    let E := tableEnergy (gibbs (scaledPotential C.U C.a)) C.frame hr hr₁ x (WithLp.toLp 2 z) v
    DifferentiableAt ℝ Θ z ∧
      ‖fderiv ℝ Θ z (0,v)-(0,v)‖≤r*(4*rowBound C.p C.q)*Real.sqrt (C.a*E) := by
  have hA : 90≤C.A := by have := C.hA; omega
  exact VisitStackAuxiliaryCubeMotion.current hA C.k16 rfl C.cut C.hk hr hr₁ C.hU C.hsc
    C.hlip C.x₀ C.hmode x u z v

/-- Direct fitted material derivative at a true cube-node
auxiliary gain, using only the Hessian table already charged by Ω. -/
theorem grid (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1)
    (j : Cube C.p) (x : X) (z : B) (v : X) :
    let a := C.a
    let μ := gibbs (scaledPotential C.U a)
    let g₁ := tAt C.p (C.q^2) j
    let g₂ := θAt C.p (C.q^2) C.L j
    let Θ := fun w : B=>w+correction C.frame hr hr₁ (boxNode j) x w
    let Q := meanForce μ (scaledPotential C.U a) (r*noiseScale g₁ g₂)
    let Q₀ := meanForce μ (scaledPotential C.U a) r x
    let E := tableEnergy μ C.frame hr hr₁ x (WithLp.toLp 2 z) v
    ‖fderiv ℝ (preadjoint r g₁ g₂ Θ Q x Q₀) z (0,v)‖ ≤
      5*(1+4*rowBound C.p C.q)*Real.sqrt (a*E) := by
  intro a μ g₁ g₂ Θ Q Q₀ E
  let K := 1+4*rowBound C.p C.q
  let B₀ := K*Real.sqrt (C.a*E)
  have hK : 1≤K := le_add_of_nonneg_right (by unfold rowBound; positivity)
  have hK' : 4*rowBound C.p C.q≤K := le_add_of_nonneg_left zero_le_one
  have hB : 0≤B₀:=mul_nonneg (zero_le_one.trans hK) (Real.sqrt_nonneg _)
  have hρ := scale_bounds (sq_pos_of_pos C.frame.q_pos) C.frame.q_ceil C.frame.L_floor j
  have hR : r*noiseScale g₁ g₂=r*scale C.p (C.q^2) C.L j := radius C.frame j
  have hrho : 0<r*noiseScale g₁ g₂ := by rw [hR]; exact mul_pos hr hρ.1
  have hrho₁ : r*noiseScale g₁ g₂≤1 := by
    rw [hR]
    exact (mul_le_of_le_one_right hr.le hρ.2).trans hr₁
  have hrad := (geometry (sq_pos_of_pos C.frame.q_pos) C.frame.q_ceil C.frame.L_floor j).radial_bounds.1
  have hs₁ : |g₁|≤1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    (by rw [sq_abs]; change (scale C.p (C.q^2) C.L j)^2=1-g₁^2-g₂^2 at hrad
        nlinarith [sq_nonneg g₂,sq_nonneg (scale C.p (C.q^2) C.L j)])
  have hs₂ : |g₂|≤1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    (by rw [sq_abs]; change (scale C.p (C.q^2) C.L j)^2=1-g₁^2-g₂^2 at hrad
        nlinarith [sq_nonneg g₁,sq_nonneg (scale C.p (C.q^2) C.L j)])
  have hΘ := fitted C hr hr₁ (boxNode j) x z v
  let y := x+r • gainRead g₁ g₂ (Θ z)
  have hQ : DifferentiableAt ℝ Q y :=
    (ClockTableHessian.actual_physical_force_smooth C.hk C.pars.1 C.hU C.hsc
      C.hlip C.x₀ C.hmode _ hrho 1).differentiable one_ne_zero y
  have hL := actual_meanForce_lipschitz C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode _ hrho hrho₁
  have hQ₁ : ‖fderiv ℝ Q y‖≤C.a := hQ.hasFDerivAt.le_of_lipschitz hL
  have hy : y=VisitStackAuxiliaryCubeOutput.outputCentre C.frame hr hr₁ x z j := by
    change x+r • (g₁ • (Θ z).1+g₂ • (Θ z).2)=x+(r*g₁) • (Θ z).1+(r*g₂) • (Θ z).2
    rw [smul_add,smul_smul,smul_smul]
    abel
  have hSQ : ‖fderiv ℝ Q y v‖^2≤C.a*E := by
    rw [hy]
    exact force_test C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode C.frame hr hr₁ x z j v
  have hE : 0≤C.a*E := (sq_nonneg _).trans hSQ
  have hQv : ‖fderiv ℝ Q y v‖≤B₀ := by
    have hs : ‖fderiv ℝ Q y v‖≤Real.sqrt (C.a*E) :=
      (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by rwa [Real.sq_sqrt hE])
    exact hs.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg (C.a*E)))
  have hw : along 0 1 v=((0:X),v) := Prod.ext (zero_smul ℝ v) (one_smul ℝ v)
  have hΘv : ‖fderiv ℝ Θ z (along 0 1 v)-along 0 1 v‖≤r*B₀ := by
    rw [hw]
    refine hΘ.2.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK' (Real.sqrt_nonneg _)) hr.le
  have h := tested_bound hr hr₁ C.pars.1.le C.pars.2.1 hB g₁ g₂ 0 1 hs₁ hs₂
    (by norm_num) (by norm_num) Θ Q x Q₀ z v hΘ.1 hQ hQ₁ hQv hΘv
  simpa only [hw,B₀,mul_assoc] using h

/-- When both physical gains vanish the derivative of the output
force vanishes exactly, so the zero-reference branch spends no new row. -/
theorem zero (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1)
    (u : Times) (x : X) (z : B) (v : X) :
    let a := C.a
    let μ := gibbs (scaledPotential C.U a)
    let Θ := fun w : B=>w+correction C.frame hr hr₁ u x w
    let Q := meanForce μ (scaledPotential C.U a) r
    let E := tableEnergy μ C.frame hr hr₁ x (WithLp.toLp 2 z) v
    ‖fderiv ℝ (preadjoint r 0 0 Θ Q x (Q x)) z (0,v)‖≤
      5*(1+4*rowBound C.p C.q)*Real.sqrt (a*E) := by
  intro a μ Θ Q E
  have hΘ := fitted C hr hr₁ u x z v
  have hQ : DifferentiableAt ℝ Q (x+r • gainRead 0 0 (Θ z)) :=
    (ClockTableHessian.actual_physical_force_smooth C.hk C.pars.1 C.hU C.hsc
      C.hlip C.x₀ C.hmode r hr 1).differentiable one_ne_zero _
  have hw : along 0 1 v=((0:X),v) := Prod.ext (zero_smul ℝ v) (one_smul ℝ v)
  have h := tested_split r 0 0 0 1 Θ Q x (Q x) z (0,v) hΘ.1 hQ v hw.symm
  have he : (along 0 0 : X→L[ℝ]B) = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    change ((0:ℝ) • w,(0:ℝ) • w)=((0:X),0)
    simp only [zero_smul]
  have hg : (gainRead 0 0 : B→L[ℝ]X) = 0 := by simp [gainRead]
  simp [hg,he] at h
  rw [h,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  have hh := mul_le_mul_of_nonneg_left hΘ.2 (inv_nonneg.mpr hr.le)
  have hR : r⁻¹*(r*(4*rowBound C.p C.q)*Real.sqrt (C.a*E))=(4*rowBound C.p C.q)*Real.sqrt (C.a*E) := by
    field_simp
  rw [hR] at hh
  refine hh.trans ?_
  calc
    (4*rowBound C.p C.q)*Real.sqrt (C.a*E)
        ≤(5*(1+4*rowBound C.p C.q))*Real.sqrt (C.a*E) := ?_
    _ = _ := rfl
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hN : 0≤rowBound C.p C.q := by unfold rowBound; positivity
  nlinarith
end
end ColdStartV13.VisitStackAuxiliaryCubeDirectional
#print axioms ColdStartV13.VisitStackAuxiliaryCubeDirectional.fitted
#print axioms ColdStartV13.VisitStackAuxiliaryCubeDirectional.grid
#print axioms ColdStartV13.VisitStackAuxiliaryCubeDirectional.zero
