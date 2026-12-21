import ColdStartV13.ClockActualHistoryMeanPrice

/-! Direct integrated curvature price for the literal raw W coordinate in
the actual randomized momentum observation. The center, z, and Q columns
may depend jointly on momentum and all preceding non-W information. -/
namespace ColdStartV13.ClockPhysicalAxisIntegralPrice
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.VisitExactAxisCurvatureMixing ColdStartV13.PosteriorHessianContinuity
open ColdStartV13.GainAngleFlow ColdStartV13.GainAngleRead ColdStartV13.GainForwardClock
open ColdStartV13.GainActualForwardClock ColdStartV13.ClockActualAxisWeightedWitness
open ColdStartV13.ImplicitRowKernelExact ColdStartV13.GainAxisSharpGeometry
open ColdStartV13.V13PosteriorForce ColdStartV13.ClockActualAxisMeanPrice
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitZeroGainFreshness
open ColdStartV13.ClockActualHistoryMeanPrice
open scoped ContDiff NNReal ENNReal
noncomputable section
variable {ι : Type} [Fintype ι]
local notation "E" => V ι


theorem integrated_actual_axis_eq {U : E→ℝ} {a r s : ℝ} (ha : 0<a)
    (S : (E×E)→ℝ→E) (x w v : E) :
    (∫ t in 0..s, observationHessian (scaledPotential U a) (r*Real.sqrt (1-t^2))
      (x+(r*t) • S (x,w) t) v)=a*s*actualAxisQuadratic (U:=U) a r s S x w (WithLp.ofLp v) := by
  let g := fun t : ℝ => observationHessian (scaledPotential U a) (r*Real.sqrt (1-t^2))
    (x+(r*t) • S (x,w) t) v
  have hrep : actualAxisQuadratic (U:=U) a r s S x w (WithLp.ofLp v)=
      (∫ t in (0:ℝ)..1,g (s*t))/a := by
    rw [intervalIntegral.integral_of_le zero_le_one,←integral_Icc_eq_integral_Ioc,←integral_div]
    unfold actualAxisQuadratic pathMeasure
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    simp only [projIcc_of_mem zero_le_one ht, WithLp.toLp_ofLp, radius,ContinuousMap.coe_mk,g]
    rw [mul_assoc]
  rw [hrep]
  have hscale := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1) g s
  simp only [smul_eq_mul,mul_zero,mul_one] at hscale
  change (∫ t in (0:ℝ)..s,g t)=_
  rw [←hscale]
  field_simp

theorem physical_axis_integral_unit_price {d m : ℕ} {Ω Y J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [Fintype J]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (e : Fin m → ℝ) {i j : Fin m} (he : e i=0) (hij : i≠j) (β r₀ s₀ : ℝ)
    {P G : Ω→Space d} (hP : Measurable P) (hG : Measurable G)
    {sideInfo : ArraySpace m d × Ω → Y} (hSide : Measurable sideInfo)
    {U : Space d→ℝ} {κ a r s : ℝ} (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (S : (Space d×Space d)→ℝ→Space d) (hS : ∀ p,S p 0=p.2 ∧ ∀ t∈Icc 0 s, HasDerivWithinAt (S p)
      (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2)) (p.1+(r*t) • S p t)) (Icc 0 s) t)
    (hsmall : a*r^2 ≤ 1)
    (X : Space d×Y→Space d) (hX : Measurable X)
    (Vb : Space d×Y→J→Space d) (hV : ∀ k, Measurable (fun h => Vb h k)) :
    let μ := gibbs (scaledPotential U a)
    let γ := stdGaussian (ArraySpace m d)
    let K := lift (d:=d) (basis i)
    let obs := fun z : ArraySpace m d × Ω => (lift (observedColumn e j β)).adjoint
      (attenuateSample (lift e) (lift (basis j)) r₀ s₀ (P z.2) (z.1,G z.2))
    let data := fun z : ArraySpace m d × Ω => (obs z,sideInfo (remainder K z.1,z.2))

    ENNReal.ofReal (a*s)*(∫⁻ z, ∑ k, ENNReal.ofReal (actualAxisQuadratic (U:=U) a r s S
      (X (data z)) (K.adjoint z.1) (WithLp.ofLp (Vb (data z) k))) ∂γ.prod ρ) ≤
    2*(∫⁻ h, ∑ k, ENNReal.ofReal (smoothHessian μ r (X h) (Vb h k) (Vb h k)) ∂(γ.prod ρ).map data) := by
  classical
  intro μ γ K obs data
  let En := ∫⁻ z, ∑ k, ENNReal.ofReal (actualAxisQuadratic (U:=U) a r s S
    (X (data z)) (K.adjoint z.1) (WithLp.ofLp (Vb (data z) k))) ∂γ.prod ρ
  let H := fun (h : Space d×Y) (k : J) => smoothHessian μ r (X h) (Vb h k) (Vb h k)
  let T := ∫⁻ h, ∑ k, ENNReal.ofReal (H h k) ∂(γ.prod ρ).map data
  let b := (1+a*r^2)/a
  have hb : 0≤b := by dsimp [b]; positivity
  have HH := chronologically_fresh_axis_bank ρ e he hij β r₀ s₀ hP hG hSide hk ha hr hr1
    hU hsc hLip x₀ hmode hs hs1 S hS X hX Vb hV
  change En ≤ ∫⁻ h, ∑ k, ENNReal.ofReal ((1+a*r^2)*H h k/a) ∂(γ.prod ρ).map data at HH
  have hfac (h : Space d×Y) : ∑ k, ENNReal.ofReal ((1+a*r^2)*H h k/a)=
      ENNReal.ofReal b*∑ k,ENNReal.ofReal (H h k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [←ENNReal.ofReal_mul hb]
    congr 1
    dsimp [b]
    ring
  simp only [hfac,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at HH
  change ENNReal.ofReal (a*s)*En ≤ 2*T
  calc
    _ ≤ ENNReal.ofReal (a*s)*(ENNReal.ofReal b*T) := mul_le_mul_right HH _
    _ = ENNReal.ofReal ((a*s)*b)*T := by rw [←mul_assoc,←ENNReal.ofReal_mul (mul_nonneg ha.le hs.le)]
    _ ≤ _ := by
      apply mul_le_mul_left
      have hcoef : (a*s)*b=s*(1+a*r^2) := by dsimp [b]; field_simp
      rw [hcoef, ←ENNReal.ofReal_ofNat 2]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (1:ℝ)*(1+a*r^2) := mul_le_mul_of_nonneg_right hs1.le (by positivity)
        _ ≤ _ := by linarith

theorem chronological_actual_axis_dt_price {d m : ℕ} {Ω Y J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [Fintype J]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (e : Fin m → ℝ) {i j : Fin m} (he : e i=0) (hij : i≠j) (β r₀ s₀ : ℝ)
    {P G : Ω→Space d} (hP : Measurable P) (hG : Measurable G)
    {sideInfo : ArraySpace m d × Ω → Y} (hSide : Measurable sideInfo)
    {U : Space d→ℝ} {κ a r s : ℝ} (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (S : (Space d×Space d)→ℝ→Space d) (hS : ∀ p,S p 0=p.2 ∧ ∀ t∈Icc 0 s, HasDerivWithinAt (S p)
      (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2)) (p.1+(r*t) • S p t)) (Icc 0 s) t)
    (hsmall : a*r^2 ≤ 1)
    (X : Space d×Y→Space d) (hX : Measurable X)
    (Vb : Space d×Y→J→Space d) (hV : ∀ k, Measurable (fun h => Vb h k)) :
    let μ := gibbs (scaledPotential U a)
    let γ := stdGaussian (ArraySpace m d)
    let K := lift (d:=d) (basis i)
    let obs := fun z : ArraySpace m d × Ω => (lift (observedColumn e j β)).adjoint
      (attenuateSample (lift e) (lift (basis j)) r₀ s₀ (P z.2) (z.1,G z.2))
    let data := fun z : ArraySpace m d × Ω => (obs z,sideInfo (remainder K z.1,z.2))


    (∫⁻ z, ∑ k, ENNReal.ofReal (∫ t in (0:ℝ)..s,
      observationHessian (scaledPotential U a) (r*Real.sqrt (1-t^2))
        (X (data z)+(r*t) • S (X (data z),K.adjoint z.1) t) (Vb (data z) k)) ∂γ.prod ρ) ≤
    2*(∫⁻ h, ∑ k, ENNReal.ofReal (smoothHessian μ r (X h) (Vb h k) (Vb h k)) ∂(γ.prod ρ).map data) := by
  classical
  intro μ γ K obs data
  have H := physical_axis_integral_unit_price ρ e he hij β r₀ s₀ hP hG hSide hk ha hr hr1
    hU hsc hLip x₀ hmode hs hs1 S hS hsmall X hX Vb hV
  change ENNReal.ofReal (a*s)*(∫⁻ z, ∑ k, ENNReal.ofReal (actualAxisQuadratic (U:=U) a r s S
      (X (data z)) (K.adjoint z.1) (WithLp.ofLp (Vb (data z) k))) ∂γ.prod ρ) ≤ _ at H
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at H
  simpa only [Finset.mul_sum,←ENNReal.ofReal_mul (mul_nonneg ha.le hs.le),
    ←integrated_actual_axis_eq ha] using H

end
end ColdStartV13.ClockPhysicalAxisIntegralPrice
