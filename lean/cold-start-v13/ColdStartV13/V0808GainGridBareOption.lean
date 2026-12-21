import ColdStartV13.V0808GainGridBareMotion

/-! Exact native zero-reference derivative and both Option branches of the
coefficient motion, reusing the original sealed signed derivative and cube. -/
namespace ColdStartV13.V0808GainGridBareOption
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshLocalRows
open ColdStartV13.V0808GainGridBareDirectional.Core
open ColdStartV13.V0808GainGridWideMark (pairTimes pairG₁ pairG₂)
open ColdStartV13.VisitLocalOutputTableEnergy
open ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.ComparisonTableBounds ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.GaussianObservationTwo
open ColdStartV13.GainActualForwardClock
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X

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
  have hΘ := V0808GainGridBareDirectional.fitted C hr hr₁ u x z v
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

/-- Genuine Option extension: keep the original fitted zero-reference
pair at none, and the genuine two gains at some. -/
theorem directional (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1)
    (k : Option (Cube C.p)) (u : Times) (x : X) (z : B) (v : X) :
    let a := C.a
    let μ := gibbs (scaledPotential C.U a)
    let g₁ := pairG₁ C.q k
    let g₂ := pairG₂ C.q C.L k
    let Θ := fun w : B=>w+correction C.frame hr hr₁ (pairTimes u k) x w
    let Q := meanForce μ (scaledPotential C.U a) (r*noiseScale g₁ g₂)
    let Q₀ := meanForce μ (scaledPotential C.U a) r x
    let E := tableEnergy μ C.frame hr hr₁ x (WithLp.toLp 2 z) v
    ‖fderiv ℝ (preadjoint r g₁ g₂ Θ Q x Q₀) z (0,v)‖ ≤
      5*(1+4*rowBound C.p C.q)*Real.sqrt (a*E) := by
  cases k with
  | none =>
    have hS : noiseScale 0 0=1 := by norm_num [noiseScale,gainNorm]
    simpa only [pairTimes,pairG₁,pairG₂,hS,mul_one] using zero C hr hr₁ u x z v
  | some n =>
    exact V0808GainGridBareDirectional.actual C hr hr₁ n x z v


end

open Set Finset MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.VisitProjectionWeights
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientMaterialLaw (velocity)
open ColdStartV13.VisitCoefficientScheduledMaterial (motion)
open ColdStartV13.VisitCoefficientNativeSpeeds (local_vectors)
open ColdStartV13.VisitCoefficientRetainedRows (nodeSlot slot_at)
open ColdStartV13.VisitCoefficientEarlierCenters (noise)
open ColdStartV13.VisitCoefficientFreshPhysicalCenter (center)
open ColdStartV13.VisitCoefficientPhysicalChart (center_smooth)
open ColdStartV13.VisitCoefficientBlockExtraction (localP localP_read)
open ColdStartV13.VisitCoefficientQuietDirections (chart translated tangent_quiet)
open ColdStartV13.VisitCoefficientActiveBudget (physical_gain)
open ColdStartV13.VisitCoefficientConcreteMatrices (cube cube_nonneg)
open ColdStartV13.V0808GainGridBsrcAlign (Bsrc Vsrc pick)
open ColdStartV13.V0808GainGridBareDirectional.Core (preadjoint gainRead along)
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshLocalRows
open ColdStartV13.V0808GainGridWideMark (pairTimes pairG₁ pairG₂ pair_disk)
open ColdStartV13.V0808GainGridBareMotion (bareP bare_square eq_cube along_current vector derivative price)
open ColdStartV13.VisitLocalOutputTableEnergy ColdStartV13.VisitLocalMomentumTableEnergy
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableBounds ColdStartV13.VisitClockMarkPolynomial
open ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.GaussianObservationTwo ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open scoped ContDiff BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "A" => X×X
local notation "Y" => X×A

set_option maxHeartbeats 650000 in
/-- The actual signed-grid bare material uses the existing cube bill,
with the original radius, s and precision kept throughout. -/
theorem actual (C : Data d) (x : X) (i : Root C.p) (a : Prefix C.p C.H)
    (ζ : Reduction C.p C.H) (τ : Icc (0:ℝ) 1) (μ : Measure X)
    {s p : ℝ} (hs : s∈Ioc (0:ℝ) (1/16)) (hp : 10≤p) (k : Option (Cube C.p)) (u₀ : Times)
    (θ : X→A≃ᵐA) :
    let j := nodeSlot C i a
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let β := gain p
    let e := full β (localRetained ζ j s τ)
    let h := tangent β (localRetained ζ j s τ) (localDirection ζ j s)
    (∀ x b,θ x b=b+correction C.frame hr.1 hr.2 (pairTimes u₀ k) x b) →
    ∀ y : ArraySpace (Total C.p C.H+1) d,
    let v := z μ β (normalizedRead β e y)
    let B₀ := Bsrc C x r (pairG₁ C.q k)
      (pairG₂ C.q C.L k) i.val l j θ
    (∑ k : Option Bool×Fin d,(motion μ β e h B₀ k y)^2) ≤
      bareP C*C.a*(2*s)^2*cube C hr.1 hr.2 (chart C.frame r x i.val l j y) v := by
  intro j l r hr β e h hθ y v B₀
  let g₁ := pairG₁ C.q k
  let g₂ := pairG₂ C.q C.L k
  let K := 1+4*rowBound C.p C.q
  let η := s*reduced C.p C.H ζ j
  let α := center C.frame x i.val l y
  let b := (readBlock (noise j).castSucc y,readBlock (active j).castSucc y)
  let U := scaledPotential C.U C.a
  let μ₀ := gibbs U
  let Q := meanForce μ₀ U (r*noiseScale g₁ g₂)
  let Q₀ := meanForce μ₀ U r α
  let T := chart C.frame r x i.val l j
  let U₀ := Vsrc C x r g₁ g₂ i.val l j θ
  let V₀ := fderiv ℝ U₀ y (velocity μ β e h y)
  let W₀ := fderiv ℝ (preadjoint r g₁ g₂ (θ α) Q α Q₀) b (0,v)
  let E := cube C hr.1 hr.2 (T y) v
  have hβ := (physical_gain hp).2.1
  have hβ₂ : (1/2:ℝ)≤β^2 := by
    rw [show β^2=p/(1+p) from hβ]
    apply (le_div_iff₀ (by linarith : 0<1+p)).mpr
    linarith
  have hv := local_vectors (d:=d) C.p1 ζ j ⟨hs.1.le,hs.2⟩ τ.property hβ₂
  have hη : |η|≤2*s := (sq_le_sq₀ (abs_nonneg _) (by linarith [hs.1])).mp
    (by rw [sq_abs]; exact hv.2.2.2.1)
  have hg := pair_disk C k
  have hDV : V₀=η • W₀ := along_current C x hr.1 hr.2 hg i.val l j (slot_at C i a)
    ζ ⟨hs.1.le,hs.2⟩ τ.property hβ₂ μ (pairTimes u₀ k) θ hθ y
  have hE : E=tableEnergy μ₀ C.frame hr.1 hr.2 α (WithLp.toLp 2 b) v :=
    (eq_cube C hr.1 hr.2 x i.val l j y v).symm
  have hW : ‖W₀‖≤5*K*Real.sqrt (C.a*E) := by
    rw [hE]
    change ‖fderiv ℝ (preadjoint r g₁ g₂ (θ α) Q α Q₀) b (0,v)‖ ≤ _
    rw [show (θ α : A→A)=fun z=>z+correction C.frame hr.1 hr.2 (pairTimes u₀ k) α z from funext (hθ α)]
    exact directional C hr.1 hr.2 k u₀ α b v
  have hS := (vector C x hr.1 hr.2 hg i.val l j (pairTimes u₀ k) θ hθ).differentiable_one y
  have he (k : Option Bool×Fin d) : motion μ β e h B₀ k y=pick k V₀ :=
    derivative U₀ y (velocity μ β e h y) hS k
  simp_rw [he]
  have hV : ‖V₀‖≤2*s*(5*K*Real.sqrt (C.a*E)) := by
    rw [hDV,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hη hW (norm_nonneg _) (by linarith [hs.1])
  have hNon : 0≤E := cube_nonneg C hr.1 hr.2 _ _
  have ha : 0≤C.a := C.pars.1.le
  have hb : 0≤C.a*(2*s)^2*E := mul_nonneg (mul_nonneg ha (sq_nonneg _)) hNon
  calc
    _ ≤ 3*‖V₀‖^2 := price V₀
    _ ≤ 3*(2*s*(5*K*Real.sqrt (C.a*E)))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hV 2) (by norm_num)
    _ = 75*K^2*(C.a*(2*s)^2*E) := by
      simp only [mul_pow,Real.sq_sqrt (mul_nonneg ha hNon)]
      ring
    _ ≤ (10*K)^2*(C.a*(2*s)^2*E) := by
      apply mul_le_mul_of_nonneg_right _ hb
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by norm_num : (75:ℝ)≤10^2) (sq_nonneg K)
    _ ≤ _ := (mul_le_mul_of_nonneg_right (bare_square C) hb).trans_eq (by ring)


end
end ColdStartV13.V0808GainGridBareOption
