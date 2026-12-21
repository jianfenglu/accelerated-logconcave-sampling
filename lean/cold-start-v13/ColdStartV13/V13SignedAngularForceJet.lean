import ColdStartV13.V13SignedAngularWidthJet
import ColdStartV13.HeatMomentJoint
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open Filter Set MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature
open ColdStartV13.ImplicitRowVolterra ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.SignedAngularChart ColdStartV13.SignedAngularWidthJet
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.HeatMomentJoint
open ColdStartV13.VisitShift

namespace ColdStartV13.SignedAngularForceJet
noncomputable section

section Chain
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem deriv_comp₂ {G : P→E} {q q₁ : ℝ→P} {q₂ : P} {z : ℝ}
    (hG : ContDiffAt ℝ 2 G (q z))
    (hq : ∀ᶠ x in 𝓝 z, HasDerivAt q (q₁ x) x)
    (hq₁ : HasDerivAt q₁ q₂ z) :
    HasDerivAt (deriv (G ∘ q))
      (fderiv ℝ (fderiv ℝ G) (q z) (q₁ z) (q₁ z) + fderiv ℝ G (q z) q₂) z := by
  let DG := fderiv ℝ G
  have hDG : ContDiffAt ℝ 1 DG (q z) := hG.fderiv_right (by norm_num)
  have hd := (hDG.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt z hq.self_of_nhds
  have h : HasDerivAt (fun x => DG (q x) (q₁ x))
      (fderiv ℝ DG (q z) (q₁ z) (q₁ z) + DG (q z) q₂) z := hd.clm_apply hq₁
  apply h.congr_of_eventuallyEq
  have he := hq.self_of_nhds.continuousAt.eventually (hG.eventually (by decide))
  filter_upwards [hq,he] with x hx hxG
  exact ((hxG.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x hx).deriv

private theorem slice_hasFDerivAt {G : ℝ×P→E} {b : ℝ} {y : P}
    (hG : DifferentiableAt ℝ G (b,y)) :
    HasFDerivAt (fun x => G (b,x))
      ((fderiv ℝ G (b,y)).comp (ContinuousLinearMap.inr ℝ ℝ P)) y :=
  hG.hasFDerivAt.comp y ((hasFDerivAt_const b y).prodMk (hasFDerivAt_id y))

private theorem spatial_slice₂ {G : ℝ×P→E} {b : ℝ} {y : P}
    (hG : ContDiffAt ℝ 2 G (b,y)) (e₁ e₂ : P) :
    fderiv ℝ (fderiv ℝ (fun x => G (b,x))) y e₁ e₂ =
      fderiv ℝ (fderiv ℝ G) (b,y) (0,e₁) (0,e₂) := by
  let I : P →L[ℝ] (ℝ×P) := ContinuousLinearMap.inr ℝ ℝ P
  let C : ((ℝ×P)→L[ℝ]E)→L[ℝ](P→L[ℝ]E) :=
    (ContinuousLinearMap.compL ℝ P (ℝ×P) E).flip I
  have hD : ContDiffAt ℝ 1 (fderiv ℝ G) (b,y) := hG.fderiv_right (by norm_num)
  have hJ : HasFDerivAt (fun x : P => (b,x)) I y :=
    (hasFDerivAt_const b y).prodMk (hasFDerivAt_id y)
  have hf := (hD.differentiableAt one_ne_zero).hasFDerivAt.comp y hJ
  have hC := C.hasFDerivAt.comp y hf
  have he : fderiv ℝ (fun x => G (b,x)) =ᶠ[𝓝 y] (fun x => C (fderiv ℝ G (b,x))) := by
    filter_upwards [hJ.continuousAt.eventually (hG.eventually (by decide))] with x hx
    exact (slice_hasFDerivAt (hx.differentiableAt (by norm_num))).fderiv
  rw [(hC.congr_of_eventuallyEq he).fderiv]
  rfl

private theorem radius_slice {G : ℝ×P→E} {b : ℝ} {y : P}
    (hG : DifferentiableAt ℝ G (b,y)) (s : ℝ) :
    fderiv ℝ G (b,y) (s,0) = s • deriv (fun x => G (x,y)) b := by
  have hJ : HasDerivAt (fun x : ℝ => (x,y)) (1,0) b :=
    (hasDerivAt_id b).prodMk (hasDerivAt_const b y)
  have hh := (hG.hasFDerivAt.comp_hasDerivAt b hJ).deriv
  rw [show deriv (fun x => G (x,y)) b = fderiv ℝ G (b,y) (1,0) from hh]
  rw [← map_smul]
  simp

end Chain

variable {ι : Type} [Fintype ι]
local notation "E" => V ι

private theorem joint_posteriorC2 (F : E→ℝ)
    (hZ : Integrable (fun y=>Real.exp (-F y)) volume) :
    ContDiffOn ℝ 2 (Function.uncurry (posteriorForce F)) (positiveVariance E) := by
  let : IsProbabilityMeasure (gibbs F) := gibbs_probability hZ
  exact (toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (smoothed_center_deriv_joint_contDiffOn (gibbs F) 2)

/-- At zero angle the radius has no first mark. The true posterior
second jet is exactly the center acceleration, the spatial force
Hessian, and the explicit width acceleration term. -/
theorem posterior_source_jets_half {F : E→ℝ}
    (hZ : Integrable (fun y=>Real.exp (-F y)) volume)
    {r t : ℝ} (hr : 0<r) (ht : t^2<1) (ψ : ℝ) (u : UnitInterval)
    {Y : ℝ→E} (hY : ContDiffAt ℝ 2 Y (1/2)) :
    let z₀ : ℝ := 1/2
    let w := fun z=>width r t (signedAngle ψ z) u
    let w₂ := -(r*ψ^2*(vertRamp (u:ℝ))^2)/Real.sqrt (squareWidth t ψ z₀ u)
    let G : ℝ×E→E := Function.uncurry (posteriorForce F)
    let Q := fun z=>G (w z,Y z)
    let A := fderiv ℝ G (w z₀,Y z₀)
    let B := fderiv ℝ (fderiv ℝ G) (w z₀,Y z₀)
    let a := ((0:ℝ),deriv Y z₀)
    HasDerivAt Q (A a) z₀ ∧
      HasDerivAt (deriv Q)
        (A (0,deriv (deriv Y) z₀) + (A (w₂,0) + B a a)) z₀ := by
  intro z₀ w w₂ G Q A B a
  let q : ℝ→ℝ×E := fun z => (w z,Y z)
  let q₁ : ℝ→ℝ×E := fun z => (widthFirst r t ψ z u,deriv Y z)
  have ha₀ : q₁ z₀ = a := congrArg (fun s : ℝ => (s,deriv Y z₀)) (widthFirst_half r t ψ u)
  have hDisk₀ : t^2+(signedAngle ψ z₀)^2 < 1 := by simpa [z₀,signedAngle] using ht
  have hC : Continuous (fun z => t^2+(signedAngle ψ z)^2) := by unfold signedAngle; fun_prop
  have hDisk : ∀ᶠ z in 𝓝 z₀, t^2+(signedAngle ψ z)^2 < 1 :=
    hC.continuousAt.eventually_lt continuousAt_const hDisk₀
  have hq : ∀ᶠ z in 𝓝 z₀, HasDerivAt q (q₁ z) z := by
    filter_upwards [hDisk,hY.eventually (by decide)] with z hz hzY
    exact (width_hasDerivAt r hz u).prodMk ((hzY.differentiableAt (by norm_num)).hasDerivAt)
  have hDY : ContDiffAt ℝ 1 (deriv Y) z₀ := hY.derivWithin (by norm_num)
  have hq₁ : HasDerivAt q₁ (w₂,deriv (deriv Y) z₀) z₀ :=
    (widthFirst_hasDerivAt_half r ht ψ u).prodMk ((hDY.differentiableAt one_ne_zero).hasDerivAt)
  have hw₀ : 0<w z₀ := by
    change 0<r*Real.sqrt (1-(orderedGain t (signedAngle ψ z₀) false u)^2-
      (orderedGain t (signedAngle ψ z₀) true u)^2)
    obtain ⟨h₁,h₂⟩ := orderedGain_sq_le t (signedAngle ψ z₀) u
    exact mul_pos hr (Real.sqrt_pos.2 (by linarith))
  have hG : ContDiffAt ℝ 2 G (q z₀) :=
    (joint_posteriorC2 F hZ _ hw₀).contDiffAt
      ((isOpen_lt continuous_const continuous_fst).mem_nhds hw₀)
  have hd₁ := (hG.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt z₀ hq.self_of_nhds
  have hd₂ := deriv_comp₂ hG hq hq₁
  have hsplit : A (w₂,deriv (deriv Y) z₀) =
      A (0,deriv (deriv Y) z₀) + A (w₂,0) := by
    rw [← map_add]
    simp
  constructor
  · rw [← ha₀]
    exact hd₁
  · change HasDerivAt (deriv Q) (B (q₁ z₀) (q₁ z₀) + A (w₂,deriv (deriv Y) z₀)) z₀ at hd₂
    rw [ha₀,hsplit] at hd₂
    convert hd₂ using 1
    abel

/-- The exact residual of the two angular force jets expressed using
only the actual scalar radius and spatial derivatives of the posterior
force. No mixed term survives at zero angle. -/
theorem posterior_force_block_jets_half {F : E→ℝ}
    (hZ : Integrable (fun y=>Real.exp (-F y)) volume)
    {r t : ℝ} (hr : 0<r) (ht : t^2<1) (ψ : ℝ) (u : UnitInterval)
    {Y : ℝ→E} (hY : ContDiffAt ℝ 2 Y (1/2)) :
    let z₀ : ℝ := 1/2
    let f := posteriorForce F
    let w := fun z=>width r t (signedAngle ψ z) u
    let w₂ := -(r*ψ^2*(vertRamp (u:ℝ))^2)/Real.sqrt (squareWidth t ψ z₀ u)
    let Q := fun z=>f (w z) (Y z)
    let H := fderiv ℝ (f (w z₀)) (Y z₀)
    let H₂ := fderiv ℝ (fderiv ℝ (f (w z₀))) (Y z₀)
    let R := deriv (fun s=>f s (Y z₀)) (w z₀)
    HasDerivAt Q (H (deriv Y z₀)) z₀ ∧
      HasDerivAt (deriv Q)
        (H (deriv (deriv Y) z₀) + (w₂ • R + H₂ (deriv Y z₀) (deriv Y z₀))) z₀ := by
  intro z₀ f w w₂ Q H H₂ R
  have h := posterior_source_jets_half hZ hr ht ψ u hY
  let G : ℝ×E→E := Function.uncurry f
  have hw₀ : 0<w z₀ := by
    have hθ : signedAngle ψ z₀ = 0 := by simp [signedAngle,z₀]
    have hd : t^2+(signedAngle ψ z₀)^2<1 := by simpa [hθ] using ht
    obtain ⟨h₁,h₂⟩ := orderedGain_sq_le t (signedAngle ψ z₀) u
    change 0 < r*Real.sqrt (1-(orderedGain t (signedAngle ψ z₀) false u)^2-
      (orderedGain t (signedAngle ψ z₀) true u)^2)
    exact mul_pos hr (Real.sqrt_pos.2 (by linarith))
  have hG : ContDiffAt ℝ 2 G (w z₀,Y z₀) :=
    (joint_posteriorC2 F hZ _ hw₀).contDiffAt
      ((isOpen_lt continuous_const continuous_fst).mem_nhds hw₀)
  have hd : DifferentiableAt ℝ G (w z₀,Y z₀) := hG.differentiableAt (by norm_num)
  have hH (v : E) : H v = fderiv ℝ G (w z₀,Y z₀) (0,v) :=
    congrArg (fun M : E→L[ℝ]E => M v) (slice_hasFDerivAt hd).fderiv
  have hR := radius_slice hd w₂
  have hB := spatial_slice₂ hG (deriv Y z₀) (deriv Y z₀)
  exact ⟨(hH (deriv Y z₀)) ▸ h.1,
    (hH (deriv (deriv Y) z₀)) ▸ hR.symm ▸ hB ▸ h.2⟩

/-- Pointwise cap on the now-explicit unmarked forcing term at the
pure-z midpoint. The two remaining analytic prices are exactly the
actual radius derivative and the spatial force Hessian. -/
theorem posterior_unmarked_second_norm_half {F : E→ℝ} {r t : ℝ}
    (hr : 0<r) (hr1 : r≤1) (ht : t^2<1) (ψ : ℝ) (u : UnitInterval) (y e : E) :
    let w := width r t (signedAngle ψ (1/2)) u
    let w₂ := -(r*ψ^2*(vertRamp (u:ℝ))^2)/Real.sqrt (squareWidth t ψ (1/2) u)
    let R := deriv (fun s=>posteriorForce F s y) w
    let H₂ := fderiv ℝ (fderiv ℝ (posteriorForce F w)) y
    ‖w₂ • R + H₂ e e‖ ≤ (r*ψ^2/radial t 0)*‖R‖ + ‖H₂‖*‖e‖^2 := by
  intro w w₂ R H₂
  have h₁ : ‖w₂ • R‖ ≤ (r*ψ^2/radial t 0)*‖R‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (width_second_half_abs_le hr hr1 ht ψ u) (norm_nonneg _)
  have h₂ : ‖H₂ e e‖ ≤ ‖H₂‖*‖e‖^2 := by
    calc
      _ ≤ ‖H₂ e‖*‖e‖ := (H₂ e).le_opNorm e
      _ ≤ (‖H₂‖*‖e‖)*‖e‖ :=
        mul_le_mul_of_nonneg_right (H₂.le_opNorm e) (norm_nonneg _)
      _ = _ := by ring
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

end
end ColdStartV13.SignedAngularForceJet

#print axioms ColdStartV13.SignedAngularForceJet.posterior_source_jets_half

#print axioms ColdStartV13.SignedAngularForceJet.posterior_force_block_jets_half
#print axioms ColdStartV13.SignedAngularForceJet.posterior_unmarked_second_norm_half
