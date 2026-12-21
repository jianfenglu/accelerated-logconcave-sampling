import ColdStartV13.V13SignedAngularForceJet
import ColdStartV13.V13SignedAngularMarks
import ColdStartV13.ApproxLMCTransfer

open Filter Set Function MeasureTheory ProbabilityTheory
open scoped Topology ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowGainNorm
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.V13GainPhysicalRows
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.SignedAngularSource
open ColdStartV13.SignedAngularChart ColdStartV13.SignedAngularMarks
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.SignedAngularForceJet
open ColdStartV13.ApproxLMCTransfer

namespace ColdStartV13.SignedAngularVelocityGaussian
noncomputable section

variable {ι : Type} [Fintype ι]
local notation "E" => V ι
local notation "X" => GainInput (J:=Bool) (ι:=ι)
local notation "Path" => C(UnitInterval,E)

/-- The literal midpoint first center velocity is driven exclusively
by the vertical Gaussian input. A derivative of the varying width or
of the signed kernel cannot enter at first order. -/
theorem actual_midpoint_velocity_norm {F : E→ℝ}
    (hZ : Integrable (fun y=>Real.exp (-F y)) volume)
    {r t ψ : ℝ} (hr : 0<r) (hr1 : r≤1) (ht : t^2<1) (hψ : 0≤ψ)
    {a : NNReal} (hsmall : (a:ℝ)*(r^2*t^2)<1)
    (hForce : ∀ s, 0<s → s≤r → LipschitzWith a (posteriorForce F s))
    (x : X) {Y Q : ℝ→Path}
    (hY : ContDiffAt ℝ 2 Y (1/2)) (hQ : DifferentiableAt ℝ Q (1/2))
    (hEq : ∀ᶠ z in 𝓝 (1/2:ℝ),
      Y z = affine r t (signedAngle ψ z) x + kernel r t ψ z (Q z))
    (hRead : ∀ᶠ z in 𝓝 (1/2:ℝ), ∀ u,
      Q z u = posteriorForce F (width r t (signedAngle ψ z) u) (Y z u)) :
    ‖deriv Y (1/2)‖ ≤
      (r*ψ/(1-(a:ℝ)*(r^2*t^2)))*‖projectBlock (some true) x‖ := by
  let z₀ : ℝ := 1/2
  let Y₁ := deriv Y z₀
  let Q₁ := deriv Q z₀
  let k : ℝ := r^2*t^2
  have hYd : HasDerivAt Y Y₁ z₀ := (hY.differentiableAt (by norm_num)).hasDerivAt
  have hQd : HasDerivAt Q Q₁ z₀ := hQ.hasDerivAt
  have hsource : Y₁ =
      (-ψ) • (affine r 0 1 x-affine r 0 0 x) + kernel r t ψ z₀ Q₁ := by
    have h := center_hasDerivAt r t ψ z₀ x hQd
    have he := (h.congr_of_eventuallyEq hEq).deriv
    simpa only [Y₁,z₀,firstMark_half,_root_.zero_apply,zero_add] using he
  have hθ : signedAngle ψ z₀ = 0 := by simp [z₀,signedAngle]
  have hK : ‖kernel (ι:=ι) r t ψ z₀‖≤k := by
    change ‖orderedOp (ι:=ι) r t (signedAngle ψ z₀)‖≤k
    rw [hθ]
    exact (gainOperator_norm_le _ _ (slope_integrable t 0)).trans
      ((signed_kernel_mass hr t 0).trans_eq (by simp [k]))
  have hQ₁ : ‖Q₁‖≤(a:ℝ)*‖Y₁‖ := by
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro u
    let Ev : Path→L[ℝ]E := ContinuousMap.evalCLM ℝ u
    let w := width r t (signedAngle ψ z₀) u
    have hw := width_bounds hr hr1 (show t^2+(signedAngle ψ z₀)^2<1 by simpa [hθ] using ht) u
    have hwP : 0<w := hw.1.trans_le hw.2.1
    have hwR : w≤r := by
      change r*Real.sqrt (1-(orderedGain t (signedAngle ψ z₀) false u)^2-
        (orderedGain t (signedAngle ψ z₀) true u)^2)≤r
      exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 (by
        linarith [sq_nonneg (orderedGain t (signedAngle ψ z₀) false u),
          sq_nonneg (orderedGain t (signedAngle ψ z₀) true u)])) hr.le).trans_eq (mul_one _)
    have hYu : ContDiffAt ℝ 2 (fun z => Y z u) z₀ := by
      have hEv : ContDiffAt ℝ 2 Ev (Y z₀) := Ev.contDiff.contDiffAt
      exact hEv.comp z₀ hY
    have hYud : HasDerivAt (fun z=>Y z u) (Y₁ u) z₀ := Ev.hasFDerivAt.comp_hasDerivAt z₀ hYd
    have hQu := (posterior_force_block_jets_half hZ hr ht ψ u hYu).1
    rw [hYud.deriv] at hQu
    have hQu' : HasDerivAt (fun z=>Q z u) (fderiv ℝ (posteriorForce F w) (Y z₀ u) (Y₁ u)) z₀ :=
      hQu.congr_of_eventuallyEq (hRead.mono (fun z hz => hz u))
    have hf : Q₁ u = fderiv ℝ (posteriorForce F w) (Y z₀ u) (Y₁ u) :=
      (Ev.hasFDerivAt.comp_hasDerivAt z₀ hQd).unique hQu'
    rw [hf]
    exact ((fderiv ℝ (posteriorForce F w) (Y z₀ u)).le_opNorm _).trans
      (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ (hForce w hwP hwR))
        (Y₁.norm_coe_le_norm u) (norm_nonneg _) a.coe_nonneg)
  let G := projectBlock (some true) x
  have h₁ : ‖Y₁‖≤r*ψ*‖G‖+k*((a:ℝ)*‖Y₁‖) := by
    calc
      ‖Y₁‖ = ‖(-ψ) • (affine r 0 1 x-affine r 0 0 x) + kernel r t ψ z₀ Q₁‖ :=
        congrArg norm hsource
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (affine_vertical_mark_norm hr.le hψ x)
        (((kernel r t ψ z₀ : Path→L[ℝ]Path).le_opNorm Q₁).trans
          (mul_le_mul hK hQ₁ (norm_nonneg _) (by positivity))))
  have hpos : 0<1-(a:ℝ)*k := sub_pos.mpr hsmall
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hpos).2
  nlinarith only [h₁]

/-- The original input tape, recording the center, the horizontal
Gaussian, and the independent vertical Gaussian in the source order. -/
def packed (x w g : E) : X :=
  WithLp.toLp 2 (fun p : Option Bool×ι => match p.1 with
    | none => x p.2
    | some false => w p.2
    | some true => g p.2)

@[simp] theorem packed_vertical (x w g : E) :
    projectBlock (some true) (packed x w g) = g := by
  apply PiLp.ext
  intro i
  simp [packed,projectBlock_apply]

/-- A Gaussian-square budget for exact first source velocities on the
original two-row tape. The only measure-theoretic premise is
measurability of the scalar velocity norm, not a moment assumption. -/
theorem actual_midpoint_velocity_gaussian_energy
    {F : E→ℝ} (hZ : Integrable (fun y=>Real.exp (-F y)) volume)
    {r t ψ : ℝ} (hr : 0<r) (hr1 : r≤1) (ht : t^2<1) (hψ : 0≤ψ)
    {a : NNReal} (hsmall : (a:ℝ)*(r^2*t^2)<1)
    (hForce : ∀ s, 0<s → s≤r → LipschitzWith a (posteriorForce F s))
    (x : E) (Y Q : E×E → ℝ→Path)
    (hY : ∀ p, ContDiffAt ℝ 2 (Y p) (1/2))
    (hQ : ∀ p, DifferentiableAt ℝ (Q p) (1/2))
    (hEq : ∀ p, ∀ᶠ z in 𝓝 (1/2:ℝ),
      Y p z = affine r t (signedAngle ψ z) (packed x p.1 p.2) + kernel r t ψ z (Q p z))
    (hRead : ∀ p, ∀ᶠ z in 𝓝 (1/2:ℝ), ∀ u,
      Q p z u = posteriorForce F (width r t (signedAngle ψ z) u) (Y p z u))
    (hMeas : AEStronglyMeasurable (fun p => ‖deriv (Y p) (1/2)‖)
      ((stdGaussian E).prod (stdGaussian E))) :
    let Γ := (stdGaussian E).prod (stdGaussian E)
    let M := r*ψ/(1-(a:ℝ)*(r^2*t^2))
    Integrable (fun p => ‖deriv (Y p) (1/2)‖^2) Γ ∧
      (∫ p, ‖deriv (Y p) (1/2)‖^2 ∂Γ) ≤ M^2*(Module.finrank ℝ E : ℝ) := by
  intro Γ M
  have hM : 0≤M := div_nonneg (by positivity) (sub_pos.mpr hsmall).le
  have hp (p : E×E) : ‖deriv (Y p) (1/2)‖ ≤ M*‖p.2‖ := by
    simpa only [packed_vertical] using actual_midpoint_velocity_norm hZ hr hr1 ht hψ hsmall
      hForce (packed x p.1 p.2) (hY p) (hQ p) (hEq p) (hRead p)
  have hGaussian : Integrable (fun x : E=>‖x‖^2) (stdGaussian E) ∧
      (∫ x : E, ‖x‖^2 ∂stdGaussian E) = Module.finrank ℝ E := stdGaussian_squared_norm
  obtain ⟨hGI,hGE⟩ := hGaussian
  have hG : Integrable (fun p : E×E=>‖p.2‖^2) Γ :=
    measurePreserving_snd.integrable_comp_of_integrable hGI
  have hI : Integrable (fun p : E×E => M^2*‖p.2‖^2) Γ := hG.const_mul _
  have hDom (p : E×E) : ‖deriv (Y p) (1/2)‖^2 ≤ M^2*‖p.2‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hp p) _
  have hV : Integrable (fun p => ‖deriv (Y p) (1/2)‖^2) Γ :=
    hI.mono' (hMeas.pow 2) (Eventually.of_forall (fun p=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (‖deriv (Y p) (1/2)‖))]
      exact hDom p))
  refine ⟨hV,?_⟩
  have hE : (∫ p : E×E, ‖p.2‖^2 ∂Γ) = Module.finrank ℝ E := by
    have hp : MeasurePreserving (Prod.snd : E×E→E) Γ (stdGaussian E) := measurePreserving_snd
    calc
      _ = ∫ z : E, ‖z‖^2 ∂(Measure.map Prod.snd Γ) :=
        (integral_map hp.measurable.aemeasurable (by fun_prop)).symm
      _ = _ := hp.map_eq ▸ hGE
  exact (integral_mono hV hI hDom).trans_eq (by rw [integral_const_mul,hE])

end
end ColdStartV13.SignedAngularVelocityGaussian

#print axioms ColdStartV13.SignedAngularVelocityGaussian.actual_midpoint_velocity_norm
#print axioms ColdStartV13.SignedAngularVelocityGaussian.actual_midpoint_velocity_gaussian_energy

