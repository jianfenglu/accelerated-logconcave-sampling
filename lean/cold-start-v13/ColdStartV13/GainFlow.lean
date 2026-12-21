import ColdStartV13.GainFieldLipschitz
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Local solutions of the actual two-row gain ODE

The field uses the actual posterior force. On any C¹ gain path through the
interior disk, the local flow exists on a common time interval for nearby
initial observations and trajectories are unique there. This is ODE
uniqueness, not uniqueness of a measure-valued continuity equation.
-/

open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo
open ColdStartV13.GainPath ColdStartV13.ForceContinuity
open ColdStartV13.GainFieldLipschitz ColdStartV13.GaussianConvolution
open ColdStartV13.GibbsCurvature ColdStartV13.CurvatureBridge
open scoped NNReal Topology

namespace ColdStartV13.GainFlow

noncomputable section

section Picard

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- Time-locally uniformly spatially Lipschitz, jointly continuous fields have
an ODE solution on a common open interval for a neighborhood of initial points.
Uniqueness is equality on the interval, not outside it. -/
theorem local_ode_on_initial_ball (f : ℝ → W → W) (t₀ : ℝ) (y₀ : W)
    (S : Set ℝ) (hS : S ∈ 𝓝 t₀)
    (K B : ℝ≥0) (hL : ∀ t ∈ S, LipschitzWith K (f t))
    (hC : ∀ y : W, ContinuousOn (fun t => f t y) S)
    (hB : ∀ t ∈ S, ‖f t y₀‖ ≤ B) :
    ∃ ε > (0:ℝ), Set.Icc (t₀-ε) (t₀+ε) ⊆ S ∧
      ∀ y ∈ Metric.closedBall y₀ (1/2 : ℝ),
        ∃ α : ℝ → W, α t₀ = y ∧
          (∀ t ∈ Set.Ioo (t₀-ε) (t₀+ε), HasDerivAt α (f t (α t)) t) ∧
          ∀ β : ℝ → W, β t₀ = y →
            (∀ t ∈ Set.Ioo (t₀-ε) (t₀+ε), HasDerivAt β (f t (β t)) t) →
            Set.EqOn α β (Set.Ioo (t₀-ε) (t₀+ε)) := by
  obtain ⟨δ,hδ,hδS⟩ := Metric.mem_nhds_iff.mp hS
  let M : ℝ≥0 := K+B
  let ε := min (δ/2) (1/(2*((M:ℝ)+1)))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hIS : Set.Icc (t₀-ε) (t₀+ε) ⊆ S := by
    intro t ht
    apply hδS
    change dist t t₀ < δ
    rw [Real.dist_eq, abs_lt]
    have hl := ht.1
    have hr := ht.2
    have hεδ : ε ≤ δ/2 := min_le_left _ _
    constructor <;> linarith
  have ht₀ : t₀ ∈ Set.Ioo (t₀-ε) (t₀+ε) := ⟨by linarith,by linarith⟩
  let tI : Set.Icc (t₀-ε) (t₀+ε) := ⟨t₀,Set.Ioo_subset_Icc_self ht₀⟩
  have hpl : IsPicardLindelof f tI y₀ 1 (1/2) M K := by
    constructor
    · exact fun t ht => (hL t (hIS ht)).lipschitzOnWith
    · exact fun y _ => (hC y).mono hIS
    · intro t ht y hy
      have hdist := (hL t (hIS ht)).dist_le_mul y y₀
      have hy' : dist y y₀ ≤ 1 := hy
      have hnorm := norm_add_le (f t y-f t y₀) (f t y₀)
      rw [sub_add_cancel] at hnorm
      rw [dist_eq_norm] at hdist
      have hprod := mul_le_mul_of_nonneg_left hy' K.coe_nonneg
      change ‖f t y‖ ≤ (K:ℝ)+(B:ℝ)
      linarith [hB t (hIS ht)]
    · have hmax : max (t₀+ε-(tI:ℝ)) ((tI:ℝ)-(t₀-ε)) = ε := by
        change max (t₀+ε-t₀) (t₀-(t₀-ε)) = ε
        rw [show t₀+ε-t₀=ε by ring, show t₀-(t₀-ε)=ε by ring, max_self]
      rw [hmax]
      have hle : ε ≤ 1/(2*((M:ℝ)+1)) := min_le_right _ _
      have hm := (le_div_iff₀ (by positivity : 0 < 2*((M:ℝ)+1))).mp hle
      have hm' : (M:ℝ)*ε ≤ 1/2 := by nlinarith
      convert hm' using 1
      norm_num
  refine ⟨ε,hε,hIS,?_⟩
  intro y hy
  obtain ⟨α,hα₀,hα⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt
    (x:=y) (by convert hy using 1; norm_num)
  have hα' : ∀ t ∈ Set.Ioo (t₀-ε) (t₀+ε), HasDerivAt α (f t (α t)) t :=
    fun t ht => (hα t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine ⟨α,hα₀,hα',?_⟩
  intro β hβ₀ hβ
  exact ODE_solution_unique_of_mem_Ioo (s:=fun _ => Set.univ)
    (fun t ht => (hL t (hIS (Set.Ioo_subset_Icc_self ht))).lipschitzOnWith) ht₀
    (fun t ht => ⟨hα' t ht,Set.mem_univ _⟩)
    (fun t ht => ⟨hβ t ht,Set.mem_univ _⟩) (hα₀.trans hβ₀.symm)

end Picard

section Posterior

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The right-hand side of the two-row gain ODE using the actual posterior. -/
def actualVelocity (μ : Measure E) (F : E → ℝ) (r : ℝ) (x : E) (G : ℝ → Gain)
    (t : ℝ) (z : E×E) : E×E :=
  let u := -r • pairForce μ F r x (G t) z
  ((deriv G t).1 • u,(deriv G t).2 • u)

/-- Local existence and trajectory uniqueness for the actual two-row gain ODE
with manuscript input assumptions, including through gain zero. No stationary
or law-matching premise is needed, and no equality of evolving measures is
claimed. -/
theorem v13_gain_local_flow {U : E → ℝ} {κ a r : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x - fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (x : E)
    (G : ℝ → Gain) (hG : ContDiff ℝ 1 G) (t₀ : ℝ) (hgain : G t₀ ∈ disk)
    (y₀ : E×E) :
    let F := scaledPotential U a
    let μ := gibbs F
    let v := actualVelocity μ F r x G
    ∃ ε > (0:ℝ), (∀ t ∈ Set.Icc (t₀-ε) (t₀+ε), G t ∈ disk) ∧
      ∀ y ∈ Metric.closedBall y₀ (1/2:ℝ),
        ∃ α : ℝ → E×E, α t₀ = y ∧
          (∀ t ∈ Set.Ioo (t₀-ε) (t₀+ε), HasDerivAt α (v t (α t)) t) ∧
          ∀ β : ℝ → E×E, β t₀ = y →
            (∀ t ∈ Set.Ioo (t₀-ε) (t₀+ε), HasDerivAt β (v t (β t)) t) →
            Set.EqOn α β (Set.Ioo (t₀-ε) (t₀+ε)) := by
  intro F μ v
  have hk' : 0 < κ := zero_lt_one.trans_le hk
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr hk') hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let a₀ : ℝ≥0 := ⟨a,ha.le⟩
  have hF : LipschitzWith a₀ (gradient F) :=
    lipschitz_scaled_gradient (hU.differentiable (by norm_num)) hLip a₀
  have hCt (t : ℝ) (y : E×E) (hg : G t ∈ disk) : ContinuousAt (fun t => v t y) t := by
    let j : ℝ → ℝ×(E×E) := fun s => (s,y)
    have hj : ContinuousAt j t := (continuous_id.prodMk continuous_const).continuousAt
    have hv : ContinuousAt (Function.uncurry v) (j t) :=
      gainField_continuousAt μ hF hr x G hG (t,y) hg
    exact hv.comp hj
  have hD : Continuous (deriv G) := by
    have hf := (contDiff_one_iff_fderiv.mp hG).2
    simpa only [fderiv_apply_one_eq_deriv] using hf.clm_apply (continuous_const (y := (1:ℝ)))
  let C : ℝ≥0 := ‖deriv G t₀‖₊ + 1
  let B : ℝ≥0 := ‖v t₀ y₀‖₊ + 1
  let K : ℝ≥0 := 2*‖r‖₊^2*a₀*C
  let S : Set ℝ := {t | G t ∈ disk ∧ ‖deriv G t‖₊ < C ∧ ‖v t y₀‖₊ < B}
  have hSd : ∀ᶠ t in 𝓝 t₀, G t ∈ disk := by
    have hopen : IsOpen disk := by
      change IsOpen {g : Gain | g.1^2+g.2^2 < (1:ℝ)}
      exact isOpen_lt (by fun_prop) continuous_const
    exact hG.continuous.continuousAt (hopen.mem_nhds hgain)
  have hSv : ∀ᶠ t in 𝓝 t₀, ‖deriv G t‖₊ < C :=
    (hD.continuousAt.nnnorm).eventually_lt continuousAt_const (by dsimp [C]; exact lt_add_one _)
  have hSb : ∀ᶠ t in 𝓝 t₀, ‖v t y₀‖₊ < B :=
    (hCt t₀ y₀ hgain).nnnorm.eventually_lt continuousAt_const
      (by dsimp [B]; exact lt_add_one _)
  have hS : S ∈ 𝓝 t₀ := hSd.and (hSv.and hSb)
  have hL (t : ℝ) (ht : t ∈ S) : LipschitzWith K (v t) := by
    apply (v13_gainField_space_uniform hk ha hr hr1 hU hsc hLip x₀ hmode x ht.1
      (deriv G t)).weaken
    exact mul_le_mul_of_nonneg_left ht.2.1.le zero_le
  have hC (y : E×E) : ContinuousOn (fun t => v t y) S :=
    fun t ht => (hCt t y ht.1).continuousWithinAt
  have hB (t : ℝ) (ht : t ∈ S) : ‖v t y₀‖ ≤ B := by exact_mod_cast ht.2.2.le
  obtain ⟨ε,hε,hSub,hsol⟩ := local_ode_on_initial_ball v t₀ y₀ S hS K B hL hC hB
  exact ⟨ε,hε,fun t ht => (hSub ht).1,hsol⟩

end Posterior

end
end ColdStartV13.GainFlow
