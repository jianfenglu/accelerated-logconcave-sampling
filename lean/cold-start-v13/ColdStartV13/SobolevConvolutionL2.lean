import ColdStartV13.WeakSquareRootMollifier
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Normalized compact mollification in Haar L²

The usual L² translation continuity is combined with Jensen and Fubini.
No continuity of the function being mollified is required.
-/

namespace ColdStartV13.SobolevConvolutionL2

open MeasureTheory Filter Set DomAddAct
open scoped ENNReal NNReal Topology Convolution

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

local notation "𝓁" => (volume : Measure E)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Squared norm of a function in extended-real integral form. -/
def energy (μ : Measure E) (u : E → F) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖u x‖^2) ∂μ

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [NormedSpace ℝ F] [CompleteSpace F] in
theorem eLpNorm_two_energy {μ : Measure E} {u : E → F}
    (h : AEStronglyMeasurable u μ) : eLpNorm u 2 μ = (energy μ u) ^ (1/2:ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) h]
  norm_num only [ENNReal.toReal_ofNat]
  congr 1
  apply lintegral_congr
  intro x
  change ‖u x‖ₑ ^ (2:ℝ) = _
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast,
    ← show ENNReal.ofReal ‖u x‖ = ‖u x‖ₑ by simp,
    ← ENNReal.ofReal_pow (norm_nonneg (u x))]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [NormedSpace ℝ F] [CompleteSpace F] in
theorem energy_eq_eLpNorm_two {μ : Measure E} {u : E → F}
    (h : AEStronglyMeasurable u μ) : energy μ u = eLpNorm u 2 μ ^ (2:ℕ) := by
  rw [eLpNorm_two_energy h,← ENNReal.rpow_natCast (n := 2),← ENNReal.rpow_mul]
  norm_num

set_option maxHeartbeats 700000 in
omit [NormedSpace ℝ F] [CompleteSpace F] in
private theorem translate_energy_radius {u : E → F} (hu : MemLp u 2 𝓁)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ z : E, ‖z‖ < r → energy 𝓁 (fun x => u (x-z)-u x) ≤ ENNReal.ofReal δ := by
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let f := hu.toLp u
  let g := fun z : E => (DomAddAct.mk (-z) +ᵥ f)-f
  have hg : Continuous g := ((DomAddAct.continuous_mk.comp continuous_neg).vadd continuous_const).sub continuous_const
  obtain ⟨r,hr,hgr⟩ := Metric.continuousAt_iff.mp hg.continuousAt (Real.sqrt δ) (Real.sqrt_pos.2 hδ)
  have hg0 : g 0 = 0 := by simp [g]
  refine ⟨r,hr,fun z hz => ?_⟩
  have hz' : dist z (0:E) < r := by simpa only [dist_zero_right] using hz
  have hh : ‖g z‖ < Real.sqrt δ := by
    simpa only [hg0,dist_zero_right] using hgr hz'
  have hmp : MeasurePreserving (fun x => x-z) 𝓁 𝓁 := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right 𝓁 (-z)
  have htr : MemLp (fun x => u (x-z)-u x) 2 𝓁 := (hu.comp_measurePreserving hmp).sub hu
  have hEq : (g z : E → F) =ᵐ[𝓁] (fun x => u (x-z)-u x) := by
    have hEq₁ := DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk (-z)) f
    have hEq₂ := hmp.quasiMeasurePreserving.ae_eq_comp hu.coeFn_toLp
    filter_upwards [Lp.coeFn_sub (DomAddAct.mk (-z) +ᵥ f) f,hEq₁,hEq₂,hu.coeFn_toLp] with x h₁ h₂ h₃ h₄
    rw [h₁]
    change ((DomAddAct.mk (-z) +ᵥ f : Lp F 2 𝓁) : E → F) x - f x = _
    rw [h₂]
    have hshift : DomAddAct.mk.symm (DomAddAct.mk (-z)) +ᵥ x = x-z := by
      change -z + x = x-z
      rw [add_comm,← sub_eq_add_neg]
    rw [hshift]
    exact congrArg₂ (· - ·) h₃ h₄
  have hn : ‖g z‖ = (eLpNorm (fun x => u (x-z)-u x) 2 𝓁).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae hEq]
  have hlt : eLpNorm (fun x => u (x-z)-u x) 2 𝓁 < ENNReal.ofReal (Real.sqrt δ) := by
    rwa [← ENNReal.toReal_lt_toReal htr.eLpNorm_ne_top ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),← hn]
  rw [energy_eq_eLpNorm_two htr.aestronglyMeasurable,← Real.sq_sqrt hδ.le,ENNReal.ofReal_pow (Real.sqrt_nonneg _) ]
  exact pow_le_pow_left' hlt.le 2

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [CompleteSpace F] in
private theorem jensen_squared {ν : Measure E} [IsProbabilityMeasure ν]
    {f : E → F} (hf : MemLp f 2 ν) :
    ‖∫ x, f x ∂ν‖^2 ≤ ∫ x, ‖f x‖^2 ∂ν := by
  have hi : Integrable f ν := hf.integrable (by norm_num)
  have hI : Integrable (fun x => ‖f x‖^2) ν :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hJ := (convexOn_pow (𝕜 := ℝ) 2).map_integral_le
    (continuous_pow 2).continuousOn isClosed_Ici
    (Eventually.of_forall fun x => norm_nonneg (f x)) hi.norm hI
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm f) 2).trans hJ

/-- Averaging translations by any probability supported at the desired
small radius converges in genuine Haar L². The domination by a finite
multiple of Haar gives Bochner integrability on every fibre. -/
theorem small_radius_average_L2 {u : E → F} (hu : MemLp u 2 𝓁)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ (ν : Measure E) [IsProbabilityMeasure ν] {C : ℝ≥0∞},
      C ≠ ∞ → ν ≤ C • 𝓁 → (∀ᵐ z ∂ν, ‖z‖ < r) →
      energy 𝓁 (fun x => (∫ z, u (x-z) ∂ν)-u x) ≤ ENNReal.ofReal δ := by
  obtain ⟨r,hr,hR⟩ := translate_energy_radius hu hδ
  refine ⟨r,hr,fun ν _ C hC hν hνr => ?_⟩
  let Δ := fun x z : E => u (x-z)-u x
  have hΔ (x : E) : MemLp (Δ x) 2 ν := by
    have hm := (𝓁).measurePreserving_sub_left x
    have ht : MemLp (fun z => u (x-z)) 2 ν :=
      (hu.comp_measurePreserving hm).of_measure_le_smul hC hν
    exact ht.sub (memLp_const (u x))
  let Ψ := fun x z => ENNReal.ofReal (‖Δ x z‖^2)
  have hΨ : AEMeasurable (Function.uncurry Ψ) ((𝓁).prod ν) :=
    (((hu.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_of_right_invariant 𝓁 ν)).sub
      hu.aestronglyMeasurable.comp_fst).norm.pow 2).aemeasurable.ennreal_ofReal
  calc
    energy 𝓁 (fun x => (∫ z, u (x-z) ∂ν)-u x) ≤ ∫⁻ x, ∫⁻ z, Ψ x z ∂ν ∂𝓁 := by
      apply lintegral_mono
      intro x
      have ht : MemLp (fun z => u (x-z)) 2 ν :=
        (hu.comp_measurePreserving ((𝓁).measurePreserving_sub_left x)).of_measure_le_smul hC hν
      have hi := ht.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
      have hco : (∫ z, Δ x z ∂ν) = (∫ z, u (x-z) ∂ν)-u x := by
        rw [show Δ x = fun z => u (x-z)-u x by rfl,integral_sub hi (integrable_const _),
          integral_const,probReal_univ,one_smul]
      change ENNReal.ofReal (‖(∫ z, u (x-z) ∂ν)-u x‖^2) ≤
        ∫⁻ z, ENNReal.ofReal (‖Δ x z‖^2) ∂ν
      rw [← hco,← ofReal_integral_eq_lintegral_ofReal
        ((memLp_two_iff_integrable_sq_norm (hΔ x).aestronglyMeasurable).1 (hΔ x))
        (Eventually.of_forall fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (jensen_squared (hΔ x))
    _ = ∫⁻ z, ∫⁻ x, Ψ x z ∂𝓁 ∂ν := lintegral_lintegral_swap hΨ
    _ ≤ ∫⁻ _ : E, ENNReal.ofReal δ ∂ν :=
      lintegral_mono_ae (hνr.mono fun z hz => hR z hz)
    _ = ENNReal.ofReal δ := by simp

end

end ColdStartV13.SobolevConvolutionL2
