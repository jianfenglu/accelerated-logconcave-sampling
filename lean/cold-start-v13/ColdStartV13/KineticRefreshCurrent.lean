import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Function.L2Space

/-! The actual independent OU momentum refresh scales the physical current. -/
namespace ColdStartV13.KineticRefreshCurrent
open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open scoped ENNReal
noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem inner_integrable (μ : Measure Ω) {x y : Ω→E}
    (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) :
    Integrable (fun z => inner ℝ (x z) (y z)) μ := by
  have h := L2.integrable_inner (𝕜:=ℝ) (hx.toLp x) (hy.toLp y)
  exact h.congr <| (hx.coeFn_toLp.and hy.coeFn_toLp).mono
    (fun z ⟨h1,h2⟩ => by change inner ℝ (hx.toLp x z) (hy.toLp y z) = _; rw [h1,h2])

/-- The physical independent Gaussian momentum refresh multiplies the
cross current by r=(1+ξ)⁻¹ᐟ² exactly, with L² ensuring Fubini. -/
theorem current_after_refresh_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d W : Ω→E} (hd : MemLp d 2 μ) (hW : MemLp W 2 μ) (ξ : ℝ) :
    (∫ z : Ω×E, inner ℝ (d z.1)
      ( (Real.sqrt (1+ξ))⁻¹ • (W z.1+Real.sqrt ξ • z.2)) ∂(μ.prod (stdGaussian E))) =
       (Real.sqrt (1+ξ))⁻¹ * ∫ z, inner ℝ (d z) (W z) ∂μ := by
  let γ := stdGaussian E
  let P := μ.prod γ
  let r := (Real.sqrt (1+ξ))⁻¹
  let a := Real.sqrt ξ
  let f := fun z : Ω×E => inner ℝ (d z.1) (W z.1+a • z.2)
  have hg : MemLp (Prod.snd : Ω×E→E) 2 P :=
    (show MemLp (id : E→E) 2 γ from IsGaussian.memLp_two_id).comp_snd μ
  have hi : Integrable f P := inner_integrable P (hd.comp_fst γ)
    ((hW.comp_fst γ).add (hg.const_smul a))
  have hMean (w : Ω) : ∫ z, f (w,z) ∂γ = inner ℝ (d w) (W w) := by
    have hg' : Integrable (fun z : E => z) γ := IsGaussian.integrable_id
    have h : Integrable (fun z : E => W w+a • z) γ :=
      (integrable_const (W w)).add (hg'.smul a)
    change (∫ z : E, inner ℝ (d w) (W w+a • z) ∂γ) = _
    have ha : Integrable (fun z : E => a • z) γ := hg'.smul a
    have hInt : (∫ z : E, a • z ∂γ) = 0 := by
      have H : (∫ z : E, a • z ∂γ) = a • (∫ z : E, z ∂γ) := integral_smul _ _
      rw [H,integral_id_stdGaussian,smul_zero]
    rw [integral_inner (𝕜:=ℝ) h (d w),integral_add (integrable_const (W w)) ha,
      hInt,add_zero,integral_const,probReal_univ,one_smul]
  have hEq : (fun z : Ω×E => inner ℝ (d z.1) (r • (W z.1+a • z.2))) = fun z => r*f z := by
    funext z
    rw [real_inner_smul_right]
  change (∫ z : Ω×E, inner ℝ (d z.1) (r • (W z.1+a • z.2)) ∂P) = _
  rw [hEq,integral_const_mul,integral_prod _ hi]
  simp_rw [hMean]
  rfl

/-- Exact normalized current relation used before the physical averaged
scalar recurrence, for actual endpoint displacements and both actual
momenta on the pre-refresh realization. -/
theorem physical_current_difference (μ : Measure Ω) [IsProbabilityMeasure μ]
    {dZ dB W P : Ω→E} (hdZ : MemLp dZ 2 μ) (hW : MemLp W 2 μ)
    {ξ b ell : ℝ} (hξ : 0 ≤ ξ) (hb : 0 < b) (hℓ : 0 < ell) :
    let r := (Real.sqrt (1+ξ))⁻¹
    let Qplus := (∫ z : Ω×E, inner ℝ (dZ z.1)
      (r • (W z.1+Real.sqrt ξ • z.2)) ∂(μ.prod (stdGaussian E)))/ell
    let Q := (∫ z, inner ℝ (dB z) (P z) ∂μ)/ell
    ell/b*(r⁻¹*Qplus-Q) =
      ((∫ z, inner ℝ (dZ z) (W z) ∂μ)-(∫ z, inner ℝ (dB z) (P z) ∂μ))/b := by
  dsimp only
  rw [current_after_refresh_eq μ hdZ hW ξ]
  have hr : 0 < Real.sqrt (1+ξ) := by positivity
  field_simp [hr.ne',hb.ne',hℓ.ne']

end
end ColdStartV13.KineticRefreshCurrent

#print axioms ColdStartV13.KineticRefreshCurrent.current_after_refresh_eq
#print axioms ColdStartV13.KineticRefreshCurrent.physical_current_difference
