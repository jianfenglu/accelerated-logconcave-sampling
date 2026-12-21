import ColdStartV13.VisitFreshInitialScore
import ColdStartV13.VisitFreshLocalScore
namespace ColdStartV13.VisitFreshMomentPrices
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A universal one-dimensional number, independent of dimension and chart. -/
def moment (k : ℕ) : ℝ := ∫ z : ℝ, |z|^k ∂gaussianReal 0 1

private theorem power_sum_bound {ι : Type*} [Fintype ι] (f : ι→ℝ) (hf : ∀ i, 0≤f i) (k : ℕ) :
    (1+∑ i, f i)^k ≤ ((Fintype.card ι:ℝ)+1)^k * (1+∑ i, (f i)^k) := by
  classical
  let g : Option ι→ℝ := fun i => i.elim 1 f
  have hg (i) : 0≤g i := by cases i <;> simp [g,hf]
  have hn : (Finset.univ : Finset (Option ι)).Nonempty := ⟨none,Finset.mem_univ _⟩
  obtain ⟨m,hm,hmax⟩ := Finset.univ.exists_max_image g hn
  have he := Finset.univ.sum_le_card_nsmul g (g m) hmax
  have hs : (∑ i, g i) ≤ ((Fintype.card ι:ℝ)+1)*g m := by simpa [nsmul_eq_mul] using he
  have hp := Finset.single_le_sum (f:=fun i => (g i)^k)
    (fun i (_ : i∈Finset.univ) => pow_nonneg (hg i) k) hm
  have h1 := pow_le_pow_left₀ (Finset.sum_nonneg (fun i _=>hg i)) hs k
  rw [mul_pow] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hp (by positivity))
  simpa [Fintype.sum_option,g] using h2

def price (d k : ℕ) : ℝ := ((d:ℝ)+1)^k*(1+(d:ℝ)*moment k)

/-- The true standard Gaussian radial moment is priced by a polynomial in the
dimension, not merely finite or dependent on an unknown posterior moment. -/
theorem scalar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (k : ℕ) :
    ∫ z : E, (1+‖z‖)^k ∂stdGaussian E ≤ price (Module.finrank ℝ E) k := by
  classical
  let d := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  let γ := gaussianReal 0 1
  let ν := Measure.pi (fun _ : Fin d => γ)
  let F := fun x : Fin d → ℝ => ∑ i, x i • b i
  have hF : Measurable F := Finset.measurable_sum _ (fun _ _ => by fun_prop)
  have hmap : ν.map F=stdGaussian E := rfl
  have ihm : Integrable (fun z : ℝ=>|z|^k) γ := by
    simpa [Real.norm_eq_abs] using (IsGaussian.memLp_id γ (k:ℝ≥0∞) (by simp)).integrable_norm_pow'
  have hi (i : Fin d) : Integrable (fun z : Fin d→ℝ => |z i|^k) ν :=
    integrable_comp_eval (μ:=fun _ : Fin d=>γ) (i:=i) ihm
  have he (i : Fin d) : (∫ z : Fin d→ℝ, |z i|^k ∂ν)=moment k :=
    integral_comp_eval (μ:=fun _ : Fin d=>γ) (i:=i) ihm.aestronglyMeasurable
  have calcNorm (z : Fin d→ℝ) : ‖F z‖≤∑ i, |z i| := by
    simpa [F,norm_smul,b.orthonormal.norm_eq_one,Real.norm_eq_abs] using
      (norm_sum_le Finset.univ (fun i=>z i • b i))
  rw [←hmap,integral_map hF.aemeasurable (by fun_prop)]
  calc
    _ ≤ ∫ z : Fin d→ℝ, ((d:ℝ)+1)^k * (1+∑ i,|z i|^k) ∂ν := by
      apply integral_mono_of_nonneg
      · filter_upwards with z; positivity
      · exact ((integrable_const _).add (integrable_finsetSum _ (fun i _=>hi i))).const_mul _
      · filter_upwards with z
        exact (pow_le_pow_left₀ (by positivity) (add_le_add_right (calcNorm z) 1) k).trans
          (by simpa using power_sum_bound (fun i=>|z i|) (fun i=>abs_nonneg _) k)
    _ = price (Module.finrank ℝ E) k := by
      rw [integral_const_mul,integral_add (integrable_const _) (integrable_finsetSum _ (fun i _=>hi i)),
        integral_finsetSum _ (fun i _=>hi i)]
      simp [price,he,d]

/-- The actual max-norm two-noise tape needs at most twice the same polynomial. -/
theorem pair (k : ℕ) :
    ∫ z : E×E, (1+‖z‖)^k ∂(stdGaussian E).prod (stdGaussian E) ≤ 2*price (Module.finrank ℝ E) k := by
  let γ := stdGaussian E
  let R := fun u : E => (1+‖u‖)^k
  have hR : Integrable R γ := VisitFreshAnchoredInterpolation.gaussian_radial_pow γ k
  have h (z : E×E) : (1+‖z‖)^k ≤ R z.1+R z.2 := by
    dsimp [R]
    rw [Prod.norm_def]
    rcases le_total ‖z.1‖ ‖z.2‖ with h|h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  calc _ ≤ ∫ z : E×E,R z.1+R z.2 ∂γ.prod γ := by
         exact integral_mono_of_nonneg (by filter_upwards with z; positivity)
           ((hR.comp_fst γ).add (hR.comp_snd γ)) (ae_of_all _ h)
       _ = 2* ∫ u, R u ∂γ := by
         rw [integral_add (hR.comp_fst γ) (hR.comp_snd γ),integral_fun_fst,integral_fun_snd]
         simp; ring
       _ ≤ _ := by gcongr; exact scalar k

#print axioms scalar
#print axioms pair
end
end ColdStartV13.VisitFreshMomentPrices
