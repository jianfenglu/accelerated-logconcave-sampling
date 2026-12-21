import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The derivative of a score pairing against the moving actual law.
This is the differentiation step of v13 Eq. (pair-column), before the
row adjoint converts material score derivatives to the mixed form. -/
namespace ColdStartV13.VisitMaterialPair

open MeasureTheory Set Filter InnerProductSpace
open scoped Topology RealInnerProductSpace

variable {X E A : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

omit [MeasurableSpace X] in
theorem score_pair_deriv (U : ℝ → E) (R : ℝ → A) (L : ℝ → A →L[ℝ] E)
    {du : E} {dr : A} {dL : A →L[ℝ] E} {t : ℝ}
    (hU : HasDerivAt U du t) (hR : HasDerivAt R dr t) (hL : HasDerivAt L dL t) :
    HasDerivAt (fun s => ⟪U s, L s (R s)⟫_ℝ)
      (⟪U t, dL (R t)⟫_ℝ + ⟪du, L t (R t)⟫_ℝ + ⟪U t, L t dr⟫_ℝ) t := by
  refine (hU.inner ℝ (hL.clm_apply hR)).congr_deriv ?_
  rw [inner_add_right]
  ring

variable (ν : Measure X)

/-- Differentiation in the moving law `map (Y t) ν` is performed
against the same fixed starting measure for every parameter. This
retains the entire derivative of the moving observation column. -/
theorem moving_law_score_pair_deriv
    (Y : ℝ → X → X) (U dU : ℝ → X → E) (R dR : ℝ → X → A)
    (L dL : ℝ → A →L[ℝ] E) {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hY : ∀ s ∈ Ioo a b, AEMeasurable (Y s) ν)
    (hU : ∀ s ∈ Ioo a b, ∀ z, HasDerivAt (fun w => U w (Y w z)) (dU s z) s)
    (hR : ∀ s ∈ Ioo a b, ∀ z, HasDerivAt (fun w => R w (Y w z)) (dR s z) s)
    (hL : ∀ s ∈ Ioo a b, HasDerivAt L (dL s) s)
    (envelope : X → ℝ) (hEnv : Integrable envelope ν)
    (hMeas : ∀ s ∈ Ioo a b, AEStronglyMeasurable
      (fun z => ⟪U s z, L s (R s z)⟫_ℝ) (ν.map (Y s))) :
    let F : ℝ → X → ℝ := fun s z => ⟪U s (Y s z), L s (R s (Y s z))⟫_ℝ
    let G : ℝ → X → ℝ := fun s z =>
      ⟪U s (Y s z), dL s (R s (Y s z))⟫_ℝ +
      ⟪dU s z, L s (R s (Y s z))⟫_ℝ + ⟪U s (Y s z), L s (dR s z)⟫_ℝ
    Integrable (F t) ν →
    AEStronglyMeasurable (G t) ν →
    (∀ᵐ z ∂ν, ∀ s ∈ Ioo a b, ‖G s z‖ ≤ envelope z) →
    HasDerivAt (fun s => ∫ z, ⟪U s z, L s (R s z)⟫_ℝ ∂(ν.map (Y s)))
      (∫ z, G t z ∂ν) t := by
  intro F G hInt hGM hDom
  have hn := isOpen_Ioo.mem_nhds ht
  have hFM : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) ν := by
    filter_upwards [hn] with s hs using (hMeas s hs).comp_aemeasurable (hY s hs)
  have hd : ∀ z, ∀ s ∈ Ioo a b, HasDerivAt (fun w => F w z) (G s z) s :=
    fun z s hs => score_pair_deriv _ _ _ (hU s hs z) (hR s hs z) (hL s hs)
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn hFM hInt hGM
    hDom hEnv (ae_of_all _ hd)).2
  apply hdiff.congr_of_eventuallyEq
  filter_upwards [hn] with s hs
  exact integral_map (hY s hs) (hMeas s hs)

end ColdStartV13.VisitMaterialPair
