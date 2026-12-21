import ColdStartV13.VisitFreshSkewBounds
import ColdStartV13.VisitFreshVectorWork
open Set MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
namespace ColdStartV13.VisitFreshCenteredSkew
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Exact centering of the second skew force, using invariance of the very
same selected orbit. Lipschitz continuity plus this identity give a bound
independent of the entering center, even though Q(0) is not bounded. -/
theorem centered (Q₀ : E) (Q : E→E) {L : ℝ≥0} (hL : LipschitzWith L Q)
    (M : E→E→L[ℝ]E) (c : ℝ) (hc : 0<c) (k : ℝ) (hM : ∀ w, ‖M w‖≤k) :
    let γ := stdGaussian E
    let Γ := γ.prod γ
    let V := fun p : E×E=>c • (M p.1 p.2,Q₀-Q p.1)
    Continuous V → ∀ Ψ : ℝ→(E×E)→E×E, (∀ z,Ψ 0 z=z) →
      ContinuousOn (fun p : ℝ×(E×E)=>Ψ p.1 p.2) (Icc (0:ℝ) 1 ×ˢ univ) →
      (∀ t∈Icc (0:ℝ) 1, MeasurePreserving (Ψ t) Γ Γ) →
      (∀ t∈Icc (0:ℝ) 1, ∀ z,HasDerivAt (fun u=>Ψ u z) (V (Ψ t z)) t) →
      (∫ w,Q w ∂γ)=Q₀ ∧ (∀ w, ‖Q₀-Q w‖≤L*((∫ z : E,‖z‖ ∂γ)+‖w‖)) ∧
      ∀ z : E×E, ‖V z‖≤c*(k*‖z‖+L*((∫ z : E,‖z‖ ∂γ)+‖z‖)) := by
  intro γ Γ V hV Ψ h0 hJ hpres hd
  have hid : Integrable (id : E→E) γ := IsGaussian.integrable_id
  have hrad : Integrable (fun z : E=>‖z‖) γ := hid.norm
  have hQ : Integrable Q γ := by
    apply ((integrable_const (μ:=γ) ‖Q 0‖).add (hrad.const_mul (L:ℝ))).mono' hL.continuous.aestronglyMeasurable
    filter_upwards with w
    have h := hL.norm_sub_le w 0
    rw [sub_zero] at h
    exact (norm_le_norm_add_norm_sub' (Q w) (Q 0)).trans (add_le_add_right h _)
  have hZ := (VisitFreshVectorWork.work Γ V hV Ψ h0 hJ hpres hd
    (Prod.snd : E×E→E) contDiff_snd (hid.comp_snd γ))
  have hJv : (fun z : E×E=>fderiv ℝ (Prod.snd : E×E→E) z (V z)) =
      fun z=>c • (Q₀-Q z.1) := by funext z; rw [fderiv_snd]; rfl
  rw [hJv] at hZ
  have hz := hZ (((integrable_const Q₀).sub (hQ.comp_fst γ)).smul c)
  rw [integral_smul,smul_eq_zero] at hz
  have hz' := hz.resolve_left hc.ne'
  rw [integral_sub (integrable_const _) (hQ.comp_fst γ),integral_const,probReal_univ,one_smul,
    integral_fun_fst,probReal_univ,one_smul,sub_eq_zero] at hz'
  have hcent (w : E) : ‖Q₀-Q w‖≤L*((∫ z : E,‖z‖ ∂γ)+‖w‖) := by
    have h := norm_integral_le_integral_norm (μ:=γ) (fun z=>Q z-Q w)
    rw [integral_sub hQ (integrable_const _),integral_const,probReal_univ,one_smul,←hz'] at h
    apply h.trans
    have hh : (∫ z, ‖Q z-Q w‖ ∂γ) ≤ ∫ z : E, (L:ℝ)*(‖z‖+‖w‖) ∂γ := by
      apply integral_mono ((hQ.sub (integrable_const _)).norm) ((hrad.add (integrable_const _)).const_mul _)
      intro z;exact (hL.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) L.coe_nonneg)
    rw [integral_const_mul,integral_add hrad (integrable_const _),integral_const,probReal_univ,one_smul] at hh
    exact hh
  refine ⟨hz'.symm,hcent,fun z=>?_⟩
  rw [show ‖V z‖=c*max ‖M z.1 z.2‖ ‖Q₀-Q z.1‖ by dsimp only [V]; rw [norm_smul,Real.norm_of_nonneg hc.le,Prod.norm_def]]
  apply mul_le_mul_of_nonneg_left _ hc.le
  have hk := (norm_nonneg _).trans (hM z.1)
  apply max_le
  · apply le_trans ((M z.1).le_opNorm _)
    apply le_trans (mul_le_mul (hM z.1) (norm_snd_le z) (norm_nonneg _) hk)
    exact le_add_of_nonneg_right (by positivity)
  · apply le_trans (hcent z.1)
    exact (mul_le_mul_of_nonneg_left (add_le_add_right (norm_fst_le z) _) L.coe_nonneg).trans
      (le_add_of_nonneg_left (mul_nonneg hk (norm_nonneg _)))
#print axioms centered
end
end ColdStartV13.VisitFreshCenteredSkew
