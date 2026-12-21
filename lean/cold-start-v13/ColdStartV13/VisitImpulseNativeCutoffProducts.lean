import ColdStartV13.VisitImpulseNativeCutoffPort
import Mathlib.MeasureTheory.Function.L2Space

namespace ColdStartV13.VisitImpulseNativeCutoffProducts
open MeasureTheory ContinuousLinearMap
open scoped ContDiff
noncomputable section
variable {Y B : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y] {L : Measure Y}

private theorem product (Q : B→L[ℝ]Y) (φ : Y→ℝ) (hφ : ContDiff ℝ 1 φ)
    (A : Y→(B→L[ℝ]ℝ)) (hA : MemLp A 2 L) (V : Y→B) (hV : MemLp V 2 L)
    (J : Y→B→L[ℝ]B) {N : ℝ} (hN : 0≤N) (hJ : ∀ y,‖J y‖≤N)
    (hPort : ∀ y,fderiv ℝ φ y (Q (V y))=A y (J y (V y))) :
    Integrable (fun y=>fderiv ℝ φ y (Q (V y))) L := by
  have hDφ : AEStronglyMeasurable (fderiv ℝ φ) L :=
    (hφ.continuous_fderiv (by norm_num)).aestronglyMeasurable
  have hQV : AEStronglyMeasurable (fun y=>Q (V y)) L :=
    Q.continuous.comp_aestronglyMeasurable hV.aestronglyMeasurable
  have hEval : Continuous (fun p : (Y→L[ℝ]ℝ)×Y=>p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hM : AEStronglyMeasurable (fun y=>fderiv ℝ φ y (Q (V y))) L :=
    hEval.comp_aestronglyMeasurable (hDφ.prodMk hQV)
  have h₁ := (memLp_two_iff_integrable_sq_norm hA.aestronglyMeasurable).mp hA
  have h₂ := (memLp_two_iff_integrable_sq_norm hV.aestronglyMeasurable).mp hV
  refine ((h₁.add h₂).const_mul N).mono' hM (ae_of_all _ fun y=>?_ )
  rw [hPort]
  calc
    _≤ ‖A y‖*‖J y (V y)‖:=(A y).le_opNorm _
    _≤ ‖A y‖*(N*‖V y‖):=mul_le_mul_of_nonneg_left
      (((J y).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hJ y) (norm_nonneg _))) (norm_nonneg _)
    _≤N*(‖A y‖^2+‖V y‖^2):=by
      rw [show ‖A y‖*(N*‖V y‖)=N*(‖A y‖*‖V y‖) by ring]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖A y‖-‖V y‖)]) hN

/-- Sufficient L² products for the actual finite-dimensional skew
cutoff. There is no bound on the cutoff's full gradient. Only its
tested physical pair directions enter through the exact lag port. -/
theorem tested (Q : B→L[ℝ]Y) (φ : Y→ℝ) (hφ : ContDiff ℝ 1 φ)
    (A : Y→(B→L[ℝ]ℝ)) (hA : MemLp A 2 L)
    (J : Y→B→L[ℝ]B) {N : ℝ} (hN : 0≤N) (hJ : ∀ y,‖J y‖≤N)
    (hPort : ∀ y v,fderiv ℝ φ y (Q v)=A y (J y v))
    (V S : Y→B) (hV : MemLp V 2 L) (hS : MemLp S 2 L) :
    Integrable (fun y=>fderiv ℝ φ y (Q (V y-S y))) L ∧
      Integrable (fun y=>fderiv ℝ φ y (Q (S y))) L := by
  exact ⟨product Q φ hφ A hA (V-S) (hV.sub hS) J hN hJ (fun y=>hPort y _),
    product Q φ hφ A hA S hS J hN hJ (fun y=>hPort y _)⟩

theorem cutoff_entry {L : Measure Y} [IsFiniteMeasure L]
    (Q : B→L[ℝ]Y) (φ : Y→ℝ) (hφ : ContDiff ℝ 1 φ)
    (A : Y→(B→L[ℝ]ℝ)) (hA : MemLp A 2 L)
    (J : Y→B→L[ℝ]B) {N : ℝ} (hN : 0≤N) (hJ : ∀ y,‖J y‖≤N)
    (hPort : ∀ y v,fderiv ℝ φ y (Q v)=A y (J y v))
    (b : B) (k : Y→ℝ) (hk : AEStronglyMeasurable k L) {K : ℝ} (hK : ∀ y,‖k y‖≤K) :
    Integrable (fun y=>fderiv ℝ φ y (Q b)*k y) L := by
  have hV := product (L:=L) Q φ hφ A hA (fun _=>b) (memLp_const b) J hN hJ (fun y=>hPort y b)
  exact hV.mul_bdd hk (ae_of_all _ hK)

end
end ColdStartV13.VisitImpulseNativeCutoffProducts
#print axioms ColdStartV13.VisitImpulseNativeCutoffProducts.tested
#print axioms ColdStartV13.VisitImpulseNativeCutoffProducts.cutoff_entry
