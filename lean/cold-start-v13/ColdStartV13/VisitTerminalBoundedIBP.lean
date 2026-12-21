import ColdStartV13.VisitTerminalTestedScore
namespace ColdStartV13.VisitTerminalBoundedIBP
open Set MeasureTheory
open ColdStartV13.VisitNativeDensityIBP ColdStartV13.RelativeDeBruijn
noncomputable section
variable {A S : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
 [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup S] [NormedSpace ℝ S]
 [MeasurableSpace S] [BorelSpace S]
/-- Only first moments of the raw mark and of the physical read are needed for
the bounded C¹ test class. Conditional-score/IBP hypotheses and individual test
integrability obligations are both discharged. -/
theorem tested (m : Measure A) [m.IsAddHaarMeasure] (p : A→ℝ) (hpos : ∀x,0<p x)
    (hp : Differentiable ℝ p) [IsFiniteMeasure (densityLaw m p)]
    (T : A→L[ℝ]S) (u:A) (φ:S→ℝ) (hφ : ContDiff ℝ 1 φ) (K : ℝ) (hK : ∀x,‖φ x‖≤K ∧ ‖fderiv ℝ φ x‖≤K)
    (base Z : A→ℝ) (hZ : Integrable Z (densityLaw m p)) (hB : Integrable base (densityLaw m p))
    (hz : ∀x,Z x=fderiv ℝ (Real.log ∘ p) x u+base x) :
    let μ := densityLaw m p
    (∫x,fderiv ℝ φ (T x) (T u) ∂μ) =
    (∫x,φ (T x)*base x ∂μ)-(∫x,φ (T x)*μ[Z | (inferInstance : MeasurableSpace S).comap T] x ∂μ) := by
  intro μ
  let L := fun x=>fderiv ℝ (Real.log ∘ p) x u
  have hEq : Z=fun x=>L x+base x := funext hz
  have hL : Integrable L μ := by
    have hsub : Z-base=L := funext (fun x=>by change Z x-base x=L x; rw [hz x]; exact add_sub_cancel_right _ _)
    exact hsub ▸ hZ.sub hB
  have hφm := (hφ.continuous.comp T.continuous).aestronglyMeasurable (μ:=μ)
  have hφb : ∀ᵐx ∂μ,‖φ (T x)‖≤K := Filter.Eventually.of_forall (fun x=>(hK _).1)
  have hφI : Integrable (φ ∘ T) μ := memLp_one_iff_integrable.mp (MemLp.of_bound hφm K hφb)
  have hD := hφ.continuous_fderiv (by norm_num)
  have hd : Integrable (fun x=>fderiv ℝ φ (T x) (T u)) μ := by
    apply memLp_one_iff_integrable.mp
    apply MemLp.of_bound (C:=K*‖T u‖)
    · exact ((ContinuousLinearMap.apply ℝ ℝ (T u)).continuous.comp (hD.comp T.continuous)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun x=>((fderiv ℝ φ (T x)).le_opNorm (T u)).trans
        (mul_le_mul_of_nonneg_right (hK _).2 (norm_nonneg _)))
  have H := VisitTerminalTestedScore.projected m p hpos hp T u φ (hφ.differentiable (by norm_num)) base
  change Integrable (fun x=>L x+base x) μ → _ at H
  rw [←hEq] at H
  exact H hZ hφI (hL.bdd_mul hφm hφb) (hB.bdd_mul hφm hφb) hd
end
end ColdStartV13.VisitTerminalBoundedIBP
#print axioms ColdStartV13.VisitTerminalBoundedIBP.tested
