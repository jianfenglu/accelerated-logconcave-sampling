import ColdStartV13.VisitStackPolynomialLogTransport
import ColdStartV13.VisitTransportedDensityRatio

namespace ColdStartV13.VisitStackNativeDensityRatios
open MeasureTheory Real ContinuousLinearMap
open ColdStartV13.RelativeDeBruijn ColdStartV13.VisitTransportedDensityRatio
open ColdStartV13.VisitStackFiniteJetEnvelope ColdStartV13.VisitStackAllLogJacobian
open ColdStartV13.VisitStackPolynomialLogTransport
open scoped ContDiff NNReal
noncomputable section

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S]

/-- Full relative derivative bounds on the actual observed Haar
density, from the corresponding actual incoming log-density. The
two Lipschitz constants follow from the same exact chart jet bounds. -/
theorem actual_density (ν : Measure S) [ν.IsAddHaarMeasure]
    (g : S→ℝ) (hg : ContDiff ℝ ω g) (e : S≃S)
    (hE : ContDiff ℝ ω e) (hI : ContDiff ℝ ω e.symm)
    {n m : ℕ} (hP : PolyJets g n m) (hB : Bounded e (n+1))
    (hBi : Bounded e.symm (n+1)) :
    let ψ : S≃ᵐS := ⟨e,hE.continuous.measurable,hI.continuous.measurable⟩
    let f := fun y=>|(fderiv ℝ e.symm y).det| * exp (g (e.symm y))
    (densityLaw ν (fun x=>exp (g x))).map ψ=densityLaw ν f ∧
      ContDiff ℝ ω f ∧ ∃ C≥1,∀ x,‖iteratedFDeriv ℝ n f x‖≤C*(1+‖x‖)^(m*n)*f x := by
  intro ψ f
  obtain ⟨B,hB₀,hBn⟩ := hB
  obtain ⟨Bi,hBi₀,hBin⟩ := hBi
  let K : NNReal := ⟨B,zero_le_one.trans hB₀⟩
  let Ki : NNReal := ⟨Bi,zero_le_one.trans hBi₀⟩
  have hK (x : S) : ‖fderiv ℝ e x‖₊≤K := by
    rw [←NNReal.coe_le_coe,coe_nnnorm,←norm_iteratedFDeriv_one]
    exact hBn 1 le_rfl (by omega) x
  have hKi (x : S) : ‖fderiv ℝ e.symm x‖₊≤Ki := by
    rw [←NNReal.coe_le_coe,coe_nnnorm,←norm_iteratedFDeriv_one]
    exact hBin 1 le_rfl (by omega) x
  have hfL : LipschitzWith K e := lipschitzWith_of_nnnorm_fderiv_le (hE.differentiable (by simp)) hK
  have hiL : LipschitzWith Ki e.symm := lipschitzWith_of_nnnorm_fderiv_le (hI.differentiable (by simp)) hKi
  have hJ : Measurable (fun y=>|(fderiv ℝ e.symm y).det|) :=
    (analytic_det.continuous.comp (hI.continuous_fderiv (by simp))).abs.measurable
  refine ⟨?_,chart_density_ratio g hg e hE hI hfL hiL hP ⟨Bi,hBi₀,hBin⟩⟩
  exact actual_density_map_inverse_chart ν ψ.symm (fderiv ℝ e.symm)
    (fun y=>((hI.differentiable (by simp)) y).hasFDerivAt) hJ
    (fun x=>exp (g x)) hg.continuous.rexp.measurable

#print axioms actual_density
end
end ColdStartV13.VisitStackNativeDensityRatios
