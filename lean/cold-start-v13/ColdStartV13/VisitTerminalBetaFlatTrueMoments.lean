import ColdStartV13.VisitTerminalBetaFlatFreshLaw
import ColdStartV13.VisitTerminalBetaFlatWeakVectorField
import ColdStartV13.VisitTerminalBetaAppendOldGaussianTame
import ColdStartV13.VisitTerminalBetaGaussianDominatedPolynomialL2
import ColdStartV13.VisitTerminalBetaTameLogGradient

namespace ColdStartV13.VisitTerminalBetaFlatTrueMoments
open Real MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped ENNReal
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitTerminalComplementLift (vec lift)
open ColdStartV13.VisitTerminalBetaFlatWeakFrame (Tape line)
open ColdStartV13.VisitTerminalBetaFlatWeakVectorField (field pin)
open ColdStartV13.VisitTerminalBetaRowNormal (betaSpeed)
open ColdStartV13.VisitTerminalBetaGaussianMassMeasure (HasGaussianMass)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitComplementDensity (pairDensity)
noncomputable section

variable {I J Y : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- The native old signed beta mark and raw velocity are integrable
on the same literal old Haar×fresh Gaussian probability. All analytical
moments come from the true old Tame ratio, never a uniform conditional
hypothesis or a substitute field. -/
theorem actual (m : Measure (Y×vec (I×J))) (hm : HasGaussianMass m)
    (f : Y×vec (I×J)→ℝ) (hf : TameRatio f 1) [IsFiniteMeasure (densityLaw m f)]
    (l e : vec I) (b : ℝ) :
    let μ := (densityLaw m f).prod (stdGaussian (vec J))
    let R := line (Y:=Y) (J:=J) (betaSpeed e (e-l) b)
    let Z := fun x : Tape Y I J=>field f x l-(b^2)⁻¹ • field f x (e-l)
    Integrable (fun x=>x) μ ∧ Integrable R μ ∧ MemLp Z 2 μ := by
  intro μ R Z
  let ν : Measure (Tape Y I J) := m.prod (volume : Measure (vec J))
  let p := pairDensity (E:=vec J) f
  obtain ⟨hf₀,hfC,K,hK,hD⟩ := VisitTerminalBetaTameLogGradient.actual f hf
  have hP : μ=densityLaw ν p :=
    VisitTerminalBetaFlatFreshLaw.actual m f hf.1.continuous.measurable (fun x=>(hf₀ x).le)
  have hν : HasGaussianMass ν :=
    VisitTerminalBetaGaussianMassMeasure.prod _ _ hm VisitTerminalBetaGaussianMassMeasure.haar
  have hp := VisitTerminalBetaAppendOldGaussianTame.source (E:=vec J) f hf
  obtain ⟨hpC,C,L,c,a,B,hC,hL,hc,ha,hB,hUp,hLo,hDer⟩ := hp
  have hp₀ (x : Tape Y I J) : 0≤p x := (mul_pos hL (exp_pos _)).le.trans (hLo x)
  have hId : MemLp (fun x : Tape Y I J=>x) 2 μ := by
    rw [hP]
    have H : Continuous (fun x : Tape Y I J=>x) := continuous_id
    exact VisitTerminalBetaGaussianDominatedPolynomialL2.actual ν hν p
      hpC.continuous.measurable hp₀ hC hc hUp (fun x : Tape Y I J=>x) 1
      (K:=1) (by norm_num) H.aestronglyMeasurable H.aestronglyMeasurable (fun x=>by
        simp only [one_mul,pow_one]
        linarith)
  have hR : MemLp R 2 μ := hId.continuousLinearMap_comp R
  have hpField (r : vec I) : MemLp (fun x : Tape Y I J=>field f x r) 2 μ := by
    let B := pin (Y:=Y) (J:=J) r
    let A := (lift (J:=J) r).adjoint
    have hD0 : Continuous (fun x : Tape Y I J=>
        (fderiv ℝ (log ∘ f) x.1).comp B) :=
      (((hfC.continuous_fderiv (by norm_num)).comp continuous_fst).clm_comp continuous_const)
    have hF : Continuous (fun x : Tape Y I J=>field f x r) := by
      exact ((ContinuousLinearMap.adjoint.continuous.comp hD0).clm_apply continuous_const).add
        (A.continuous.comp (continuous_snd.comp continuous_fst))
    rw [hP]
    refine VisitTerminalBetaGaussianDominatedPolynomialL2.actual ν hν p
      hpC.continuous.measurable hp₀ hC hc hUp
      (fun x : Tape Y I J=>field f x r) 1 (K:=K*‖B‖+‖A‖)
      (add_nonneg (mul_nonneg hK B.opNorm_nonneg) A.opNorm_nonneg)
      hF.aestronglyMeasurable hF.aestronglyMeasurable ?_
    intro x
    simpa only [pow_one] using VisitTerminalBetaFlatWeakVectorField.gradient_growth f r hK hD x
  refine ⟨hId.integrable (by norm_num),hR.integrable (by norm_num),?_⟩
  exact (hpField l).sub ((hpField (e-l)).const_smul ((b^2)⁻¹))

end
end ColdStartV13.VisitTerminalBetaFlatTrueMoments
#print axioms ColdStartV13.VisitTerminalBetaFlatTrueMoments.actual
