import ColdStartV13.VisitTerminalFirstProjectionActual
import ColdStartV13.VisitTerminalLiteralFirstProjectionFrame

namespace ColdStartV13.VisitTerminalFirstProjectionPaddedActual
open Set Real MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap WithLp
open ColdStartV13.GibbsCurvature
open ColdStartV13.VisitComplementCoordinates
open ColdStartV13.VisitTerminalPaddedFrame
open ColdStartV13.VisitTerminalRankLift
open ColdStartV13.VisitTerminalComplementLift (vec lift twoLift)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal ContDiff
noncomputable section

abbrev Raw (m d : ℕ) := vec (Option (Fin (m+1))×Fin d)
abbrev Space (d : ℕ) := vec (Fin d)

/-- Original finite-p padded first projection. Both observed rows are
the literal physical lift of the selected n and β⁻¹L_p e, and the
discarded covector is the original array score on their orthogonal
complement. The retained Gibbs and standard Gaussian factors are
the original spatial/row references. -/
theorem actual {m d : ℕ} (η : Fin m→ℝ) (i : Fin m)
    (hη : ∑j,(η j)^2≤1/128) {p : ℝ} (hp : 10≤p)
    (P : Measure (Space d×Raw m d)) [IsProbabilityMeasure P]
    (f : Space d×Raw m d→ℝ) (hf : ContDiff ℝ 1 f) (hfP : ∀ z,0<f z)
    (hP : P=densityLaw ((volume : Measure (Space d)).prod (volume : Measure (Raw m d))) f)
    {A a : ℝ} (hA : 0≤A) (ha : 0<a) (hUp : ∀ z,f z≤A*exp (-a*‖z‖^2))
    (V : Space d→ℝ) (hV : ContDiff ℝ 1 V)
    (hI : Integrable (fun y=>exp (-V y)) volume) :
    let n := ncol η i
    let χ := (rho η)⁻¹^2
    let v := (gain p)⁻¹ • L (ldir η) p χ (act η)
    let Q := twoLift (J:=Fin d) n v
    let M := P.map (fun z : Space d×Raw m d=>(z.1,(lift n).adjoint z.2,(lift v).adjoint z.2))
    let R := (gibbs V).prod (stdGaussian (Raw m d))
    let S := (gibbs V).prod ((stdGaussian (Space d)).prod (stdGaussian (Space d)))
    let E₀ := fun z : Space d×Raw m d=>
      (fderiv ℝ (fun w=>log (f (z.1,w))+(1/2)*‖w‖^2) z.2).comp (Complement Q).subtypeL
    ∃ D : ℝ≥0∞, klDiv P R=klDiv M S+D ∧
      D≤ENNReal.ofReal (1/2)*(∫⁻ z,ENNReal.ofReal (‖E₀ z‖^2) ∂P) := by
  intro n χ v Q M R S E₀
  obtain ⟨hQ,hRead⟩ := VisitTerminalLiteralFirstProjectionFrame.actual (d:=d) η i hη hp
  let T := VisitTerminalFirstProjectionReference.read (Y:=Space d) Q hQ
  have hM : (P.map T).fst=M := by
    rw [Measure.fst,Measure.map_map measurable_fst T.measurable]
    congr 1
    funext z
    change (z.1,(Q.adjoint z.2).ofLp)=(z.1,(lift n).adjoint z.2,(lift v).adjoint z.2)
    rw [hRead]
  have h := VisitTerminalFirstProjectionActual.actual Q hQ P f hf hfP hP hA ha hUp V hV hI
  change ∃ D : ℝ≥0∞,klDiv P R=klDiv (P.map T).fst S+D ∧
    D≤ENNReal.ofReal (1/2)*(∫⁻ z,ENNReal.ofReal (‖E₀ z‖^2) ∂P) at h
  rwa [hM] at h

end
end ColdStartV13.VisitTerminalFirstProjectionPaddedActual
#print axioms ColdStartV13.VisitTerminalFirstProjectionPaddedActual.actual
