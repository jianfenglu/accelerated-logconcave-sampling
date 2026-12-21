import ColdStartV13.VisitTerminalFirstProjectionFibreEnvelope
import ColdStartV13.VisitTerminalFirstProjectionKLLoss
import ColdStartV13.VisitTerminalDiscardedDensity
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

namespace ColdStartV13.VisitTerminalFirstProjectionActual
open Real MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap WithLp
open ColdStartV13.GibbsCurvature
open ColdStartV13.VisitComplementCoordinates
open ColdStartV13.VisitTerminalFirstProjectionReference (read)
open ColdStartV13.VisitTerminalFirstProjectionScore (insert)
open ColdStartV13.VisitTerminalFirstProjectionNativeRelative (oldPos)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_contDiff stdDensity_pos)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal ContDiff
noncomputable section

variable {Y X E : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The physical first projected entropy loss, retaining precisely
(Y,N,O₁/ₚ), is half the original discarded Eβ score energy at most.
Q is the actual twoLift supplied by the model's normalized (n,L_p e/β).
No fake normalized Gaussian on the ambient complement, no arbitrary
conditional density, and no uniform conditional score integrability. -/
theorem actual (Q : WithLp 2 (X×X)→L[ℝ]E)
    (hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ (WithLp 2 (X×X)))
    (P : Measure (Y×E)) [IsProbabilityMeasure P] (f : Y×E→ℝ)
    (hf : ContDiff ℝ 1 f) (hfP : ∀ z,0<f z)
    (hP : P=densityLaw ((volume : Measure Y).prod (volume : Measure E)) f)
    {C a : ℝ} (hC : 0≤C) (ha : 0<a) (hUp : ∀ z,f z≤C*exp (-a*‖z‖^2))
    (V : Y→ℝ) (hV : ContDiff ℝ 1 V) (hI : Integrable (fun y=>exp (-V y)) volume) :
    let R := (gibbs V).prod (stdGaussian E)
    let rr := (gibbs V).prod ((stdGaussian X).prod (stdGaussian X))
    let T := read (Y:=Y) Q hQ
    let u := fun z : Y×E=>fderiv ℝ (fun n=>log (f (z.1,n))+(1/2)*‖n‖^2) z.2
    let uN := fun z : Y×E=>(u z).comp (Complement Q).subtypeL
    ∃ D : ℝ≥0∞, klDiv P R=klDiv (P.map T).fst rr+D ∧
      D≤ENNReal.ofReal (1/2)*(∫⁻ z,ENNReal.ofReal (‖uN z‖^2) ∂P) := by
  intro R rr T u uN
  let ell := fun z : Y×E=>f z/(oldPos V z.1*stdDensity z.2)
  obtain ⟨hD,hℓ,hℓP,hMark⟩ := VisitTerminalFirstProjectionNativeRelative.actual V hV hI f hf hfP
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hI
  let S := P.map T
  let : IsProbabilityMeasure S :=
    (Measure.isProbabilityMeasure_map_iff T.measurable.aemeasurable).2 inferInstance
  let g := fun z : (Y×(X×X))×Complement Q=>ell (T.symm z)*stdDensity z.2
  have hS : S=densityLaw (rr.prod (volume : Measure (Complement Q))) g :=
    VisitTerminalFirstProjectionLaw.actual (gibbs V) Q hQ P ell hℓ.continuous.measurable (hP.trans hD.symm)
  have hg : Measurable g := ((hℓ.continuous.measurable.comp T.symm.measurable).mul
    (stdDensity_contDiff.continuous.measurable.comp measurable_snd))
  have hgP (z) : 0<g z := mul_pos (hℓP _) (stdDensity_pos _)
  have hgC (s : Y×(X×X)) : ContDiff ℝ 1 (fun n : Complement Q=>g (s,n)) := by
    change ContDiff ℝ 1 (fun n : Complement Q=>ell ((read Q hQ).symm (s,n))*stdDensity n)
    simp_rw [VisitTerminalFirstProjectionScore.inverse]
    have hsub : ContDiff ℝ 1 (fun n : Complement Q=>(n:E)) :=
      (Complement Q).subtypeL.contDiff
    exact (hℓ.comp (by fun_prop)).mul ((stdDensity_contDiff (E:=Complement Q)).of_le (by norm_num))
  have hi := VisitTerminalFirstProjectionFibreEnvelope.actual Q hQ V hV.continuous hI f
    hf.continuous hC ha (fun z=>(hfP z).le) hUp
  let N := fun s=>∫ n,g (s,n) ∂(volume : Measure (Complement Q))
  obtain ⟨hκ,hLaw,hN,hKD⟩ := VisitTerminalDiscardedDensity.actual rr S g hg
    (fun s=>(hgC s).continuous) hgP hi hS
  let κ := (Kernel.const (Y×(X×X)) (volume : Measure (Complement Q))).withDensity
    (fun s n=>ENNReal.ofReal (g (s,n)/N s))
  let : IsMarkovKernel κ := hκ
  let Z := fun z : Y×E=>(fderiv ℝ (log ∘ ell) z).comp (insert (Y:=Y) Q)
  have hZ : Continuous Z :=
    ((hℓ.log (fun z=>(hℓP z).ne')).continuous_fderiv (by norm_num)).clm_comp continuous_const
  have hTest (s : Y×(X×X)) (n : Complement Q) :
    Z (T.symm (s,n))=fderiv ℝ (fun v=>log (g (s,v)/N s)+(1/2)*‖v‖^2) n :=
    (VisitTerminalFirstProjectionScore.actual Q hQ ell hℓ hℓP s (hN s) n).symm
  obtain ⟨hK,hF⟩ := VisitTerminalFirstProjectionKLLoss.actual S.fst rr κ
    (fun z=>g z/N z.1) (fun s=>(hgC s).div_const (N s))
    (fun z=>div_pos (hgP z) (hN z.1)) hKD (Z ∘ T.symm)
    (hZ.measurable.comp T.symm.measurable) hTest
  let D := ∫⁻ s,klDiv (κ s) (stdGaussian (Complement Q)) ∂S.fst
  have hR : R.map T=rr.prod (stdGaussian (Complement Q)) :=
    VisitTerminalFirstProjectionReference.actual (gibbs V) Q hQ
  have hKL : klDiv (P.map T) (R.map T)=klDiv P R := by
    refine le_antisymm (klDiv_map_le P R T.measurable) ?_
    have hh := klDiv_map_le (P.map T) (R.map T) T.symm.measurable
    simpa only [Measure.map_map T.symm.measurable T.measurable,
      MeasurableEquiv.symm_comp_self,Measure.map_id] using hh
  have last (z : Y×E) : Z z=uN z := by
    ext n
    change (fderiv ℝ (log ∘ ell) z) (0,(n:E))=_
    have hc : (fderiv ℝ (log ∘ ell) z) (0,(n:E)) =
      fderiv ℝ (fun v=>log (ell (z.1,v))) z.2 n := by
      have hD : DifferentiableAt ℝ (log ∘ ell) z :=
        (hℓ.log (fun y=>(hℓP y).ne')).differentiable (by norm_num) z
      have hJ : HasFDerivAt (fun v : E=>(z.1,v)) (ContinuousLinearMap.inr ℝ Y E) z.2 :=
        hasFDerivAt_prodMk_right z.1 z.2
      have hDer := (hD.hasFDerivAt.comp z.2 hJ).fderiv
      exact (DFunLike.congr_fun hDer (n:E)).symm
    exact hc.trans (congrArg (fun L : E→L[ℝ]ℝ=>L n) (hMark z.1 z.2))
  refine ⟨D,?_ ,?_⟩
  · rw [←hKL,hR,show P.map T=S.fst ⊗ₘ κ from hLaw]
    simpa only [Measure.fst_compProd,D] using hK
  · simp_rw [←last]
    have hh := lintegral_map ((hZ.measurable.norm.pow_const 2).ennreal_ofReal.comp T.symm.measurable)
      T.measurable (μ:=P)
    simp only [Function.comp_apply,MeasurableEquiv.symm_apply_apply] at hh
    rw [←hh]
    change D≤ENNReal.ofReal (1/2)*(∫⁻ z,ENNReal.ofReal (‖Z (T.symm z)‖^2) ∂S)
    rw [hLaw]
    exact hF

end
end ColdStartV13.VisitTerminalFirstProjectionActual
#print axioms ColdStartV13.VisitTerminalFirstProjectionActual.actual
