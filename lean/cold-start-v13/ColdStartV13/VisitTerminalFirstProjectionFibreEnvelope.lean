import ColdStartV13.VisitTerminalFirstProjectionNativeRelative
import ColdStartV13.VisitTerminalFirstProjectionScore
import ColdStartV13.ExactLMCMixing

namespace ColdStartV13.VisitTerminalFirstProjectionFibreEnvelope
open Real MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace WithLp
open ColdStartV13.VisitComplementCoordinates
open ColdStartV13.VisitTerminalFirstProjectionReference (read)
open ColdStartV13.VisitTerminalFirstProjectionScore (inverse)
open ColdStartV13.VisitTerminalFirstProjectionNativeRelative (oldPos)
open ColdStartV13.VisitComplementDensity (stdDensity)
noncomputable section

variable {Y X E : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] in
theorem norm_square (Q : WithLp 2 (X×X)→L[ℝ]E)
    (hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ (WithLp 2 (X×X)))
    (r : WithLp 2 (X×X)) (n : Complement Q) :
    ‖Q r+(n:E)‖^2=‖r‖^2+‖n‖^2 := by
  have hOrth : inner ℝ (Q r) (n:E)=0 := by
    rw [←Q.adjoint_inner_right]
    exact (congrArg (inner ℝ r) n.property).trans (inner_zero_right _)
  have hSq : ‖Q r‖^2=‖r‖^2 := by
    have hr : Q.adjoint (Q r)=r :=
      congrArg (fun A : WithLp 2 (X×X)→L[ℝ]WithLp 2 (X×X)=>A r) hQ
    rw [←real_inner_self_eq_norm_sq,←Q.adjoint_inner_right,hr,real_inner_self_eq_norm_sq]
  rw [norm_add_sq_real,hOrth,hSq]
  change ‖r‖^2+2*0+‖n‖^2=_
  ring

/-- The Gaussian quotient in the actual orthogonal discarded
coordinates produces only a retained constant. Hence the actual
preprojection tame Gaussian bound pays every discarded fibre,
not uniformly conditional moments of the score. -/
theorem actual (Q : WithLp 2 (X×X)→L[ℝ]E)
    (hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ (WithLp 2 (X×X)))
    (V : Y→ℝ) (hV : Continuous V) (hI : Integrable (fun y=>exp (-V y)) volume)
    (f : Y×E→ℝ) (hf : Continuous f) {C a : ℝ} (hC : 0≤C) (ha : 0<a)
    (hfP : ∀ z,0≤f z) (hUp : ∀ z,f z≤C*exp (-a*‖z‖^2)) (s : Y×(X×X)) :
    let T := read (Y:=Y) Q hQ
    let ell := fun z : Y×E=>f z/(oldPos V z.1*stdDensity z.2)
    Integrable (fun n : Complement Q=>ell (T.symm (s,n))*stdDensity n) volume := by
  intro T ell
  let r := WithLp.toLp 2 s.2
  let B := ((sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ E
  let D := ((sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ (Complement Q)
  let A := oldPos V s.1 * B * exp (-‖r‖^2/2)
  have hA : 0<A := by
    have hX := VisitTerminalFirstProjectionNativeRelative.oldPos_pos V hV hI s.1
    dsimp [A,B]; positivity
  have hD : 0<D := by dsimp [D];positivity
  have pull (n : Complement Q) :
      ell (T.symm (s,n))*stdDensity n=(D/A)*f (s.1,Q r+(n:E)) := by
    change (f ((read Q hQ).symm (s,n))/(oldPos V ((read Q hQ).symm (s,n)).1*
      stdDensity ((read Q hQ).symm (s,n)).2))*stdDensity n=_
    rw [VisitTerminalFirstProjectionScore.inverse]
    change (f (s.1,Q r+(n:E))/(oldPos V s.1*(B*exp (-‖Q r+(n:E)‖^2/2))))*
      (D*exp (-‖n‖^2/2))=_
    rw [norm_square Q hQ r n,show -(‖r‖^2+‖n‖^2)/2=-‖r‖^2/2+-‖n‖^2/2 by ring,exp_add]
    rw [show oldPos V s.1*(B*(exp (-‖r‖^2/2)*exp (-‖n‖^2/2)))=
      A*exp (-‖n‖^2/2) by dsimp [A];ring]
    field_simp [hA.ne',(exp_pos (-‖n‖^2/2)).ne']
  have hExp : Integrable (fun n : Complement Q=>exp (-a*‖n‖^2)) volume := by
    convert ColdStartV13.ExactLMCMixing.quadratic_integrable (E:=Complement Q)
      (m:=2*a) (by positivity) using 1
    funext n
    unfold ColdStartV13.ExactLMCMixing.quadratic
    congr 1;ring
  have htest : Continuous (fun n : Complement Q=>(D/A)*f (s.1,Q r+(n:E))) := by
    have hn : Continuous (fun n : Complement Q=>(n:E)) := continuous_subtype_val
    fun_prop
  have hT : Integrable (fun n : Complement Q=>(D/A)*f (s.1,Q r+(n:E))) volume := by
    apply (hExp.const_mul ((D/A)*C)).mono' htest.measurable.aestronglyMeasurable
    refine ae_of_all _ fun n=>?_ 
    have hFac := div_nonneg hD.le hA.le
    rw [norm_of_nonneg (mul_nonneg hFac (hfP _)),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hFac
    refine (hUp _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC)
    have hn : ‖n‖^2≤‖Q r+(n:E)‖^2 := by
      rw [norm_square Q hQ r n]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have hp : ‖Q r+(n:E)‖^2≤‖(s.1,Q r+(n:E))‖^2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (by rw [Prod.norm_def]; exact le_max_right _ _)
    exact mul_le_mul_of_nonpos_left (hn.trans hp) (neg_nonpos.mpr ha.le)
  simp_rw [pull]
  exact hT

end
end ColdStartV13.VisitTerminalFirstProjectionFibreEnvelope
#print axioms ColdStartV13.VisitTerminalFirstProjectionFibreEnvelope.actual
