import ColdStartV13.V0704FittedDecoderPath
import ColdStartV13.V0704TapeRMS
import ColdStartV13.V0704MeasuredDecoderPath
import ColdStartV13.V0704TerminalDecoderBudget
import ColdStartV13.V0704ScheduledPhysical
import ColdStartV13.VisitGaussianV0704Step106DecoderComparisonMoment
import ColdStartV13.VisitGaussianV0704Step119DecoderSmoothLaw

/-! §5, Lemma (implementation), decoder part. Only the data of the actual
schedule and the centered normalized potential appear in the statement;
the full-path alignment, exact posterior mixture, and numerical estimates
are each discharged on the actual original standard inputs. -/
namespace ColdStartV13.V0704NativeImplementation
open MeasureTheory ProbabilityTheory
open ClockScheduledHstarPrice GaussianSobolev GaussianPosterior GibbsCurvature
open VisitArrayConditioning VisitGaussianSupply VisitController VisitDriverReadout
open VisitGaussianV0704Step86DecoderCenterRMS (exactCmp exactExec)
open VisitGaussianV0704Step70LiteralLeafPrice (grad grad_lip)
open VisitGaussianV0704Step92DecoderTestTelescope (TestClose of_tape)
open VisitGaussianV0704Step116DecoderCommonReader (smoothed)
open V0704ExactDecoderPath (rayLaw)
open TVTransfer
noncomputable section
variable {d : ℕ}

theorem decoder :
    ∃ A₀ : ℕ,∀ {d : ℕ} (C : Data d), A₀≤C.A → (∀ y,C.U 0≤C.U y) →
      1≤d → ∀ X : Space d,
      eventTV ((baseMeasure d).map (fun w=>decoderMap (p:=C.p) C.q C.L (Precision.ε₀ C.A C.k)
        (C.k/2-1) (grad C) ((X,0),w)))
        (GaussianConvolution.posterior (gibbs (scaledPotential C.U C.a)) 1 X)≤
          4*(Precision.ε₀ C.A C.k)*(Real.sqrt (d:ℝ)+‖X‖) := by
  obtain ⟨Ab,hBank⟩ := VisitGaussianOffTreeReturnRMS.bank.{0} 8
  obtain ⟨Ap,hPrice⟩ := V0704FittedDecoderPath.fitted_price 8
  refine ⟨max Ab Ap,?_⟩
  intro d C hA hmode hd X
  let E := Space d
  let γ := stdGaussian E
  let μ := γ.prod (baseMeasure d)
  let e := Precision.ε₀ C.A C.k
  let n := C.k/2-1
  let M := 1+‖X‖+2*Real.sqrt (d:ℝ)
  let π := gibbs (scaledPotential C.U C.a)
  let : IsProbabilityMeasure π := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode))
  let : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  let : Nontrivial E := inferInstanceAs (Nontrivial (Space d))
  obtain ⟨B,hB,hC⟩ := hBank C ((le_max_left Ab Ap).trans hA)
  let Y := exactExec C X 0 0 0
  let Z := exactCmp C B X 0 0 0
  let P := μ.map Y
  let Q := μ.map Z
  let R := rayLaw π C.p C.q X n
  have hl : (VisitGaussianV0704Step86DecoderCenterRMS.path C).length<C.k/2 := by
    simp only [VisitGaussianV0704Step86DecoderCenterRMS.path,List.length_replicate]
    have := C.k16
    omega
  have hY : MemLp Y 2 μ := VisitGaussianV0704Step85DecoderExecutedMoments.leaf C (grad C)
    (grad_lip C) X 0 0 0 (firstRoot C.p) _ hl
  have hZ : Measurable Z := VisitGaussianV0704Step83DecoderUniformCursor.measurable_center
    C B hB X (firstRoot C.p) _ hl 0 0 0
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  have hD : AEStronglyMeasurable (fun w=>Y w-Z w) μ := hY.aestronglyMeasurable.sub hZ.aestronglyMeasurable
  have he : 0<e := pow_pos C.frame.q_pos _
  have hM : 0≤M := by unfold M; positivity
  obtain ⟨hDiff,hNum⟩ := VisitGaussianV0704Step86DecoderCenterRMS.actual C B hB hC hmode X 0 0 0
  have hD₂ : MemLp (fun w=>Y w-Z w) 2 μ := (memLp_two_iff_integrable_sq_norm hD).mpr hDiff
  have hL : lpNorm (fun w=>Y w-Z w) 2 μ≤e^3*M :=
    V0704TapeRMS.lpNorm_le_of_integral_sq_le (mul_nonneg (pow_nonneg he.le _) hM) hD hNum
  have cmp : TestClose P Q (e^3*M) := of_tape μ Y Z ⟨hY.aemeasurable,rfl⟩
    ⟨hZ.aemeasurable,rfl⟩ hD₂ hL
  have hf : Q=V0704FittedDecoderPath.fittedLaw C X n :=
    V0704MeasuredDecoderPath.native_first_leaf C B hB X 0 0 0
  have hp : TestClose Q R (((n:ℝ)+1)*e^8) := by
    rw [hf]
    exact hPrice C ((le_max_right Ab Ap).trans hA) X n (by
      have := C.k16;dsimp only [n];omega)
  obtain ⟨hm,hMoment⟩ := VisitGaussianV0704Step106DecoderComparisonMoment.actual C B hB hmode X 0 0 0
  have hTV := V0704TerminalDecoderBudget.actual C hmode hd X P Q hm cmp hp hMoment
  have hs := VisitGaussianV0704Step119DecoderSmoothLaw.actual C X 0 0 0
  have hRun : (fun w=>decoderMap (p:=C.p) C.q C.L e n (grad C) ((X,0),w))=
      smoothed C (grad C) X ∘ VisitGaussianV0704Step98DecoderNativeTags.coordinates C.p d C.q C.L n :=
    funext fun w=>(VisitGaussianV0704Step116DecoderCommonReader.native C (grad C) X w).symm
  rw [hRun,hs]
  exact hTV

/-- Both inequalities of the implementation lemma hold with the same
large-schedule threshold. The comparison transition uses the frozen Gaussian
rows while the executed transition is the actual scalar-length fibre. -/
theorem implementation :
    ∃ A₀ : ℕ,∀ {d : ℕ} (C : Data d), A₀≤C.A → (∀ y,C.U 0≤C.U y) → 1≤d →
    (∀ (X P : Space d) (t : ℕ) (u v : ℝ),
      let s := VisitOuterArithmetic.sampleLength (1/16) u v
      let ξ := Precision.ξ C.A C.k C.κ
      let n := C.k/2-1
      eventTV (VisitDriverTape.blockKernel (VisitPhysicalFibreReadout.fixedRead (p:=C.p) C.q C.L ξ n
        (grad C) t (X,P)) s)
        (V0704PhaseArithmetic.phaseRead X (s/2) ξ
          ((ScheduledComparisonLaw.baseLaw C.p (n+1) d).map
            (fun z=>ComparisonPhysicalDraws.frozenImpulse C.frame n u v ((X,P),z))))≤
          (Precision.ε₀ C.A C.k)^2*(1+‖X‖+‖P‖)) ∧
    (∀ X : Space d,
      eventTV ((baseMeasure d).map (fun w=>decoderMap (p:=C.p) C.q C.L (Precision.ε₀ C.A C.k)
        (C.k/2-1) (grad C) ((X,0),w)))
        (GaussianConvolution.posterior (gibbs (scaledPotential C.U C.a)) 1 X)≤
          4*(Precision.ε₀ C.A C.k)*(Real.sqrt (d:ℝ)+‖X‖)) := by
  obtain ⟨A₁,h₁⟩ := V0704ScheduledPhysical.actual
  obtain ⟨A₂,h₂⟩ := decoder
  exact ⟨max A₁ A₂,fun C hA hm hd=>⟨h₁ C ((le_max_left _ _).trans hA) hm,
    h₂ C ((le_max_right _ _).trans hA) hm hd⟩⟩

end
end ColdStartV13.V0704NativeImplementation
#print axioms ColdStartV13.V0704NativeImplementation.decoder

#print axioms ColdStartV13.V0704NativeImplementation.implementation
