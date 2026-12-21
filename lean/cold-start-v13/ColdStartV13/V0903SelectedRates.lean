import ColdStartV13.V0903OldPhysicalKL
import ColdStartV13.V0903DiagonalKL
import ColdStartV13.VisitTerminalOriginalNoisyRealization
import ColdStartV13.VisitTerminalOriginalCompactEta

namespace ColdStartV13.V0903SelectedRates
open MeasureTheory ProbabilityTheory InformationTheory Real
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitNativeAncestralDensity (State vol reindex)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryCompactColumn (reduceAt)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M paths)
open ColdStartV13.VisitTerminalPaddedFrame (ncol act ldir)
open ColdStartV13.VisitTerminalFrozenSide (side slot)
open ColdStartV13.VisitTerminalBetaFullNativeB0Law (pack)
open ColdStartV13.VisitTerminalBPPaddedMomentum (New)
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitTerminalBetaFlatWeakFrame (read)
open ColdStartV13.VisitTerminalBetaRowNormal (betaPath)
open ColdStartV13.VisitTerminalBetaFreshRecoverOld (old)
open ColdStartV13.VisitTerminalOriginalPhaseVectors (momentum)
open ColdStartV13.VisitTerminalUnitTaggedDensity
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitController
open ColdStartV13.HeatTail (heatLaw)
open ColdStartV13.GibbsCurvature (gibbs scaledPotential)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ContDiff ENNReal MeasureTheory
noncomputable section
local notation "Wn" => VisitStackAuxiliaryFullLabels.size

/-- Both signed entropy rates use the same original state, frozen chart,
native axes, unrefreshed law, and physical reference. The conclusion is
intermediate: it does not assert the remaining D₁ pairing or time estimate. -/
def Rates {d m : ℕ} (D : Data d) (μ : Measure (State d (m+1))) [IsProbabilityMeasure μ]
    (f : State d (m+1)→ℝ) (η : Fin m→ℝ) (i : Fin m) (p : ℝ) : Prop :=
  let X := Space d
  let n := ncol η i
  let e := act η
  let l := ldir η
  let b := gain p
  let γ := stdGaussian X
  let B := μ.prod γ
  let P := (B.map (pack m d)).prod γ
  let T := fun t=>read (Y:=X) (J:=Fin d) n (betaPath e (e-l) t)
  let R := fun t=>read (Y:=X) (J:=Fin d) n (betaPath e 0 t)
  let 𝓐 := MeasurableSpace.comap (T b) inferInstance
  let _ : MeasurableSpace ((X×New m d)×X) := Prod.instMeasurableSpace
  let A := fun z : (X×New m d)×X=>momentum f l (old m d z.1)
  let F := fun z : (X×New m d)×X=>momentum f (e-l) (old m d z.1)
  let W := P[(fun z=>b • (A z+(1+1/p) • F z))|𝓐]
  let V := fun z=>(2:ℝ) • P[A|𝓐] z-b⁻¹ • W z
  let prior := gibbs (scaledPotential D.U D.a)
  let c := (1/2:ℝ)
  let r := sqrt (1-c^2)
  let Q := ((heatLaw prior (r^2)).prod γ).prod γ
  let H := fun t=>klDiv (P.map (T t)) Q
  let K := fun t=>(klDiv (P.map (R t)) Q).toReal
  let J := fun t=>(klDiv (P.map (VisitTerminalBetaPhysicalKeepRead.after c ∘ R t))
    ((heatLaw prior 1).prod γ)).toReal
  let w₀ := V0903ShearDefect.momentum B (side n) (slot e) b
  let wₓ := V0903ShearDefect.momentum B (V0903PhysicalD2.shear c ∘ side n) (slot e) b
  (H b≠⊤ ∧ HasDerivAt (fun t=>(H t).toReal) (∫z,inner ℝ (W z) (V z) ∂P) b) ∧
    DifferentiableAt ℝ ((K-J) ∘ gain) p ∧ 2*(1+p)^2*deriv ((K-J) ∘ gain) p=b⁻¹^2*(∫z,‖w₀ z-wₓ z‖^2 ∂B.prod γ)

set_option maxHeartbeats 500000 in
private theorem rates_of_old {d m : ℕ} [Nonempty (Fin d)] (D : Data d)
    (μ : Measure (State d (m+1))) [IsProbabilityMeasure μ]
    (hm : ExponentialSquareMoment.HasMoment μ) (f : State d (m+1)→ℝ)
    (law : μ=densityLaw (vol d (m+1)) f) (smooth : ContDiff ℝ ω f)
    (positive : ∀x,0<f x) (tame : VisitFiniteGaussianProjection.TameRatio f 1)
    (jet : ∀ j,∃ K≥1,∀ x,‖iteratedFDeriv ℝ j f x‖≤K*(1+‖x‖)^((j+1)*j)*f x)
    (four : VisitPostChartFourthTransport.fourth μ f≠⊤)
    (η : Fin m→ℝ) (i : Fin m) (hη : ∑j,(η j)^2≤1/128)
    (p : ℝ) (hp : 10≤p) : Rates D μ f η i p := by
  let prior := gibbs (scaledPotential D.U D.a)
  let r := sqrt (1-(1/2:ℝ)^2)
  have hr : 0<r := Real.sqrt_pos.mpr (by norm_num)
  have hr1 : r≤1 := Real.sqrt_le_one.mpr (by norm_num)
  have hrc : r^2+(1/2:ℝ)^2=1 := by dsimp only [r]; rw [sq_sqrt (by norm_num)]; ring
  let : IsProbabilityMeasure prior := (SmoothGibbsCurvature.v13_normalized_posterior_curvature
    D.hk D.pars.1 hr hr1 D.hsc D.hU.differentiable_one D.hlip D.x₀ D.hmode).1
  have hj : ∀ j,∃ K≥0,∀ x,‖iteratedFDeriv ℝ j f x‖≤K*(1+‖x‖)^((j+1)*j)*f x := by
    intro j
    obtain ⟨K,hK,hj⟩ := jet j
    exact ⟨K,zero_le_one.trans hK,hj⟩
  have diagonal := V0903DiagonalKL.source (p:=p) μ hm f law smooth positive tame
    (fun j=>(j+1)*j) hj four η i hη D.hk D.pars.1 D.hsc D.hU D.hlip D.x₀ D.hmode hr hr1 hp
  have physical := V0903OldPhysicalKL.source (r:=r) (c:=1/2) (p:=p)
    μ hm f law (smooth.of_le (by simp)) positive tame prior η i hη hr (by norm_num) hrc
    (lt_of_lt_of_le (by norm_num) hp)
  exact And.intro diagonal physical

set_option maxHeartbeats 900000 in
/-- On every original history choose the same genuine old density for all
gain parameters and both entropy rates; there are no free density, chart
regularity, moment, score-identification, or entropy premises. -/
theorem actual {d : ℕ} (D : Data d) (hd : 0<d) :
    let h := D.H-1
    let ξ := Precision.ξ D.A D.k D.κ
    let m := physicalCount D.p h+Wn D.p h
    ∃ C : State d (M D.p h)≃State d (M D.p h),
      (∃ E : VisitTerminalAllNodeTape.B D.p h d≃VisitTerminalAllNodeTape.B D.p h d,
        C=VisitTerminalFullArrayPack.native E) ∧
      ∀(hist:ℕ→ℝ×ℝ)(step time:ℕ)(g₁ g₂:ℝ)(ζ:Reduction D.p (h+1)),
        let e := paddedRows_length D.p (h+1) (Wn D.p h) g₁ g₂
        let a := fun j=>reduceAt ζ (j.cast e)
        let η : Fin m→ℝ := fun j=>reduced (paddedCoeff D.p (h+1) (Wn D.p h) g₁ g₂) a (j.cast e.symm)
        let μ := (reindex (congrArg (·+1) e) (inputLaw D.frame h ξ hist step (h+1) (Wn D.p h) time g₁ g₂ (paths D.p h) a)).map C
        ∃ hμ : IsProbabilityMeasure μ, ∃ f : State d (m+1)→ℝ, μ=densityLaw (vol d (m+1)) f ∧
          ∀ (i : Fin m) (p : ℝ), 10≤p → @Rates d m D μ hμ f η i p := by
  intro h ξ m
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨_,allData⟩ := VisitTerminalOriginalNoisyRealization.actual
  obtain ⟨_,_,C,⟨E,hE,_⟩,_,_,_,_,_,_,oldL⟩ := allData D
  refine ⟨C,⟨E,hE⟩,?_⟩
  intro hist step time g₁ g₂ ζ e a η μ
  obtain ⟨hμ,hm,f,hf,hC,hP,hT,hJet,h4⟩ := oldL hist step time g₁ g₂ ζ
  let : IsProbabilityMeasure μ := hμ
  have h4' : VisitPostChartFourthTransport.fourth μ f≠⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h4
  have hη : ∑j,(η j)^2≤1/128 := (VisitTerminalOriginalCompactEta.actual D.p1 g₁ g₂ ζ).1
  refine ⟨hμ,f,hf,?_⟩
  intro i p hp
  exact rates_of_old D μ hm f hf hC hP hT hJet h4' η i hη p hp

end
end ColdStartV13.V0903SelectedRates
#print axioms ColdStartV13.V0903SelectedRates.actual

#assert_standard_axioms ColdStartV13.V0903SelectedRates.actual
