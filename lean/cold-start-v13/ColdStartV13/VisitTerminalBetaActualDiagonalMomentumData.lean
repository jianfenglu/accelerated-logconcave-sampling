import ColdStartV13.VisitTerminalBetaOriginalObservedPhysicalData
import ColdStartV13.VisitTerminalBetaCanonicalWindowRawMomentum
import ColdStartV13.VisitTerminalBetaDiagonalOriginalMomentum

namespace ColdStartV13.VisitTerminalBetaActualDiagonalMomentumData
open Real WithLp MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitNativeAncestralDensity (State vol)
open ColdStartV13.VisitTerminalPaddedFrame (act ldir ncol rho dirs)
open ColdStartV13.VisitTerminalImpulseFiber (rank physical)
open ColdStartV13.VisitTerminalNativeLikelihood (bc)
open ColdStartV13.VisitTerminalFrozenSide (Z side pair)
open ColdStartV13.VisitComplementDensity (pairDensity stdDensity_pos)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitTerminalRowLikelihood (var)
open ColdStartV13.VisitTerminalMarkedBayes (center)
open ColdStartV13.VisitTerminalBPPaddedMomentum (New pack)
open ColdStartV13.VisitTerminalBetaFlatWeakFrame (read)
open ColdStartV13.VisitTerminalBetaRowNormal (betaPath)
open ColdStartV13.VisitTerminalBetaFreshRecoverOld (old)
open ColdStartV13.VisitTerminalOriginalPhaseVectors (momentum)
open ColdStartV13.VisitPostChartFourthTransport (fourth)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open scoped ContDiff ENNReal
noncomputable section

/-- The original diagonal lower law with its true smooth positive
physical Haar density and literal logarithmic momentum CE on the same
flattened native input. Pointwise finite fourth is established from the
old actual phase; it does not replace later quantitative precision
averages. -/
theorem actual {m d : ℕ} (μ : Measure (State d (m+1))) [IsProbabilityMeasure μ]
    (hm : HasMoment μ) (f : State d (m+1)→ℝ) (hμ : μ=densityLaw (vol d (m+1)) f)
    (hf : ContDiff ℝ ω f) (hf₀ : ∀x,0<f x) (ht : TameRatio f 1)
    (k : ℕ→ℕ) (hJet : ∀j,∃D≥0,∀x,‖iteratedFDeriv ℝ j f x‖≤D*(1+‖x‖)^(k j)*f x)
    (h4 : fourth μ f≠⊤) (J : Space d→ℝ) (hJ : ContDiff ℝ 2 J)
    {L : NNReal} (hJL : LipschitzWith L (gradient J))
    (η : Fin m→ℝ) (i : Fin m) (hη : ∑j,(η j)^2≤1/128)
    {p : ℝ} (hp : 10≤p) :
    let h : ℝ := 1/p
    let X := Space d
    let n := ncol η i
    let hn : inner ℝ n n=1 := (dirs η i hη).2.2.2.2.2.1
    let V := Space (rank d n)
    let A := (bc m d).trans (physical n hn)
    let e := act η
    let l := ldir η
    let χ := (rho η)⁻¹^2
    let b := gain p
    let σ := sqrt (var b χ p h)
    let γ := stdGaussian X
    let R := (pair (d:=d) e l).comp A.symm.toContinuousLinearMap
    let D := b • ((fst ℝ X X).comp R+h • (snd ℝ X X).comp R)
    let H := fun z : Z m d×X=>(side n z.1,center b h (pair e l z.1)+σ • z.2)
    let M₀ := ((volume : Measure X).prod volume).prod (volume : Measure V)
    let M₁ := ((volume : Measure X).prod volume).prod (volume : Measure X)
    let U := fun z : Z m d=>(z.1.1,pack m d (toLp 2 (z.1.2,z.2)))
    let T := read (Y:=X) (J:=Fin d) n (betaPath e (e-l) b)
    let P := ((μ.prod γ).map U).prod γ
    let V₀ := fun z : State d (m+1)=>b • (momentum f l z+(1+h) • momentum f (e-l) z)
    ∃c>0, let g := fun z=>pairDensity f (A.symm z)*c
      (μ.prod γ).map A=densityLaw M₀ g ∧ ContDiff ℝ ω g ∧ TameRatio g 1 ∧ (∀x,0<g x) ∧
      (∀j,∃B≥0,∃r:ℕ,∀x,‖iteratedFDeriv ℝ j g x‖≤B*(1+‖x‖)^r*g x) ∧
      ∃a>0, let F := fun x : (X×X)×X=>a*
        (∫y : V,g (x.1,y)*exp (-‖x.2-D (x.1,y)‖^2/(2*σ^2)))
      ((μ.prod γ).prod γ).map H=densityLaw M₁ F ∧
        ContDiff ℝ ∞ F ∧ (∀x,0<F x) ∧
      let K := fun z : (X×X)×X=>log (F z)+J z.1.1+‖z.2‖^2/2
      let W := fun z=> (InnerProductSpace.toDual ℝ X).symm
        ((fderiv ℝ K z).comp (ContinuousLinearMap.inr ℝ (X×X) X))
      ContDiff ℝ 2 K ∧ Continuous W ∧ MemLp W 4 (densityLaw M₁ F) ∧
      (fun z=>W (T z))=ᵐ[P] P[(fun z=>V₀ (old m d z.1))|MeasurableSpace.comap T inferInstance] := by
  intro h X n hn V A e l χ b σ γ R D H M₀ M₁ U T P V₀
  have hp₀ : 0<p := by linarith
  have hh : 0≤h := (one_div_pos.mpr hp₀).le
  have hh₁ : h≤1/10 := one_div_le_one_div_of_le (by norm_num) hp
  have hw : h*(p+2)≤3/2 := by
    change (1/p)*(p+2)≤3/2
    rw [div_mul_eq_mul_div,one_mul]
    exact (div_le_iff₀ hp₀).2 (by linarith)
  obtain ⟨c,hc,hA,hg,ht,hg₀,hJets,a,ha,hLaw,hF,hP,_⟩ :=
    VisitTerminalBetaOriginalObservedPhysicalData.actual μ f hμ hf hf₀ ht k hJet η i hη hh hh₁ hp hw
  obtain ⟨hK,hW,_,hRaw,h4Raw⟩ := VisitTerminalBetaCanonicalWindowRawMomentum.actual
    μ hm f hμ (hf.of_le (by simp)) hf₀ h4 η i hη hh hh₁ hp hw J hJ hJL hc hA hg ht hJets a ha hF hP
  have hH : Measurable H := by dsimp only [H,VisitTerminalMarkedBayes.center]; fun_prop
  refine ⟨c,hc,hA,hg,ht,hg₀,hJets,a,ha,hLaw,hF,hP,hK,hW,?_,?_⟩
  · rw [←hLaw]
    exact (memLp_map_measure_iff hW.stronglyMeasurable.aestronglyMeasurable hH.aemeasurable).2 h4Raw
  · exact VisitTerminalBetaDiagonalOriginalMomentum.actual μ hm f (hf.of_le (by simp))
      hf₀ h4 J hJL η i hη hp _ hW hRaw

end
end ColdStartV13.VisitTerminalBetaActualDiagonalMomentumData
#print axioms ColdStartV13.VisitTerminalBetaActualDiagonalMomentumData.actual
