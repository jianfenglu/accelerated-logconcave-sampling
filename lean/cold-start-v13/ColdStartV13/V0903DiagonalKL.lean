import ColdStartV13.V0903DiagonalRawVelocity
import ColdStartV13.V0903DiagonalCE
import ColdStartV13.V0903OriginalReference
import ColdStartV13.V0903GaussianColumn
import ColdStartV13.VisitTerminalBetaActualDiagonalMomentumData
import ColdStartV13.VisitTerminalBetaDiagonalObservedLaw
import ColdStartV13.VisitTerminalBetaHaarClockPairing
import ColdStartV13.VisitTerminalBetaOriginalNativeCompactTangent
import ColdStartV13.VisitTerminalOriginalTargetReference
import ColdStartV13.StandardAxiomAudit

namespace ColdStartV13.V0903DiagonalKL
open Real MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitNativeAncestralDensity (State vol)
open ColdStartV13.VisitTerminalPaddedFrame (act ldir ncol rho dirs)
open ColdStartV13.VisitTerminalBPPaddedMomentum (New)
open ColdStartV13.VisitTerminalBetaFullNativeB0Law (pack)
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitTerminalBetaFlatWeakFrame (read)
open ColdStartV13.VisitTerminalBetaRowNormal (betaPath)
open ColdStartV13.VisitTerminalBetaFlatWeakVectorField (field)
open ColdStartV13.VisitTerminalOriginalPhaseVectors (momentum)
open ColdStartV13.VisitTerminalBetaFreshRecoverOld (old)
open ColdStartV13.VisitTerminalBetaGaussianJet (var varDeriv rate)
open ColdStartV13.VisitTerminalBetaGaussianDensityJet (density)
open ColdStartV13.VisitTerminalBetaGaussianMassMeasure (HasGaussianMass)
open ColdStartV13.VisitTerminalBetaMomentumRieszPort (score)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.RelativeDeBruijn (densityLaw logRatio)
open ColdStartV13.VisitComplementDensity (pairDensity)
open ColdStartV13.VisitPostChartFourthTransport (fourth)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open scoped ENNReal ContDiff
noncomputable section
set_option maxHeartbeats 2500000

/-- Gain derivative of the genuine diagonal (Y,N,O_{1/p}) entropy. Both entries
in the payoff are conditional expectations of the *original* old array momenta
on its very same padded tape. In particular this statement does not assume
a tangent, a score representation, or an L² estimate for the observed law. -/
theorem actual {m d : ℕ} (μ : Measure (State d (m+1))) [IsProbabilityMeasure μ]
    (hm : HasMoment μ) (f : State d (m+1)→ℝ) (hμ : μ=densityLaw (vol d (m+1)) f)
    (hf : ContDiff ℝ ω f) (hf₀ : ∀x,0<f x) (ht : TameRatio f 1)
    (k : ℕ→ℕ) (hJet : ∀j,∃D≥0,∀x,‖iteratedFDeriv ℝ j f x‖≤D*(1+‖x‖)^(k j)*f x)
    (h4 : fourth μ f≠⊤) (J : Space d→ℝ) (hJ : ContDiff ℝ 2 J)
    {lJ : NNReal} (hlJ : LipschitzWith lJ (gradient J))
    (η : Fin m→ℝ) (i : Fin m) (hη : ∑j,(η j)^2≤1/128)
    (q : Space d×Space d→ℝ) (hq : TameRatio q 1) (hq₂ : ContDiff ℝ 2 q)
    {p : ℝ} (hp : 10≤p) :
    let X := Space d
    let n := ncol η i
    let e := act η
    let l := ldir η
    let b := gain p
    let γ := stdGaussian X
    let P := ((μ.prod γ).map (pack m d)).prod γ
    let M := ((volume : Measure X).prod volume).prod (volume : Measure X)
    let T := fun t=>read (Y:=X) (J:=Fin d) n (betaPath e (e-l) t)
    let 𝓐 := MeasurableSpace.comap (T b) inferInstance
    let _ : MeasurableSpace ((X×New m d)×X) := Prod.instMeasurableSpace
    let A := fun z : (X×New m d)×X=>momentum f l (old m d z.1)
    let B := fun z : (X×New m d)×X=>momentum f (e-l) (old m d z.1)
    let W := P[(fun z=>b • (A z+(1+1/p) • B z))|𝓐]
    let V := fun z=>(2:ℝ) • P[A|𝓐] z-b⁻¹ • W z
    let H := fun t=>klDiv (P.map (T t)) (densityLaw M (pairDensity q))
    H b≠⊤ ∧ HasDerivAt (fun t=>(H t).toReal) (∫z,inner ℝ (W z) (V z) ∂P) b := by
  intro X n e l b γ P M T 𝓐 _ A B W V H
  let χ := (rho η)⁻¹^2
  let M0 := (volume : Measure X).prod (volume : Measure (New m d))
  let MS := (volume : Measure X).prod (volume : Measure X)
  let : (vol d (m+1)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : M0.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : MS.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : M.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have mass0 : HasGaussianMass M0 := VisitTerminalBetaGaussianMassMeasure.prod _ _
    VisitTerminalBetaGaussianMassMeasure.haar VisitTerminalBetaGaussianMassMeasure.haar
  have massS : HasGaussianMass MS := VisitTerminalBetaGaussianMassMeasure.prod _ _
    VisitTerminalBetaGaussianMassMeasure.haar VisitTerminalBetaGaussianMassMeasure.haar
  have mass : HasGaussianMass M := VisitTerminalBetaGaussianMassMeasure.prod _ _ massS
    VisitTerminalBetaGaussianMassMeasure.haar
  have pp : 0<p := by linarith
  have hb : 0<b := VisitTerminalJointFactor.gain_pos pp
  obtain ⟨hee,hll,hle,hln,hen,hn,_,_⟩ := dirs η i hη
  have hel : inner ℝ e l=1 := (real_inner_comm _ _).trans hle
  have hdd : inner ℝ (e-l) (e-l)=χ := by
    have hee' : inner ℝ e e=1 := hee
    have hll' : inner ℝ l l=1+χ := hll
    have hle' : inner ℝ l e=1 := hle
    simp only [inner_sub_left,inner_sub_right,hee',hll',hle',hel]
    ring
  have hed : inner ℝ e (e-l)=0 := by rw [inner_sub_right,show inner ℝ e e=1 from hee,hel,sub_self]
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by simp)
  obtain ⟨g,hOld,hgC,hg₀,hgt⟩ := (VisitTerminalBetaFullNativeB0Law.actual
    (vol d (m+1)) μ f hμ hf₂ hf₀ ht).2
  let μ₀ := (μ.prod γ).map (pack m d)
  let : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff (pack m d).continuous.measurable.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (densityLaw M0 g) := hOld ▸ (inferInstance : IsProbabilityMeasure μ₀)
  let : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (μ₀.prod γ))
  have hTape : P=(densityLaw M0 g).prod γ := congrArg (fun v : Measure (X×New m d)=>v.prod γ) hOld
  obtain ⟨gg,R,hgg,hT⟩ := VisitTerminalBetaOriginalNativeCompactTangent.actual M0 mass0 g hgt hg₀
    n l e χ hn hen hln hee hdd hed
  rw [←hTape] at hT
  let k₀ := -(Module.finrank ℝ X : ℝ)/2
  let c := ((sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ X
  have hc : 0<c := by dsimp [c]; positivity
  let F := fun t (w : (X×X)×X)=>∫ y,density k₀ c χ t (R y) w.2*gg (w.1,y) ∂volume
  let Z := fun x : (X×New m d)×X=>field g x l-(b^2)⁻¹ • field g x (e-l)
  have hVrow : 0<var χ b := by
    have hK : b*(1/p)=b⁻¹-b := by simpa only [one_div] using VisitTerminalBetaReadVelocity.gain_mul_inv pp
    have hE : 1-b^2=b^2*(1/p) := calc
      1-b^2=b*(b⁻¹-b) := by rw [mul_sub,mul_inv_cancel₀ hb.ne',pow_two]
      _=b^2*(1/p) := by rw [←hK]; ring
    have hw : (1/p)*(p+2)≤3/2 := by
      rw [div_mul_eq_mul_div,one_mul]
      exact (div_le_iff₀ pp).2 (by linarith)
    have hv := (VisitTerminalFixedNReadDirection.actual (d:=d) η i hη (one_div_pos.mpr pp).le
      (one_div_le_one_div_of_le (by norm_num) hp) hp hw).1
    change 0<1-b^2-χ*(b⁻¹-b)^2
    rw [←hK,hE]
    change 0<b^2*(1/p-χ*(1/p)^2) at hv
    nlinarith only [hv]
  have hZm : MemLp Z 2 P := by
    rw [hTape]
    exact (VisitTerminalBetaFlatTrueMoments.actual M0 mass0 g hgt l e b).2.2
  let ref := pairDensity (E:=X) q
  have hqR : TameRatio ref 1 := VisitTerminalBetaAppendOldGaussianTame.source q hq
  obtain ⟨hFc,_,hFp,_,_⟩ := VisitTerminalBetaSignedHaarLogTests.actual M mass gg hgg R
    ref hqR k₀ c χ hc hb.ne' hVrow
  obtain ⟨_,_,_,_,_,_,_,a,_,hLaw,hF,hPos,hK,_,hW,hCE⟩ :=
    VisitTerminalBetaActualDiagonalMomentumData.actual μ hm f hμ hf hf₀ ht k hJet h4 J hJ hlJ η i hη hp
  have hDH := VisitTerminalBetaDiagonalObservedLaw.actual μ n e l χ pp hee hdd hed
  have hSame := VisitTerminalBetaDensityVersion.same M (F b) _ hFc hF.continuous
    (fun z=>(hFp z).le) (fun z=>(hPos z).le) ((hT b hb.ne' hVrow).1.symm.trans (hDH.trans hLaw))
  let K := fun z : (X×X)×X=>log (F b z)+J z.1.1+‖z.2‖^2/2
  let L := logRatio (F b) ref
  have hKC : ContDiff ℝ 2 K := by dsimp only [K]; rw [hSame]; exact hK
  have hgauge := V0903GaussianColumn.actual (F b) q (fun z : X×X=>J z.1)
    hc hq₂ (VisitTerminalBetaTameLogGradient.actual q hq).1 (hJ.comp contDiff_fst) hKC
  have hLC : ContDiff ℝ 2 L := hgauge.1
  have hcol : ∀z,score L z=score K z := fun z=>congrArg (InnerProductSpace.toDual ℝ X).symm (hgauge.2 z)
  let : IsProbabilityMeasure (densityLaw M (F b)) := (hT b hb.ne' hVrow).1 ▸
    ((Measure.isProbabilityMeasure_map_iff (T b).continuous.measurable.aemeasurable).2 inferInstance :
      IsProbabilityMeasure (P.map (T b)))
  have h4K : MemLp (score K) 4 (densityLaw M (F b)) := by
    dsimp only [K]; rw [hSame]; exact hW
  have hL2 : MemLp (score L) 2 (densityLaw M (F b)) := by rw [funext hcol]; exact h4K.mono_exponent (by norm_num)
  let Tf : ℝ→((X×New m d)×X)→((X×X)×X) := fun t=>T t
  obtain ⟨hfin,hd⟩ := VisitTerminalBetaHaarClockPairing.actual P Tf MS massS gg hgg R ref hqR χ
    hb.ne' hVrow (T b).continuous.measurable Z hZm (fun t ht hv=>(hT t ht hv).1) hLC hL2
    (by
      intro φ cφ sφ
      have col_eq (v : X) : VisitTerminalBetaMomentumRieszPort.col (X:=X×X) v = ((0,0),v) := rfl
      simpa only [Tf, Z, MS, col_eq] using (hT b hb.ne' hVrow).2 φ cφ sφ)
  have hWW : (fun z=>score K (T b z))=ᵐ[P] W := by
    dsimp only [K]; rw [hSame]; exact hCE
  have hZ : Z=fun z=>A z-(b^2)⁻¹ • B z := by
    funext z
    change field g z l-(b^2)⁻¹ • field g z (e-l)=_
    rw [V0903DiagonalRawVelocity.actual μ f hμ hf₂ hf₀ ht g hgC.continuous hg₀ hOld z l,
        V0903DiagonalRawVelocity.actual μ f hμ hf₂ hf₀ ht g hgC.continuous hg₀ hOld z (e-l)]
  have hMarks := (VisitTerminalOriginalPhaseVectors.actual μ hm f hf₂ hf₀ h4 J hlJ).1
  have hi (r : VisitTerminalPaddedFrame.C m) :
      Integrable (fun z : (X×New m d)×X=>momentum f r (old m d z.1)) P := by
    let mR := momentum f r ∘ old m d
    have hM : Continuous mR := (hMarks r).1.comp (VisitTerminalBetaFreshRecoverOld.old_cont m d)
    have hRaw : Integrable (mR ∘ (pack m d)) (μ.prod γ) := by
      change Integrable (fun z=>momentum f r (old m d (pack m d z))) (μ.prod γ)
      have E : ∀z,old m d (pack m d z)=z.1 := VisitTerminalBetaFreshRecoverOld.old_pack
      simp_rw [E]
      exact ((hMarks r).2.integrable (by norm_num)).comp_fst γ
    exact ((integrable_map_measure hM.aestronglyMeasurable (pack m d).continuous.measurable.aemeasurable).2 hRaw).comp_fst γ
  have hbs : b^2=p/(1+p) := sq_sqrt (div_nonneg pp.le (by linarith : 0≤1+p))
  have heV : P[Z|𝓐]=ᵐ[P] V := by
    rw [hZ]
    exact V0903DiagonalCE.actual P 𝓐 A B (hi l) (hi (e-l)) pp hb hbs
  refine ⟨hfin,hd.congr_deriv ?_⟩
  apply integral_congr_ae
  filter_upwards [hWW,heV] with z hz hv
  rw [hcol,hz,hv]


/-- The manuscript's moving-row KL formula on the actual Gibbs--Gaussian reference,
with no hypothesis about the reference density, observed score, or velocity. -/
theorem source {m d : ℕ} (μ : Measure (State d (m+1))) [IsProbabilityMeasure μ]
    (hm : HasMoment μ) (f : State d (m+1)→ℝ) (hμ : μ=densityLaw (vol d (m+1)) f)
    (hf : ContDiff ℝ ω f) (hf₀ : ∀x,0<f x) (ht : TameRatio f 1)
    (k : ℕ→ℕ) (hJet : ∀j,∃D≥0,∀x,‖iteratedFDeriv ℝ j f x‖≤D*(1+‖x‖)^(k j)*f x)
    (h4 : fourth μ f≠⊤)
    (η : Fin m→ℝ) (i : Fin m) (hη : ∑j,(η j)^2≤1/128)
    {U : Space d→ℝ} {κ a : ℝ} (hk : 1≤κ) (ha : 0<a)
    (hs : StrongConvexOn Set.univ κ⁻¹ U) (hU : ContDiff ℝ 1 U)
    (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : Space d) (hx : ∀x,U x₀≤U x) {r : ℝ} (hr : 0<r) (hr₁ : r≤1)
    {p : ℝ} (hp : 10≤p) :
    let X := Space d
    let n := ncol η i
    let e := act η
    let l := ldir η
    let b := gain p
    let γ := stdGaussian X
    let P := ((μ.prod γ).map (pack m d)).prod γ
    let T := fun t=>read (Y:=X) (J:=Fin d) n (betaPath e (e-l) t)
    let 𝓐 := MeasurableSpace.comap (T b) inferInstance
    let _ : MeasurableSpace ((X×New m d)×X) := Prod.instMeasurableSpace
    let A := fun z : (X×New m d)×X=>momentum f l (old m d z.1)
    let B := fun z : (X×New m d)×X=>momentum f (e-l) (old m d z.1)
    let W := P[(fun z=>b • (A z+(1+1/p) • B z))|𝓐]
    let V := fun z=>(2:ℝ) • P[A|𝓐] z-b⁻¹ • W z
    let prior := HeatTail.heatLaw (GibbsCurvature.gibbs (GibbsCurvature.scaledPotential U a)) (r^2)
    let H := fun t=>klDiv (P.map (T t)) ((prior.prod γ).prod γ)
    H b≠⊤ ∧ HasDerivAt (fun t=>(H t).toReal) (∫z,inner ℝ (W z) (V z) ∂P) b := by
  intro X n e l b γ P T 𝓐 _ A B W V prior H
  let ν := GibbsCurvature.gibbs (GibbsCurvature.scaledPotential U a)
  let q := pairDensity (E:=X) (HeatEquation.density ν (r^2))
  let J := GaussianConvolution.smoothedPotential ν r
  obtain ⟨hq,hq₂,hRef⟩ := V0903OriginalReference.actual hk ha hs hU hLip x₀ hx hr hr₁
  obtain ⟨hJ,_,_,_,_,hlJ,_,_⟩ := VisitTerminalOriginalTargetReference.actual hk ha hs hU hLip x₀ hx hr hr₁
  have h := actual μ hm f hμ hf hf₀ ht k hJet h4 J (hJ.of_le (by norm_num)) hlJ η i hη q hq hq₂ hp
  dsimp only [H]; rw [hRef]; exact h

end
end ColdStartV13.V0903DiagonalKL
#assert_standard_axioms ColdStartV13.V0903DiagonalKL.actual
#assert_standard_axioms ColdStartV13.V0903DiagonalKL.source
