import ColdStartV13.V0903TimeOriginalFamily
import ColdStartV13.V0903TimePhysicalRead
import ColdStartV13.VisitTerminalBetaTameLogGradient
import ColdStartV13.VisitTerminalNativeAllDensityJets
import ColdStartV13.V0903ClockTameMoments
import ColdStartV13.VisitPostChartFourthUtilities
import ColdStartV13.VisitTerminalBetaOriginalObservedPhysicalData
import ColdStartV13.VisitTerminalBetaDensityVersion
import ColdStartV13.StandardAxiomAudit

namespace ColdStartV13.V0903TimeAnalyticRead
open MeasureTheory ProbabilityTheory ContinuousLinearMap Real
open VisitNativeAncestralDensity (State vol)
open VisitArrayConditioning (Space)
open VisitTerminalFullArrayPack (pack native)
open VisitStackAuxiliaryFullLabels (M slot)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open VisitTerminalAllNodeTape (N B)
open VisitNativeTraceRead (peek)
open VisitTerminalRealizeInput (draw)
open VisitTerminalAllVisitChart (zeroGain)
open VisitLocalActualRayEnvelope (actualLocalReadout)
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitSubarrayCoordinates (spareCompletion)
open ScheduledComparisonLaw (phaseLaw)
open RelativeDeBruijn (densityLaw)
open V0903TimeOriginalFamily (fill)
open VisitTerminalRankLift (gain)
open scoped ContDiff
noncomputable section
variable {d:ℕ}
local notation "X" => Space d

/-- Two whole-tree post-shear charts obeying the original readout table
agree also on every unobserved bank coordinate: they both reinsert the
same packed update into exactly the same starting state. -/
theorem unique_chart (D:Data d) (h:ℕ)
    (E E':B D.p h d≃B D.p h d)
    (rows:∀C ∈ ({native E,native E'}:Set (State d (M D.p h)≃State d (M D.p h))),
      ∀x,let z:=draw 0 0 (pack D.p h d x)
        (C x).1=VisitContinuousReadoutGrowth.rootReadout D.frame 0 0 1 z ∧
        (C x).1=x.1+(1/2:ℝ) • peek (slot none) (C x) ∧
        ∀w:N D.p h,(peek (slot (some (.inl w))) (C x),peek (slot (some (.inr w))) (C x))=
          actualLocalReadout D.frame 0 0 w.val zeroGain z) : native E=native E' := by
  ext x : 1
  obtain ⟨y,c,rl⟩ := rows (native E) (by simp) x
  obtain ⟨y',c',rl'⟩ := rows (native E') (by simp) x
  have pos := y.trans y'.symm
  have root : peek (slot (p:=D.p) (h:=h) none) (native E x)=peek (slot none) (native E' x) := by
    apply smul_right_injective X (by norm_num : (1/2:ℝ)≠0)
    exact add_left_cancel (c.symm.trans (pos.trans c'))
  let P := pack D.p h d
  let I := VisitTerminalFullArrayPack.fill D.p h d
  have hr : P (native E x)=P (native E' x) :=
    Prod.ext (Prod.ext pos root) (funext (fun w=>(rl w).trans (rl' w).symm))
  have er : E (P x)=E' (P x) := by
    exact (VisitTraceExtension.read_replace P I (VisitTerminalFullArrayPack.right_inv _ _ _) E x).symm.trans
      (hr.trans (VisitTraceExtension.read_replace P I (VisitTerminalFullArrayPack.right_inv _ _ _) E' x))
  change x+I (E (P x)-P x)=x+I (E' (P x)-P x)
  rw [er]

/-- The unprojected physical density on the very same clock path is analytic
at every sampled interior clock. No fictitious sample at the unsampled
upper endpoint is selected. Its density version is fixed pointwise by Haar
full support, so the score jets can legitimately be reused. -/
theorem original (D:Data d) (hist:ℕ→ℝ×ℝ) (step:ℕ)
    (ζ:Reduction D.p ((D.H-1)+1)) (E:B D.p (D.H-1) d≃B D.p (D.H-1) d)
    (row:∀x,let z:=draw 0 0 (pack D.p (D.H-1) d x)
      (native E x).1=VisitContinuousReadoutGrowth.rootReadout D.frame 0 0 1 z ∧
      (native E x).1=x.1+(1/2:ℝ) • peek (slot none) (native E x) ∧
      ∀w:N D.p (D.H-1),(peek (slot (some (.inl w))) (native E x),peek (slot (some (.inr w))) (native E x))=
        actualLocalReadout D.frame 0 0 w.val zeroGain z)
    {s:ℝ} (hs:s∈Set.Ico (1/32:ℝ) (1/16))
    (f:State d (M D.p (D.H-1))→ℝ) (cf:Continuous f) (pf:∀x,0<f x)
    (law: (fill (phaseLaw D.frame (D.H-1) (Precision.ξ D.A D.k D.κ) hist (step+1))
      (spareCompletion (physicalCoeffs ζ s))).map (native E)=densityLaw (vol d (M D.p (D.H-1))) f) :
    let μ := (fill (phaseLaw D.frame (D.H-1) (Precision.ξ D.A D.k D.κ) hist (step+1))
      (spareCompletion (physicalCoeffs ζ s))).map (native E)
    ExponentialSquareMoment.HasMoment μ ∧ VisitPostChartFourthTransport.fourth μ f≠⊤ ∧
    ContDiff ℝ ω f ∧ ∀j,∃K≥1,∀x,‖iteratedFDeriv ℝ j f x‖≤K*(1+‖x‖)^((j+1)*j)*f x := by
  intro μ
  let h:=D.H-1
  let ξ:=Precision.ξ D.A D.k D.κ
  let S:=State d (M D.p h)
  let ν:=vol d (M D.p h)
  let :ν.IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  let : (vol d (M D.p h)).IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  have eqRow (E':B D.p h d≃B D.p h d)
      (p:∀x:S,let z:=draw 0 0 (pack D.p h d x)
        (native E' x).1=VisitContinuousReadoutGrowth.rootReadout D.frame 0 0 1 z ∧
        (native E' x).1=x.1+(1/2:ℝ) • peek (slot none) (native E' x) ∧
        ∀w:N D.p h,(peek (slot (some (.inl w))) (native E' x),peek (slot (some (.inr w))) (native E' x))=
            actualLocalReadout D.frame 0 0 w.val zeroGain z):native E=native E':=by
    apply unique_chart D h E E'
    intro C hc
    rcases Set.mem_insert_iff.mp hc with rfl|ht
    · exact row
    · rw [Set.mem_singleton_iff.mp ht];exact p
  obtain ⟨_,⟨Et,rfl⟩,urow,_,uS⟩:=V0903TimeOriginalFamily.all_times D
  have U:=eqRow Et (urow 0 0)
  obtain ⟨kk,_,_,_,ts⟩:=uS hist step ζ
  obtain ⟨tame,reg,_,ls,_⟩:=ts s ⟨(show (0:ℝ)≤1/32 by norm_num).trans hs.1,hs.2.le⟩
  have eL:=ls.self_of_nhds.1
  rw [←U] at eL
  have tE:VisitFiniteGaussianProjection.TameRatio (VisitChartContinuity.obs (native E) (VisitAmbientGainPDE.raw kk (spareCompletion (physicalCoeffs ζ s)))) 1:=by rw [U];exact tame
  have cE:ContDiff ℝ 2 (VisitChartContinuity.obs (native E) (VisitAmbientGainPDE.raw kk (spareCompletion (physicalCoeffs ζ s)))):=by rw [U];exact reg
  have p₀:∀z,0<VisitChartContinuity.obs (native E) (VisitAmbientGainPDE.raw kk (spareCompletion (physicalCoeffs ζ s))) z:=
    (VisitTerminalBetaTameLogGradient.actual _ tE).1
  have matchF:=VisitTerminalBetaDensityVersion.same ν f _ cf cE.continuous (fun x=>(pf x).le)
    (fun x=>(p₀ x).le) (law.symm.trans eL)
  have tF:VisitFiniteGaussianProjection.TameRatio f 1:=by rw [matchF];exact tE
  have cF:ContDiff ℝ 2 f:=by rw [matchF];exact cE
  have moment:=V0903ClockTameMoments.actual ν f cF tF
  dsimp only at moment
  rw [←law] at moment
  have hA:90≤D.A:=by have:=D.hA;omega
  have hh:h≤D.k:=(Nat.sub_le _ _).trans (show D.H≤D.k from Nat.div_le_self _ _)
  have hmξ:=Precision.m_pos (A:=D.A) (K:=D.k) (by have:=D.k16;omega) (zero_le_one.trans D.hk)
  have hξ:0<ξ:=by dsimp only [ξ,Precision.ξ];positivity
  obtain ⟨Ej,rj,jets⟩:=VisitTerminalNativeAllDensityJets.actual hA D.k16 rfl D.cut D.hk D.hsc D.hU D.hlip D.x₀ D.hmode h hh
  have Eq:=eqRow Ej (by
    intro x z
    let P:=pack D.p h d
    let I:=VisitTerminalFullArrayPack.fill D.p h d
    have ep:Ej (VisitTerminalAllNodeTape.source (p:=D.s*D.A) 0 0 z)=P (native Ej x):=
      (congrArg Ej (VisitTerminalRealizeInput.realized 0 0 (P x))).trans
        (VisitTraceExtension.read_replace P I (VisitTerminalFullArrayPack.right_inv _ _ _) Ej x).symm
    obtain ⟨a,b,_,e⟩:=rj 0 0 z
    rw [ep] at a b e
    exact ⟨a,b,e⟩)
  obtain ⟨g,gs⟩:=KineticSourceClockSelector.exists_sampleLength_eq hs
  let idx:=VisitActualMixedGainTape.paddedRows_length D.p (h+1) (VisitStackAuxiliaryFullLabels.size D.p h) g.1 g.2
  let R:=fun j:Fin _=>VisitStackAuxiliaryCompactColumn.reduceAt ζ (Fin.cast idx j)
  obtain ⟨w,lw,pw,cw,jw⟩:=jets hξ hist step 0 g.1 g.2 R
    (fun j=>(VisitStackAuxiliaryCompactColumn.reduceAt_mem ζ (j.cast idx)).1)
    (fun j=>(VisitStackAuxiliaryCompactColumn.reduceAt_mem ζ (j.cast idx)).2)
  have ml: (fill (phaseLaw D.frame h ξ hist (step+1))
      (spareCompletion (physicalCoeffs ζ (VisitOuterArithmetic.sampleLength (1/16) g.1 g.2)))).map (native Ej)=densityLaw ν w:=
    (congrArg (fun Q:Measure S=>Q.map (native Ej)) (V0903TimeOriginalFamily.sampled D hist step 0 g.1 g.2 ζ)).symm.trans lw
  rw [gs] at ml
  have ml' : μ=densityLaw ν w:=(congrArg (fun C:S≃S=>
    (fill (phaseLaw D.frame h ξ hist (step+1)) (spareCompletion (physicalCoeffs ζ s))).map C) Eq).trans ml
  have same:=VisitTerminalBetaDensityVersion.same ν f w cf cw.continuous (fun x=>(pf x).le) (fun x=>(pw x).le) (law.symm.trans ml')
  exact ⟨moment.1,moment.2,same.symm ▸ cw,same.symm ▸ jw⟩

/-- Positive-precision retained physical log-score. The incoming `law`
must be the actual normalized density on the two-noise old tape, not a
candidate inferred from an arbitrary conditional version. -/
theorem retained {m:ℕ} (μ:Measure (State d (m+1))) [IsProbabilityMeasure μ]
    (f:State d (m+1)→ℝ) (hμ:μ=densityLaw (vol d (m+1)) f)
    (hf:ContDiff ℝ ω f) (hp:∀x,0<f x) (ht:VisitFiniteGaussianProjection.TameRatio f 1)
    (hj:∀j,∃K≥1,∀x,‖iteratedFDeriv ℝ j f x‖≤K*(1+‖x‖)^((j+1)*j)*f x)
    (η:Fin m→ℝ) (i:Fin m) (mass:∑k,(η k)^2≤1/128) {p:ℝ} (h:10≤p)
    (v:(X×X)×X→ℝ) (cv:Continuous v) (pv:∀x,0<v x)
    (law:V0903TimePhysicalKL.moved (fun _=>μ) (fun _=>η) i (gain p) 0=
      densityLaw (((volume : Measure X).prod volume).prod (volume : Measure X)) v) :
    ContDiff ℝ 2 (log ∘ v) ∧ ∃K≥0,∃r:ℕ,∀x,‖fderiv ℝ (log ∘ v) x‖≤K*(1+‖x‖)^r := by
  have p0:0<p := by linarith
  obtain ⟨c,_,_,_,_,_,_,a,_,L,cf,pf,b⟩ := VisitTerminalBetaOriginalObservedPhysicalData.actual μ f hμ hf hp ht
    (fun j=>(j+1)*j) (fun j=>by obtain ⟨K,k,H⟩:=hj j;exact ⟨K,zero_le_one.trans k,H⟩)
    η i mass (h:=0) le_rfl (by norm_num) h (by norm_num)
  have var : VisitTerminalRowLikelihood.var (gain p) ((VisitTerminalPaddedFrame.rho η)⁻¹^2) p 0=1-(gain p)^2 := by
    unfold VisitTerminalRowLikelihood.var VisitTerminalRankLift.gain
    rw [sq_sqrt (by positivity)]
    field_simp;ring
  let N := ((volume : Measure X).prod (volume : Measure X)).prod (volume : Measure X)
  let : N.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let γ := stdGaussian X
  have read : V0903TimePhysicalKL.moved (fun _=>μ) (fun _=>η) i (gain p) 0 =
      ((μ.prod γ).prod γ).map (fun z=>
        (VisitTerminalFrozenSide.side (VisitTerminalPaddedFrame.ncol η i) z.1,
         VisitTerminalMarkedBayes.center (gain p) 0 (VisitTerminalFrozenSide.pair
           (VisitTerminalPaddedFrame.act η) (VisitTerminalPaddedFrame.ldir η) z.1)+
           sqrt (VisitTerminalRowLikelihood.var (gain p) ((VisitTerminalPaddedFrame.rho η)⁻¹^2) p 0) • z.2)) := by
    simp only [V0903TimePhysicalKL.moved,V0903OUFibre.observe,VisitTerminalMarkedBayes.center,
      var,zero_smul,add_zero]; rfl
  have same := VisitTerminalBetaDensityVersion.same N v _ cv cf.continuous (fun x=>(pv x).le)
    (fun x=>(pf x).le) (law.symm.trans (read.trans L))
  rw [same]
  obtain ⟨K,k,r,b₀⟩ := b 0
  refine ⟨(cf.log (fun x=>(pf x).ne')).of_le (by norm_num),K,k,r,?_⟩
  intro x
  have bx := b₀ x
  change ‖iteratedFDeriv ℝ 1 _ x‖≤_ at bx
  rwa [norm_iteratedFDeriv_one] at bx
end
end ColdStartV13.V0903TimeAnalyticRead
#assert_standard_axioms ColdStartV13.V0903TimeAnalyticRead.original
#assert_standard_axioms ColdStartV13.V0903TimeAnalyticRead.retained
