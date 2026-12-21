import ColdStartV13.V0903QuantitativeBorelLength
import ColdStartV13.V0903TimeAnalyticRead
import ColdStartV13.VisitTerminalOriginalTargetReference
import ColdStartV13.VisitFullArrayThirdChart
import ColdStartV13.VisitTerminalSameDensityTame

/-! Pointwise uniqueness of the old charted full law gives the SAME old
position and momentum score for the precision and length estimates; their
kernels of projected scores need not use the same version. -/
namespace ColdStartV13.V0903QuantitativeTerminalMeans
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap Real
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
open RelativeDeBruijn (densityLaw logRatio)
open V0903TimeOriginalFamily (fill)
open VisitTerminalRankLift (gain)
open VisitTerminalPaddedFrame (act ldir)
open VisitTerminalOriginalPhaseVectors (momentum position)
open VisitTerminalCalibratedDirect (lo hi)
open OuterTableColumns (bracketMeasure)
open VisitArrayConditioning (ArraySpace)
open VisitAmbientGainPDE (raw)
open VisitChartContinuity (obs)
open VisitJointPhaseWhite (Joint)
open Filter
open GibbsCurvature (scaledPotential gibbs)
open GaussianConvolution (smoothedPotential)
open V0903QuantitativeSignedRead (signed)
noncomputable section
variable {d:ℕ}
local notation "X" => Space d
local notation "Wn" => VisitStackAuxiliaryFullLabels.size

def full {m:ℕ}(L:ℝ)(μ:Measure (State d (m+1)))(f:State d (m+1)→ℝ)(J:X→ℝ)(η:Fin m→ℝ):ℝ:=
  let Y:=fun z:State d (m+1)=>z.1
  let T:=fun z:State d (m+1)=>fun j:Fin m=>peek j.castSucc z
  let X₀:=peek (d:=d) (Fin.last m)
  ∫p,signed (μ.prod (stdGaussian X)) (hi Y T X₀ η p)
    ((position f J) ∘ Prod.fst) ((momentum f (ldir η)) ∘ Prod.fst) ∂bracketMeasure L

def low {m:ℕ}(L:ℝ)(μ:Measure (State d (m+1)))(f:State d (m+1)→ℝ)(J:X→ℝ)(η:Fin m→ℝ)(i:Fin m)(h:ℝ→ℝ):ℝ:=
  let Y:=fun z:State d (m+1)=>z.1
  let T:=fun z:State d (m+1)=>fun j:Fin m=>peek j.castSucc z
  let X₀:=peek (d:=d) (Fin.last m)
  ∫p,signed ((μ.prod (stdGaussian X)).prod (stdGaussian X)) (lo Y T X₀ η i (h p) p)
    (fun w=>position f J w.1.1) (fun w=>momentum f (ldir η) w.1.1+(1+h p) • momentum f (act η-ldir η) w.1.1) ∂bracketMeasure L

theorem coincide {m:ℕ}(C:State d (m+1)≃State d (m+1))(hC:ContDiff ℝ 3 C)(hI:ContDiff ℝ 3 C.symm)
    (k:Joint X→ℝ)(hk:ContDiff ℝ 2 k)(pk:∀z,0<k z)(b:Fin (m+1)→ℝ)
    (f:State d (m+1)→ℝ)(cf:Continuous f)(pf:∀z,0<f z)
    (eq:densityLaw (vol d (m+1)) (obs C (raw k b))=densityLaw (vol d (m+1)) f):
    obs C (raw k b)=f:=by
  let : (vol d (m+1)).IsAddHaarMeasure:=by unfold vol;infer_instance
  obtain ⟨cr,pr⟩:=VisitAmbientGainPDE.raw_jets k hk pk b
  obtain ⟨_,co,po⟩:=VisitFullArrayChart.positive_C2_density_of_chart (vol d (m+1)) C hC hI _ cr pr
  exact VisitTerminalSameDensityTame.same _ _ f co.continuous cf (fun z=>(po z).le) (fun z=>(pf z).le) eq

theorem actual (D:Data d)(hist:ℕ→ℝ×ℝ)(step:ℕ)(ζ:Reduction D.p ((D.H-1)+1))
    (E:B D.p (D.H-1) d≃B D.p (D.H-1) d)
    (row:∀x,let z:=draw 0 0 (pack D.p (D.H-1) d x)
      (native E x).1=VisitContinuousReadoutGrowth.rootReadout D.frame 0 0 1 z ∧
      (native E x).1=x.1+(1/2:ℝ) • peek (slot none) (native E x) ∧
      ∀w:N D.p (D.H-1),(peek (slot (some (.inl w))) (native E x),peek (slot (some (.inr w))) (native E x))=
        actualLocalReadout D.frame 0 0 w.val zeroGain z)
    (cC:ContDiff ℝ 3 (native E))(i:Fin (VisitActualTraceSlots.physicalCount D.p (D.H-1)+Wn D.p (D.H-1)))
    (f:ℝ→State d (M D.p (D.H-1))→ℝ)(h:ℝ→ℝ)(mh:Measurable h):
    let I:=Set.Ioo VisitLengthDensity.lo VisitLengthDensity.hi
    let n:=D.H-1
    let η:=physicalCoeffs ζ
    let Λ:=phaseLaw D.frame n (Precision.ξ D.A D.k D.κ) hist (step+1)
    let μ:=fun s=>(fill Λ (spareCompletion (η s))).map (native E)
    let prior:=gibbs (scaledPotential D.U D.a)
    let r:=sqrt (1-(1/2:ℝ)^2)
    let J:=smoothedPotential prior r
    (∀s∈I,μ s=densityLaw (vol d (M D.p n)) (f s) ∧
      VisitFiniteGaussianProjection.TameRatio (f s) 1 ∧ ContDiff ℝ 2 (f s) ∧ IsProbabilityMeasure (μ s) ∧
      ∀x,DifferentiableAt ℝ (fun t=>f t x) s) →
    Measurable (fun s:I=>full D.L (μ s) (f s) J (η s)) ∧
    Measurable (fun s:I=>low D.L (μ s) (f s) J (η s) i h):=by
  intro I n η Λ μ prior r J src
  let :IsProbabilityMeasure Λ:=(ScheduledComparisonLaw.phaseLaw_hasMoment D.frame n _ hist (step+1)).1
  have hr:0<r:=by dsimp only [r];norm_num
  have hr':r≤1:=by dsimp only [r];exact Real.sqrt_le_one.mpr (by norm_num)
  obtain ⟨_,_,_,_,_,lj,_,_⟩:=VisitTerminalOriginalTargetReference.actual D.hk D.pars.1 D.hsc D.hU D.hlip D.x₀ D.hmode hr hr'
  have cη:Continuous η:=(contDiff_pi.2 (fun j=>contDiff_id.mul contDiff_const):ContDiff ℝ 1 η).continuous
  have pf(s:ℝ)(hs:s∈I):∀x,0<f s x:=(VisitTerminalBetaTameLogGradient.actual (f s) (src s hs).2.1).1
  have data(s:ℝ)(hs:s∈I): MemLp (position (f s) J) 2 (μ s) ∧ ∀u,MemLp (momentum (f s) u) 2 (μ s):=by
    obtain ⟨eq,_,df,hμ,_⟩:=src s hs
    let :IsProbabilityMeasure (μ s):=hμ
    obtain ⟨mom,h₄,_,_⟩:=V0903TimeAnalyticRead.original D hist step ζ E row ⟨hs.1.le,hs.2⟩ (f s) df.continuous (pf s hs) eq
    obtain ⟨v,_,_,_,u⟩:=VisitTerminalOriginalPhaseVectors.actual (μ s) mom (f s) df (pf s hs) h₄ J lj
    exact ⟨u.mono_exponent (by norm_num),fun j=>(v j).2.mono_exponent (by norm_num)⟩
  exact V0903QuantitativeBorelLength.actual Λ (native E) cC.continuous.measurable η cη i I f
    (fun s hs=>(src s hs).2.2.1.continuous.measurable) (fun s hs=>(src s hs).2.2.2.2)
    (fun s hs=>((src s hs).2.2.1.differentiable (by norm_num)).log (fun x=>(pf s hs x).ne'))
    J lj.continuous.measurable h mh D.L (by exact_mod_cast D.pars.2.2) (fun s hs=>(data s hs).1) (fun s hs=>(data s hs).2)
end
end ColdStartV13.V0903QuantitativeTerminalMeans
#assert_standard_axioms ColdStartV13.V0903QuantitativeTerminalMeans.coincide
#assert_standard_axioms ColdStartV13.V0903QuantitativeTerminalMeans.actual
