import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalRegularTransport
import ColdStartV13.V0808GainChronologicalMarkRegularity
import ColdStartV13.PolynomialMoment

/-! Genuine high L² on the same fixed chronological side.  The
positive high joint law has the native density and the already derived
Gaussian envelope. The two mark bounds are consequences of their
spatial polynomial estimates, not imposed square-integrability or
altered high laws. The scaled numerical payment is a separate step. -/
namespace ColdStartV13.V0808GainChronologicalHighL2
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.V0808GainNativeSplitOrigin.Split (erase latentMap latent_measurable lawSource)
open ColdStartV13.V0808GainConditionalHaar.SideFibres (retainedSwap)
open ColdStartV13.VisitNativeTraceRead (peek atom peek_atom)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.V0808GainChronologicalRegularLog (logAt PointJets)
open ColdStartV13.V0808GainChronologicalMarkRegularity (MarkJets)
open ColdStartV13.V0808GainConditionalHaar.CanonicalFibre (canonicalSpare)
open ColdStartV13.V0808GainConditionalHaar.RowMass (rowMass rowMass_continuous rowMass_pos)
open ColdStartV13.V0808GainConditionalHaar.NativeConditional (sideTotal sideTotal_pos)
open ColdStartV13.V0808GainSameLawObservation (observeKernel observeKernel_apply observeKernel_markov)
open ColdStartV13.V0808GainUpperSideThinRelativeDensity (positionOffset)
open ColdStartV13.V0808InitialSideFrame (gain)
open ColdStartV13.VisitMomentumRegression (absoluteGain)
open ColdStartV13.VisitSparePrecisionSpeed (spare_observation_bounds)
open ColdStartV13.VisitPositionMixedScore (posScore)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open scoped ENNReal ContDiff MeasureTheory ProbabilityTheory
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "Y" => X×X
local notation "S" n:max => State d n
local notation "A" n:max => ArraySpace n d

/-- The original retained source omits precisely the last momentum
coordinate, before any disintegration or Markov-kernel comparison. -/
theorem supported (η : Fin n→ℝ) (E : S (n+1)≃S (n+1))
    (hE : Continuous E) (hSp : ∀y,peek (Fin.last n) (E y)=peek (Fin.last n) y)
    (ρ : Measure (X×X)) (τ : Measure (A (n+1))) :
    ∀ᵐ y ∂(retainedSwap (lawSource id η E ρ τ).fst).fst,
      readBlock (Fin.last n) y=0 := by
  let j := Fin.last n
  let p : (X×X)×A (n+1)→A (n+1) := fun z=>(latentMap id η E z).1.2
  have hm := latent_measurable id measurable_id η E hE
  have hmap : (retainedSwap (lawSource id η E ρ τ).fst).fst=(ρ.prod τ).map p := by
    rw [retainedSwap,lawSource,Measure.fst,Measure.fst,
      Measure.map_map measurable_fst MeasurableEquiv.prodComm.measurable,
      Measure.map_map (measurable_fst.comp MeasurableEquiv.prodComm.measurable) measurable_fst,
      Measure.map_map ((measurable_fst.comp MeasurableEquiv.prodComm.measurable).comp
        measurable_fst) hm]
    apply congrArg (fun read : (X×X)×A (n+1)→A (n+1)=>(ρ.prod τ).map read)
    funext z
    rfl
  rw [hmap]
  have hp : Measurable p := hm.fst.snd
  refine (ae_map_iff hp.aemeasurable
    (measurableSet_eq_fun (readBlock j).continuous.measurable measurable_const)).2
    (ae_of_all _ fun z=>?_ )
  change peek j (E (erase j _))=0
  rw [hSp,erase,map_sub,peek_atom,ite_eq_left rfl,sub_self]

/-- Exact canonical high law has an exponential square moment, computed
with the actual position marginal and native momentum observation. -/
theorem moment (j : Fin n) (y : A n) (ν : Measure X) [IsProbabilityMeasure ν]
    (f : S n→ℝ) [IsMarkovKernel (canonicalSpare j f)] (hf : TameRatio f 1)
    (hν : ν=densityLaw volume (fun x=>rowMass j y f x/sideTotal j y f))
    (J : X→ℝ) (hJ : Continuous J) {c v : ℝ}
    (hc : 0≤c) (hc₁ : c≤1/128) (hv : 10≤v)
    (hU : PointJets J (logAt c f j y J v)) :
    let Q := (canonicalSpare j f).comap (fun x : X=>(x,y))
      (measurable_id.prodMk measurable_const)
    HasMoment (ν ⊗ₘ observeKernel Q (gain c v)) := by
  intro Q
  let U := logAt c f j y J v
  let B := positionOffset j y f (sideTotal j y f) J
  let K := observeKernel Q (gain c v)
  let : IsMarkovKernel K := observeKernel_markov Q _
  obtain ⟨fC,C₀,A₀,b₀,_,_,hC₀,hA₀,hb₀,_,_,hUp,hLow,_⟩ := hf
  have hPos (z : S n) : 0<f z := (mul_pos hA₀ (Real.exp_pos _)).trans_le (hLow z)
  have hT : 0<sideTotal j y f := sideTotal_pos j y f fC.continuous hPos hC₀ hb₀ hUp
  have hC := rowMass_continuous j y f fC.continuous hPos hC₀ hb₀ hUp
  have hP := rowMass_pos j y f fC.continuous hPos hC₀ hb₀ hUp
  have hB : Measurable B := (hC.measurable.div_const _).log.add hJ.measurable
  have hV : ν=volume.withDensity (fun x=>ENNReal.ofReal (Real.exp (B x-J x))) := by
    rw [hν]
    apply congrArg (Measure.withDensity volume)
    funext x
    change ENNReal.ofReal (rowMass j y f x/sideTotal j y f)=
      ENNReal.ofReal (Real.exp (Real.log (rowMass j y f x/sideTotal j y f)+J x-J x))
    rw [add_sub_cancel_right,Real.exp_log (div_pos (hP x) hT)]
  have hBeta : (gain c v)^2<1 := by
    rw [gain,max_eq_right hv]
    have h := (spare_observation_bounds hc hc₁ hv).2.2.1
    change 1/(2*v)≤1-(absoluteGain c v)^2 at h
    have hP : 0<(1:ℝ)/(2*v) := by positivity
    linarith
  have hGain : gain c v=absoluteGain c v := by rw [gain,max_eq_right hv]
  have hSame : Function.uncurry (VisitRetainedLikelihoodBridge.relativeJointLog Q B (gain c v))=U := calc
    _=Function.uncurry (VisitRetainedLikelihoodBridge.relativeJointLog Q B (absoluteGain c v)) :=
      congrArg (fun g : ℝ=>Function.uncurry (VisitRetainedLikelihoodBridge.relativeJointLog Q B g)) hGain
    _=U := rfl
  have hUse : Measurable (Function.uncurry (VisitRetainedLikelihoodBridge.relativeJointLog Q B (gain c v))) :=
    hSame.symm ▸ hU.1.continuous.measurable
  have hLaw := VisitHardActualSource.upper_joint_density ν K Q B J hB hJ.measurable hV
    (gain c v) hBeta hUse (observeKernel_apply Q _)
  obtain ⟨b,hb,C,hC,hTail⟩ := hU.2.2.2.2
  change HasMoment (ν ⊗ₘ K)
  rw [hLaw]
  apply VisitAdjointDensityMoment.pair_density_exponential_moment hb hC
  exact ae_of_all _ fun z=>by
    apply ENNReal.ofReal_le_ofReal
    have hLogAt : VisitRetainedLikelihoodBridge.relativeJointLog Q B (gain c v) z.1 z.2=U z :=
      congrFun hSame z
    have hStd : VisitActualGaussianScoreEnvelope.stdDensity z.2=VisitComplementDensity.stdDensity z.2 :=
      rfl
    rw [hLogAt,hStd]
    exact hTail z

/-- Both physical affine marks are square-integrable at the actual
upper precision; this argument uses the exact high law rather than
removing the held affine offsets or estimating only the old score. -/
theorem marks {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [MeasurableSpace G] [BorelSpace G] (ν : Measure Y) (hν : HasMoment ν)
    {a v : ℝ} (φ : ℝ→Y→G) (h : MarkJets a φ) : MemLp (φ v) 2 ν := by
  obtain ⟨C,_,m,hG⟩ := (h.2.2.1 v).2.1
  exact PolynomialMoment.memLp_two_of_growth hν (h.2.1 v).continuous.aestronglyMeasurable
    (C:=C) m (ae_of_all _ hG)

end
end ColdStartV13.V0808GainChronologicalHighL2
#assert_standard_axioms ColdStartV13.V0808GainChronologicalHighL2.supported
#assert_standard_axioms ColdStartV13.V0808GainChronologicalHighL2.moment
#assert_standard_axioms ColdStartV13.V0808GainChronologicalHighL2.marks
