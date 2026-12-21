import ColdStartV13.VisitTerminalNativeAllDensityJets
import ColdStartV13.VisitTerminalActualRetainedCovariance
import ColdStartV13.VisitNativeUnitTameDensity
import Mathlib.MeasureTheory.Measure.OpenPos
namespace ColdStartV13.VisitTerminalSameDensityTame
open Set MeasureTheory ProbabilityTheory Real ContinuousLinearMap
open ColdStartV13.RelativeDeBruijn ColdStartV13.VisitStackPriceCalculus
open ColdStartV13.VisitStackFiniteJetEnvelope ColdStartV13.VisitTerminalAllNodeFiniteJets
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitFiniteGaussianProjection ColdStartV13.VisitTerminalImpulseFiber
open ColdStartV13.VisitTerminalFiberDensity ColdStartV13.VisitTerminalUnitTaggedDensity
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitController ColdStartV13.VisitTriangularTrace
open ColdStartV13.ComparisonTableTree ColdStartV13.ExponentialSquareMoment
open ColdStartV13.VisitTerminalPaddedFrame
open scoped ContDiff NNReal
noncomputable section
set_option maxHeartbeats 750000

theorem same {X:Type*}[TopologicalSpace X][MeasurableSpace X][OpensMeasurableSpace X]
    (m:Measure X)[SigmaFinite m][m.IsOpenPosMeasure](f g:X→ℝ)(hf:Continuous f)(hg:Continuous g)
    (pf:∀x,0≤f x)(pg:∀x,0≤g x)(eq:densityLaw m f=densityLaw m g):f=g:=by
  have ez:= (withDensity_eq_iff_of_sigmaFinite (μ:=m) hf.measurable.ennreal_ofReal.aemeasurable hg.measurable.ennreal_ofReal.aemeasurable).1 eq
  apply Measure.eq_of_ae_eq (μ:=m) _ hf hg
  filter_upwards [ez] with x hx
  simpa only [Function.comp_apply,ENNReal.toReal_ofReal (pf x),ENNReal.toReal_ofReal (pg x)] using congrArg ENNReal.toReal hx

theorem priced {S:Type*}[NormedAddCommGroup S][NormedSpace ℝ S]
    (C:S→S)(hC:FiniteJet 2 C):Priced C:=by
  obtain ⟨D,hD,hJ⟩:=hC.2
  let B:ℝ≥0:=⟨D,zero_le_one.trans hD⟩
  have hl(x:S):‖fderiv ℝ C x‖₊≤B:=by
    rw [←NNReal.coe_le_coe,coe_nnnorm,←norm_iteratedFDeriv_one]
    exact hJ 1 (by norm_num) (by norm_num) x
  have hdl(x:S):‖fderiv ℝ (fderiv ℝ C) x‖₊≤B:=by
    rw [←NNReal.coe_le_coe,coe_nnnorm,←norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact hJ 2 (by norm_num) le_rfl x
  have hd:=hC.1.differentiable (by simp)
  have hdd: Differentiable ℝ (fderiv ℝ C):=(hC.1.fderiv_right (m:=1) (by simp)).differentiable_one
  exact ⟨B,B,hd,lipschitzWith_of_nnnorm_fderiv_le hd hl,lipschitzWith_of_nnnorm_fderiv_le hdd hdl⟩

theorem reindexed {d n m:ℕ}(e:n=m)(μ:Measure (State d n))
    (h:∃f:State d n→ℝ,μ=densityLaw (vol d n) f ∧ ContDiff ℝ 2 f ∧ TameRatio f 1):
    ∃f:State d m→ℝ,reindex e μ=densityLaw (vol d m) f ∧ ContDiff ℝ 2 f ∧ TameRatio f 1:=by
  subst m;exact h

/-- The very same analytic postchart density may be used in the already verified
Gaussian envelopes for the original tagged source. No exchange of pointwise density
versions inside derivative ratios, no assumption about conditional tails. -/
theorem actual {grid rows d n:ℕ}{q L:ℝ}(F:Frame rows q L (Space d))(depth:ℕ){ξ:ℝ}(hξ:0<ξ)
    (hist:ℕ→ℝ×ℝ)(j H nw time:ℕ)(hp:1≤grid)(a b:ℝ)(paths:Fin nw→List (Edge grid))
    (hi:Function.Injective paths)(ζ:Fin (paddedRows grid H nw a b).length→ℝ)(hζ:∀i,0≤ζ i)(hζ':∀i,ζ i≤1)
    (hh:(paddedRows grid H nw a b).length+1=n)(C:State d n≃State d n)
    (hC:FiniteJet 2 C)(hI:FiniteJet 2 C.symm)
    (f:State d n→ℝ)(hf:ContDiff ℝ ω f)(pf:∀x,0<f x)
    (hM:(reindex hh (inputLaw F depth ξ hist j H nw time a b paths ζ)).map C=densityLaw (vol d n) f):
    TameRatio f 1:=by
  have p₀:=VisitNativeUnitTameDensity.raw F depth hξ hist j H nw time hp a b paths hi ζ hζ hζ'
  obtain ⟨g,hg,hgC,ht⟩:=VisitNativeUnitTameDensity.observed _ C (hC.1.of_le (by simp)) (hI.1.of_le (by simp))
    (priced _ hC) (priced _ hI) (reindexed hh _ p₀)
  let : (vol d n).IsAddHaarMeasure:=by unfold vol;infer_instance
  have pg(x:State d n):0≤g x:=by
    obtain ⟨_,_,D,_,c,_,_,hD,_,_,_,_,hLow,_⟩:=ht
    exact (show 0≤D*exp (-c*‖x‖^2) by positivity).trans (hLow x)
  have eq:=same (vol d n) f g hf.continuous hgC.continuous (fun x=>(pf x).le) pg (hM.symm.trans hg)
  exact eq.symm ▸ ht
end
end ColdStartV13.VisitTerminalSameDensityTame
#print axioms ColdStartV13.VisitTerminalSameDensityTame.actual
