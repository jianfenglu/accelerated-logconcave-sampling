import ColdStartV13.VisitTestedScorePrice
import ColdStartV13.VisitEulerianFluxCancellation
namespace ColdStartV13.VisitPairConvection
open MeasureTheory
open ColdStartV13.VisitTestedScorePrice ColdStartV13.VisitJetPolyPrice ColdStartV13.VisitNativePairAdjoints
open ColdStartV13.VisitEulerianFluxCancellation ColdStartV13.VisitAggregateAdjoint ColdStartV13.VisitDensityRatioCalculus
open ColdStartV13.VisitRawLogPrice ColdStartV13.ExponentialSquareMoment ColdStartV13.RelativeDeBruijn
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
set_option maxHeartbeats 600000
/-- The convection of the same product of two score reads integrates to zero;
no compact support or boundedness of the relative scores is assumed. -/
theorem pair_cancel (m : Measure E) [m.IsAddHaarMeasure] (p q : E→ℝ) (W : E→E)
    (hp : ContDiff ℝ 1 p) (hP : ∀ z,0<p z) (hq : RatioTwo q)
    (hs : Jet (fderiv ℝ (Real.log ∘ p))) (hW : Jet W)
    [IsFiniteMeasure (densityLaw m p)] (hm : HasMoment (densityLaw m p)) (u v : E) :
    let L := fun x=>Real.log (p x/q x)
    let φ := fun x=>dir L u x*dir L v x
    Integrable (conv p φ W) (densityLaw m p) ∧ (∫ x,conv p φ W x ∂densityLaw m p)=0 := by
  intro L φ
  have hL := relative_jet p q hp.differentiable_one (hq.smooth.differentiable (by norm_num)) hP hq.pos hs (ratio_jet hq)
  let mulL : ℝ→L[ℝ]ℝ→L[ℝ]ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hφ : Jet φ := by
    have h := (Jet.linear_after mulL (dir_jet L hL u)).apply (dir_jet L hL v)
    simpa only [Function.comp_apply,mulL,ContinuousLinearMap.lsmul_apply,smul_eq_mul,φ] using h
  let b := Module.finBasis ℝ E
  have hC (i : Fin (Module.finrank ℝ E)) : Jet (coord b W i) := Jet.linear_after (b.coord i).toContinuousLinearMap hW
  exact cancel m p φ W b hp hP hφ.smooth hW.smooth hm (fun i=>grows_real (dir_jet _ hs (b i)).val)
    (grows_real hφ.val) (fun i=>hφ.dir_poly (b i)) (fun i=>grows_real (hC i).val) (fun i=>(hC i).dir_poly (b i))
end
end ColdStartV13.VisitPairConvection
#print axioms ColdStartV13.VisitPairConvection.pair_cancel
