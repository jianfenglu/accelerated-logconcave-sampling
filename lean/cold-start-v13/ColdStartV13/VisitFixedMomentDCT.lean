import ColdStartV13.VisitUniformFamilyLift
import ColdStartV13.VisitGainLocalBounds
import ColdStartV13.VisitTameIntegrand
import ColdStartV13.VisitRawDominatedPair
namespace ColdStartV13.VisitFixedMomentDCT
open MeasureTheory Filter Set
open scoped Topology
open ColdStartV13.VisitJetPolyPrice ColdStartV13.VisitFamilyPoly ColdStartV13.VisitTranslatedPolyIntegral
open ColdStartV13.VisitNativePairAdjoints ColdStartV13.ExponentialSquareMoment
noncomputable section
set_option maxHeartbeats 700000
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
theorem pair (μ : Measure E) [IsFiniteMeasure μ] (hm : HasMoment μ) (t : ℝ) (D : Set ℝ) (hD : D∈𝓝 t)
    (F R : ℝ→E→ℝ) (hF : ∀s∈D,Continuous (F s)) (hR : AEStronglyMeasurable (R t) μ)
    (hpF : Family (fun i : D=>F i.val)) (hpR : Family (fun i : D=>R i.val))
    (hDer : ∀s∈D,∀x,HasDerivAt (fun r=>F r x) (R s x) s) :
    HasDerivAt (fun s=>∫ x,F s x ∂μ) (∫ x,R t x ∂μ) t := by
  have ht := mem_of_mem_nhds hD
  obtain ⟨C,hC,k,hp⟩ := hpR.bound
  let W := fun x : E=>C*(1+‖x‖)^k
  have hW : Integrable W μ := poly_int hm ⟨C,hC,k,fun x=>by
    dsimp [W]; rw [abs_of_nonneg (by positivity : 0≤C*(1+‖x‖)^k)]⟩ (by dsimp [W]; fun_prop)
  have hF₀ : Integrable (F t) μ := poly_int hm (by
    obtain ⟨A,hA,j,hj⟩ := hpF.bound
    exact ⟨A,hA,j,hj ⟨t,ht⟩⟩) (hF t ht)
  have hs : ∀ᶠ s in 𝓝 t,s∈D := hD
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=F) (F':=R) hD
    (hs.mono (fun s hs=>(hF s hs).aestronglyMeasurable)) hF₀ hR
    (ae_of_all _ (fun x s hs=>hp ⟨s,hs⟩ x)) hW (ae_of_all _ (fun x s hs=>hDer s hs x))).2
end
end ColdStartV13.VisitFixedMomentDCT
#print axioms ColdStartV13.VisitFixedMomentDCT.pair
