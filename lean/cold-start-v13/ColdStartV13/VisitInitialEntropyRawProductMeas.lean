import ColdStartV13.VisitInitialEntropyOriginalFibre
import ColdStartV13.VisitInitialEntropyDeltaJoint
import ColdStartV13.VisitInitialRawMarkDerivative

namespace ColdStartV13.VisitInitialEntropyRawProductMeas
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitInitialEntropyOriginalFibre
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitInitialEntropyDeltaJoint ColdStartV13.VisitInitialRawMarkDerivative
open ColdStartV13.VisitFreshChartControls ColdStartV13.VisitFreshInitialLogPrices
open ColdStartV13.VisitCoefficientInitialEndpoint ColdStartV13.VisitCoefficientInitialPiolaLift
open ColdStartV13.VisitFreshOutputEnergy ColdStartV13.VisitCoefficientInitialNativePrice
open ColdStartV13.VisitInitialLagMarkedEnergy ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitComplementCoordinates
open ColdStartV13.VisitCoefficientInitialNativeLag
open scoped ENNReal
noncomputable section

variable {d m : ℕ}
local notation "X" => Space d
local notation "S" => State d m

/-- Joint in true physical x, length s, root momentum, and raw
normalized score. The conditional source may then be substituted
using measurable complex-history score, not a uniform side price. -/
theorem joint (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (θ : X→X≃ᵐX) (hθ : Matches C t θ) :
    Continuous (fun y : (ℝ×X)×(X×X)=>
      slotProduct C t y.1.2 y.1.1 θ y.2.1 y.2.2) := by
  have hA : 90≤C.A := by have := C.hA;omega
  have hv : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  let ψ := fun y : X×X=>θ y.1 y.2
  obtain ⟨hψ,hc⟩ := initial_control hA C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode (2*t) hv θ hθ
  obtain ⟨θ',ht',_,_,hj,_⟩ := actual_initial_prices hA C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode (2*t) hv
  have he : θ'=θ := by
    funext a
    apply MeasurableEquiv.ext
    funext v
    exact (ht' a v).trans (hθ a v).symm
  subst θ'
  have hs : 2*t/2=t := by ring
  simp only [hs] at hj
  change ContDiff ℝ 2 (logChart C t θ) at hj
  let ins := fun y : (ℝ×X)×(X×X)=>(y.1.2,y.2.1)
  have hI : Continuous ins := continuous_fst.snd.prodMk continuous_snd.fst
  have hMap : Continuous (fun y=>liftMap ψ (ins y)) :=
    (liftMap_diff ψ (hψ.of_le (by norm_num)) (fun z=>(hc z).1.ne')).continuous.comp hI
  have hJ : Continuous (fun y=>fderiv ℝ (logChart C t θ) (ins y)) :=
    (hj.continuous_fderiv (by norm_num)).comp hI
  have hZ : Continuous (fun y : (ℝ×X)×(X×X)=>y.2.2) := continuous_snd.snd
  have hS : Continuous (fun y : (ℝ×X)×(X×X)=>y.1.1) := continuous_fst.fst
  have hd : Continuous (fun y=>mark C.frame t (ins y).1 (ins y).2 .delta) :=
    (VisitInitialEntropyDeltaJoint.actual C ht 1).continuous.comp hI
  unfold slotProduct
  apply ENNReal.continuous_ofReal.comp
  apply Continuous.abs
  apply continuous_finsetSum
  intro i _
  let a := split (basisDir (true,i))
  have hL : Continuous (fun y=>(liftMap ψ (ins y)) a) := hMap.clm_apply continuous_const
  have hm : Continuous (fun y=>((liftMap ψ (ins y)) a).2-a.2) := hL.snd.sub continuous_const
  exact ((hJ.clm_apply hL).add (hS.mul (hZ.inner hm))).mul
    (((EuclideanSpace.proj i : X→L[ℝ]ℝ).continuous).comp hd)


/-- Actual joint raw score test, written continuously before any
disintegration or parameter-law averages. -/
theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (θ : X→X≃ᵐX) (hθ : Matches C t θ)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hP : ∀y,0<k y)
    (p s : ℝ) (b : Fin (m+1)→ℝ) :
    Continuous (fun y : State d (m+1)=>
      slotProduct C t y.1 s θ (readBlock 0 y.2) (rawZ k p b y)) := by
  let f : State d (m+1)→ℝ×X := fun y=>(s,y.1)
  let z : State d (m+1)→X := fun y=>readBlock (0 : Fin (m+1)) y.2
  let v : State d (m+1)→X := rawZ k p b
  have hf : Continuous f := continuous_const.prodMk continuous_fst
  have hz : Continuous z := (readBlock (0 : Fin (m+1))).continuous.comp continuous_snd
  have hv : Continuous v := (raw_smooth k hk hP p b).continuous
  let G : State d (m+1)→(ℝ×X)×(X×X) := fun y=>(f y,(z y,v y))
  have hG : Continuous G := hf.prodMk (hz.prodMk hv)
  let Q : (ℝ×X)×(X×X)→ℝ≥0∞ :=
    fun y=>slotProduct C t y.1.2 y.1.1 θ y.2.1 y.2.2
  have hQ : Continuous Q := joint C ht θ hθ
  change Continuous (Q ∘ G)
  exact hQ.comp hG

#print axioms joint
#print axioms actual
end
end ColdStartV13.VisitInitialEntropyRawProductMeas
