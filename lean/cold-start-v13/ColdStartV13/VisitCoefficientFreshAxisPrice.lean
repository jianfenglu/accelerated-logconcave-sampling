import ColdStartV13.VisitCoefficientFreshPhysicalCenter
/-! The genuine skew scalar trajectory at the current W, integrated under
the current full law, costs at most twice the Hessian at the true input
center. The test slots remain precisely z and the columns of Q. -/
namespace ColdStartV13.VisitCoefficientFreshAxisPrice
open Finset Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.VisitProjectionWeights
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientFreshRefresh ColdStartV13.VisitCoefficientJointFramePrice
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.V13PosteriorForce
open ColdStartV13.ClockPathSpareRieszBank ColdStartV13.ClockPhysicalAxisIntegralPrice
open ColdStartV13.ClockActualHistoryMeanPrice ColdStartV13.ClockActualAxisWeightedWitness
open ColdStartV13.GainSkewRegularity
open scoped ENNReal
noncomputable section
variable {p H d : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "Y" => ArraySpace (Total p H+1) d
local notation "N" => Fin (Module.finrank ℝ X)

set_option maxHeartbeats 900000 in
theorem skew_axis (P : Measure X) [IsProbabilityMeasure P] {β : ℝ} (hβ₀ : 0<β) (hβ : β^2<1)
    (ζ : Reduction p H) (j : Fin (size p H)) (s θ : ℝ)
    (he : mass (full β (localRetained ζ j s θ))=β^2)
    (F : Frame p q L X) (x : X) (i : Clock p) (path : List (Clock p))
    (hj : ((physicalWeights p H).get j).1=nodePath i path)
    {U : X→ℝ} {κ a r u : ℝ} (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hsmall : a*r^2≤1) (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : X) (hmode : ∀ x,U x₀≤U x)
    (hu : 0<u) (hu1 : u<1) (S : (X×X)→ℝ→X) (hS : ∀ z,S z 0=z.2 ∧ ∀ t∈Icc 0 u, HasDerivWithinAt (S z)
      (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2)) (z.1+(r*t) • S z t)) (Icc 0 u) t) :
    let e := full β (localRetained ζ j s θ)
    let law := (sourceRetainedJoint P (axis β e) β).fst
    let c := center (H:=H) F x i path
    let W := readBlock (d:=d) (noise j).castSucc
    let Vb := fun (y : Y) k=>column P β (normalizedRead β e y) k
    let f := scaledPotential U a
    (∫⁻ y,∑ k : Option N,ENNReal.ofReal (∫ t in (0:ℝ)..u,observationHessian f (r*√(1-t^2))
      (c y+(r*t) • S (c y,W y) t) (Vb y k)) ∂law)≤
    2*(∫⁻ y,∑ k : Option N,ENNReal.ofReal (smoothHessian (gibbs f) r (c y) (Vb y k) (Vb y k)) ∂law) := by
  intro e law c W Vb f
  let ii := (noise j).castSucc
  have h0 : e ii=0 := zero_W ζ j s θ β
  let cost := fun (y : Y)=>∑ k : Option N,ENNReal.ofReal (∫ t in (0:ℝ)..u,observationHessian f (r*√(1-t^2))
    (c y+(r*t) • S (c y,W y) t) (Vb y k))
  have hc : Measurable c := (center_cont F x i path).measurable
  have hW : Measurable W := W.continuous.measurable
  have hV (k : Option N) : Measurable (fun y=>Vb y k) :=
    ((column_cont P hβ k).comp (normalizedRead β e).continuous).measurable
  have hcost : Measurable cost := by
    apply Finset.measurable_sum
    intro k _
    simp only [f,integrated_actual_axis_eq ha]
    apply Measurable.ennreal_ofReal
    apply Measurable.const_mul
    let arg := fun y : Y=>((c y,W y),Vb y k)
    have harg : Measurable arg := (hc.prodMk hW).prodMk (hV k)
    let act := fun z : (X×X)×X=>actualAxisQuadratic (U:=U) a r u S z.1.1 z.1.2 (WithLp.ofLp z.2)
    have hact : Measurable act := actual_axis_quadratic_measurable hk ha hr hr1 hU hsc hLip x₀ hmode hu hu1 S hS
    change Measurable (act ∘ arg)
    exact hact.comp harg
  change (∫⁻ y,cost y ∂law)≤_
  rw [expectation P hβ₀ hβ e he ii h0 cost hcost,←lintegral_const_mul' 2 _ (by norm_num)]
  apply lintegral_mono;intro y
  have hc' (w : X) : c (refresh ii w y)=c y := refresh_center F x i path j hj w y
  have hW' (w : X) : W (refresh ii w y)=w := refresh_read ii w y
  have hv' (w : X) (k : Option N) : Vb (refresh ii w y) k=Vb y k :=
    congrArg (fun a =>column P β a k) (refresh_score ii h0 β w y)
  simp only [cost,hc',hW',hv']
  exact fixed_axis_dt_columns hk ha hr hr1 hsmall hU hsc hLip x₀ hmode hu hu1 S hS (c y) (Vb y)
end
end ColdStartV13.VisitCoefficientFreshAxisPrice
#print axioms ColdStartV13.VisitCoefficientFreshAxisPrice.skew_axis
