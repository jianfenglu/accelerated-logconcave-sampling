import ColdStartV13.VisitCommonMarkCoefficient
import ColdStartV13.VisitLocalLagTableEnergy
import ColdStartV13.VisitLocalPositionClockEnergy
import ColdStartV13.VisitLocalOutputTableEnergy
import ColdStartV13.VisitInitialLagMarkedEnergy
import ColdStartV13.VisitLiteralCorrectionMarks
import ColdStartV13.VisitClockMarkPolynomial
import ColdStartV13.VisitInitialPhysicalMarks
import ColdStartV13.VisitScheduledPhysicalScore
import ColdStartV13.VisitLiteralSkewMark
import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.VisitPhysicalClockReadback

namespace ColdStartV13.VisitLocalLagTableEnergy
open Set Finset MeasureTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.VisitCoefficients
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitLocalMomentumTableEnergy ColdStartV13.VisitLocalPositionClockEnergy
open ColdStartV13.VisitLocalOutputTableEnergy
open scoped ContDiff InnerProduct NNReal
/-- Scheduled source row, with all inputs and the original evaluation points explicit. -/
def MarkTableLocalLag : Prop := ∀ {r : ℝ} {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (terminal : Bool) (x : V (Fin d)) {u : ℝ} (_hu : u∈Icc (0:ℝ) 1) (Z : Marks (V (Fin d))),
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let H := lagEnergy terminal μ F hr hr1 x u Z
    let D := fderiv ℝ (lagB terminal F hr hr1 x u) Z
    let C := 8*rowBound p q+4*r
    ‖D‖≤C*a ∧
      (∀ v : Marks (V (Fin d)), ‖D v‖≤C*Real.sqrt (a*(H v.fst+H v.snd))) ∧
      (∀ w : LagSpace (V (Fin d)), ‖D.adjoint w‖≤C*Real.sqrt (a*(H w.fst+H w.snd.fst+H w.snd.snd)))
end ColdStartV13.VisitLocalLagTableEnergy

namespace ColdStartV13.VisitLocalPositionClockEnergy
open Set Finset MeasureTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.VisitCoefficients
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitLocalMomentumTableEnergy ColdStartV13.QuadratureTail
open scoped ContDiff InnerProduct NNReal
/-- Scheduled source row, with all inputs and the original evaluation points explicit. -/
def MarkTableLocalVelocity : Prop := ∀ {r : ℝ} {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (terminal : Bool) (x : V (Fin d)) {u : ℝ} (_hu : u∈Icc (0:ℝ) 1) (Z : Marks (V (Fin d))),
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let L := (Precision.bits B K s:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let H := fun w => ∑ j,smoothHessian μ (r*scale p (q^2) L j) (localFibreY F hr hr1 x Z j) w w
    let D := fderiv ℝ (fun Y : Marks (V (Fin d))=>deriv (fun t=>localClock terminal F hr hr1 x t Y) u) Z
    let C := 1024*r*(q⁻¹)^8
    ‖D‖≤C*a ∧
      (∀ v : Marks (V (Fin d)), ‖D v‖≤ C*Real.sqrt (a*(H v.fst+H v.snd))) ∧
      (∀ w : Marks (V (Fin d)), ‖D.adjoint w‖≤ C*Real.sqrt (a*(H w.fst+H w.snd)))
end ColdStartV13.VisitLocalPositionClockEnergy

namespace ColdStartV13.VisitLocalOutputTableEnergy
open Set Finset MeasureTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.GaussianConvolution ColdStartV13.ObservationDerivatives
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.VisitCoefficients
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitLocalMomentumTableEnergy
open scoped ContDiff InnerProduct NNReal
/-- Scheduled source row, with all inputs and the original evaluation points explicit. -/
def MarkTableLocalResidual : Prop := ∀ {r : ℝ} {A K s d : ℕ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (x : V (Fin d)) {u : ℝ} (_hu : u∈Icc (0:ℝ) 1) (Z : Marks (V (Fin d))),
    let _p := s*A
    let a := Precision.a A K
    let q := Precision.q A K
    let _L := (Precision.bits A K s:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hA hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let H := fun w=>tableEnergy μ F hr hr1 x Z w + outputEnergy μ F hr hr1 x u Z w
    let D := fderiv ℝ (fun B : Marks (V (Fin d)) => localResidual F hr hr1 u (x,WithLp.ofLp B)) Z
    let C := 257*r*q⁻¹
    ‖D‖≤C*a ∧
      (∀ v : Marks (V (Fin d)), ‖D v‖≤C*Real.sqrt (a*(H v.fst+H v.snd))) ∧
      (∀ w : V (Fin d), ‖D.adjoint w‖≤C*Real.sqrt (a*H w))
end ColdStartV13.VisitLocalOutputTableEnergy

namespace ColdStartV13.VisitInitialLagMarkedEnergy
open Set Finset MeasureTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.VisitInitialMarkedReadWeights
open ColdStartV13.VisitInitialFibreMarkedEnergy ColdStartV13.VisitInitialOutputMarkedEnergy
open ColdStartV13.VisitClockMarkPolynomial
open scoped ContDiff NNReal
/-- Scheduled source row, with all inputs and the original evaluation points explicit. -/
def MarkTableInitialB : Prop := ∀ {A K s d : ℕ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    {t : ℝ} (_ht : t∈Icc (0:ℝ) (1/2)) (x z : V (Fin d)),
    let a := Precision.a A K
    let q := Precision.q A K
    let F := ScheduledComparisonLaw.posteriorFrame hA hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let H := price μ F t x z
    ∀ k, First (fderiv ℝ (fun v=>mark F t x v k) z) H a (2+1792*(q⁻¹)^5)
end ColdStartV13.VisitInitialLagMarkedEnergy

namespace ColdStartV13.VisitLiteralCorrectionMarks
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowTensorPadding ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowTaylor
open ColdStartV13.ImplicitRowPhysicalScale ColdStartV13.ImplicitRowTensorSums
open ColdStartV13.GibbsCurvature ColdStartV13.SmoothGibbsCurvature ColdStartV13.V13PosteriorForce
open ColdStartV13.RegSpaceFiniteRows ColdStartV13.RegSpaceForceIdentity ColdStartV13.ForceMixing
open ColdStartV13.CumulantMajorant ColdStartV13.ClockActualFittedWeightedBanks
open ColdStartV13.ClockFittedAllSlots ColdStartV13.ClockAllSlotMatrixProduct
open ColdStartV13.VisitClockMarkPolynomial ColdStartV13.VisitInverseScoreBanks
open ColdStartV13.VisitLocalAugmentedClockRows
open ColdStartV13.VisitScheduledInverseScore
open ColdStartV13.VisitLocalPositionClockEnergy ColdStartV13.VisitShift
open scoped ContDiff
/-- Scheduled source row, with all inputs and the original evaluation points explicit. -/
def MarkTableLocalCorrectionJets : Prop := ∀ {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ r : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (terminal : Bool) (x : V (Fin d)) {u : ℝ} (_hu : u∈Icc (0:ℝ) 1)
    (Z : Joint (Fin d)) {n : ℕ} (_hn : n≤2),
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let L := (Precision.bits B K s:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let R := physicalClockRadius p q L r
    let Y := physicalClockRows terminal F hr hr1 x u
    let H := fun (z : Joint (Fin d)) w => ∑ j : Cube p,smoothHessian μ (R (.inl j)) (Y z (.inl j))
      (WithLp.toLp 2 w) (WithLp.toLp 2 w)
    let Wt := fun z w=>Real.sqrt (blockReference (fun v=>H z v/a) w)
    let P := fittedCorrection terminal F hr hr1 x u
    let coeff := coeffTensor (iteratedFDeriv ℝ (n+1) P Z)
    let c := priceC q*(a*r)
    ContDiff ℝ ω P ∧ Bound (endpointTensor coeff) (Wt Z) c c
end ColdStartV13.VisitLiteralCorrectionMarks

namespace ColdStartV13.VisitClockMarkPolynomial
open Set Finset MeasureTheory
open ColdStartV13.VisitLocalAugmentedReadoutJets
open ColdStartV13.VisitLocalAugmentedClockRows
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.VisitCoefficients
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ImplicitRowTensorPadding ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowTaylor
open ColdStartV13.RegSpaceFiniteRows ColdStartV13.V13PosteriorForce
open ColdStartV13.CumulantMajorant ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowTensorSlots
open scoped ContDiff InnerProduct NNReal
/-- Scheduled source row, with all inputs and the original evaluation points explicit. -/
def MarkTableLocalVelocityJets : Prop := ∀ {r : ℝ} {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (terminal : Bool) (x : V (Fin d)) {u : ℝ} (_hu : u∈Icc (0:ℝ) 1)
    (Z : VisitLocalAugmentedReadoutJets.Joint (Fin d)) (out : Option Bool) {n : ℕ} (_hn : 0<n) (_hn3 : n≤3),
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let L := (Precision.bits B K s:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let R := physicalClockRadius p q L r
    let Y := physicalClockRows terminal F hr hr1 x u
    let H := fun w => ∑ j : Cube p, smoothHessian μ (R (.inl j)) (Y Z (.inl j))
      (WithLp.toLp 2 w) (WithLp.toLp 2 w)
    (∀ b,ContDiff ℝ ω (fun v => localVelocity terminal F hr hr1 x u v b)) ∧
    (1000000000*(q⁻¹)^16*(a*r)) ∈ budgetSet
      (fun b=>padTensor (rowEmbedding out n)
        (mixedCoeff (jet (fun v=>localVelocity terminal F hr hr1 x u v b) Z n)))
      (fun _ w=>Real.sqrt (blockReference (fun w=>H w/a) w))
end ColdStartV13.VisitClockMarkPolynomial

namespace ColdStartV13.VisitInitialPhysicalMarks
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitInitialMarkedClock ColdStartV13.VisitInitialMarkedReadWeights
open ColdStartV13.VisitClockMarkPolynomial ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowTensorSlots
open ColdStartV13.ImplicitRowTensorPadding ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowTaylor
open ColdStartV13.GibbsCurvature ColdStartV13.SmoothGibbsCurvature ColdStartV13.V13PosteriorForce
open ColdStartV13.RegSpaceFiniteRows ColdStartV13.RegSpaceForceIdentity ColdStartV13.ForceMixing
open ColdStartV13.CumulantMajorant
open scoped BigOperators ContDiff
/-- Scheduled source row, with all inputs and the original evaluation points explicit. -/
def MarkTableInitialJets : Prop := ∀ {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    {t : ℝ} (_ht : t∈Icc (0:ℝ) (1/2))
    (Z : Joint (Fin d)) (out : Bool) {n : ℕ} (_hn : 0<n) (_hn3 : n≤3),
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let X := projectBlock false Z
    let V₀ := projectBlock true Z
    let H := fun w=>∑ j : Clock p,smoothHessian μ (rootRadius p j) (F.rootSolve X V₀ j)
      (WithLp.toLp 2 w) (WithLp.toLp 2 w)
    (∀ b,ContDiff ℝ ω (read F t b)) ∧ 14680064*(q⁻¹)^5*a∈budgetSet
      (fun b=>padTensor (rowEmbedding out n) (mixedCoeff (jet (read F t b) Z n)))
      (fun _ w=>Real.sqrt (blockReference (fun w=>H w/a) w))
end ColdStartV13.VisitInitialPhysicalMarks

namespace ColdStartV13.VisitScheduledPhysicalScore
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowTensorPadding ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowTaylor
open ColdStartV13.ImplicitRowPhysicalScale ColdStartV13.ImplicitRowTensorSums
open ColdStartV13.GibbsCurvature ColdStartV13.SmoothGibbsCurvature ColdStartV13.V13PosteriorForce
open ColdStartV13.RegSpaceFiniteRows ColdStartV13.RegSpaceForceIdentity ColdStartV13.ForceMixing
open ColdStartV13.CumulantMajorant ColdStartV13.ClockActualFittedWeightedBanks
open ColdStartV13.ClockFittedAllSlots ColdStartV13.ClockAllSlotMatrixProduct
open ColdStartV13.VisitClockMarkPolynomial ColdStartV13.VisitInverseScoreBanks
open ColdStartV13.VisitLocalAugmentedClockRows
open ColdStartV13.VisitScheduledInverseScore ColdStartV13.VisitScoreBlockCoordinates
open ColdStartV13.VisitPhysicalChartInverse ColdStartV13.VisitNearIdentityClockDiffeo
open ColdStartV13.VisitLocalPositionClockEnergy ColdStartV13.VisitShift
open scoped ContDiff
/-- Scheduled source row, with all inputs and the original evaluation points explicit. -/
def MarkTableLocalScore : Prop := ∀ {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ r : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (terminal : Bool) (x : V (Fin d)) {u : ℝ} (_hu : u∈Icc (0:ℝ) 1)
    (Z : Joint (Fin d)),
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let L := (Precision.bits B K s:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let R := physicalClockRadius p q L r
    let Y := physicalClockRows terminal F hr hr1 x u
    let H := fun (z : Joint (Fin d)) w => ∑ j : Cube p,smoothHessian μ (R (.inl j)) (Y z (.inl j))
      (WithLp.toLp 2 w) (WithLp.toLp 2 w)
    let Wt := fun z w=>Real.sqrt (blockReference (fun v=>H z v/a) w)
    let P := fittedCorrection terminal F hr hr1 x u
    let N := physicalN none r P
    let c := 12*priceC q*a
    (∃ e : Joint (Fin d)≃ₜJoint (Fin d),(∀ z,e z=z+P z) ∧ ContDiff ℝ ω e ∧ ContDiff ℝ ω e.symm) ∧
    (∀ base,literalN none r base P=N) ∧
    (∀ y,(Q none).comp (E₀ (fderiv ℝ P) y)=0) ∧
    Bound (b0 N Z) (Wt Z) c c ∧ Bound (b1 N Z) (Wt Z) c c ∧ Bound (b2 N Z) (Wt Z) c c
end ColdStartV13.VisitScheduledPhysicalScore

namespace ColdStartV13.VisitScheduledPhysicalScore
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowTensorPadding ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowTaylor
open ColdStartV13.ImplicitRowPhysicalScale ColdStartV13.ImplicitRowTensorSums
open ColdStartV13.GibbsCurvature ColdStartV13.SmoothGibbsCurvature ColdStartV13.V13PosteriorForce
open ColdStartV13.RegSpaceFiniteRows ColdStartV13.RegSpaceForceIdentity ColdStartV13.ForceMixing
open ColdStartV13.CumulantMajorant ColdStartV13.ClockActualFittedWeightedBanks
open ColdStartV13.ClockFittedAllSlots ColdStartV13.ClockAllSlotMatrixProduct
open ColdStartV13.VisitClockMarkPolynomial ColdStartV13.VisitInverseScoreBanks
open ColdStartV13.VisitLocalAugmentedClockRows
open ColdStartV13.VisitScheduledInverseScore ColdStartV13.VisitScoreBlockCoordinates
open ColdStartV13.VisitPhysicalChartInverse ColdStartV13.VisitNearIdentityClockDiffeo
open ColdStartV13.VisitLocalPositionClockEnergy ColdStartV13.VisitShift
open scoped ContDiff
/-- Scheduled source row, with all inputs and the original evaluation points explicit. -/
def MarkTableInitialScore : Prop := ∀ {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    {t : ℝ} (_ht : t∈Icc (0:ℝ) (1/2))
    (Z : VisitInitialMarkedClock.Joint (Fin d)),
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let H := fun (z : VisitInitialMarkedClock.Joint (Fin d)) w=>∑ j : Clock p,
      smoothHessian μ (rootRadius p j) (F.rootSolve (projectBlock false z) (projectBlock true z) j)
        (WithLp.toLp 2 w) (WithLp.toLp 2 w)
    let Wt := fun z w=>Real.sqrt (blockReference (fun v=>H z v/a) w)
    let P := includeBlock true ∘ VisitInitialPhysicalMarks.read F t false
    let N := physicalN false 1 P
    let c := 12*priceC q*a
    (∃ e : VisitInitialMarkedClock.Joint (Fin d)≃ₜVisitInitialMarkedClock.Joint (Fin d),(∀ z,e z=z+P z) ∧ ContDiff ℝ ω e ∧ ContDiff ℝ ω e.symm) ∧
    (∀ base,literalN false 1 base P=N) ∧
    (∀ y,(Q false).comp (E₀ (fderiv ℝ P) y)=0) ∧
    Bound (b0 N Z) (Wt Z) c c ∧ Bound (b1 N Z) (Wt Z) c c ∧ Bound (b2 N Z) (Wt Z) c c
end ColdStartV13.VisitScheduledPhysicalScore

namespace ColdStartV13.VisitLiteralSkewMark
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.VisitLocalAugmentedClockRows ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ClockActualFittedWeightedBanks ColdStartV13.ClockActualIdealJointBanks
open ColdStartV13.ClockActualAxisWeightedWitness ColdStartV13.ClockActualJointSkew ColdStartV13.ClockFittedAllSlots
open ColdStartV13.ClockAllSlotMatrixProduct ColdStartV13.GainAxisInverseOperator
open ColdStartV13.ClockPhysicalFittedSkewTable ColdStartV13.ClockSkewScalarCap
open ColdStartV13.GainSkewRegularity ColdStartV13.GainSkewScalar
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open scoped ContDiff
/-- Scheduled source row, with all inputs and the original evaluation points explicit. -/
def MarkTableLocalSkew : Prop := ∀ {B K depth d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^depth) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ r : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (terminal : Bool) (x : V (Fin d)) {u : ℝ} (_hu : u∈Icc (0:ℝ) 1)
    (Z : Joint (Fin d)),
    let p := depth*B
    let a := Precision.a B K
    let q := Precision.q B K
    let gain := endpoint (q^2)
    let δ := (1/2:ℝ)
    let L := (Precision.bits B K depth:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let R := physicalClockRadius p q L r
    let Y := physicalClockRows terminal F hr hr1 x u
    let D := fun v => ∑ j : Cube p, smoothHessian μ (R (.inl j)) (Y Z (.inl j))
      (WithLp.toLp 2 v) (WithLp.toLp 2 v)
    let _s₀ := r*(q^2/2)
    let X := x+r • projectBlock none Z
    let w := projectBlock (some false) Z
    ∃ S : (V (Fin d)×V (Fin d))→ℝ→V (Fin d), ∃ φ : V (Fin d)≃V (Fin d),
    (∀ w,φ w=S (X,w) gain) ∧
    (∀ p, S p 0=p.2 ∧ ∀ t∈Icc 0 gain, HasDerivWithinAt (S p)
      (-r • meanForce μ (scaledPotential U a) (r*Real.sqrt (1-t^2)) (p.1+(r*t) • S p t)) (Icc 0 gain) t) ∧
    let I := actualAxisQuadratic (U:=U) a r gain S X w
    let H := fun v : Option Bool×Fin d→ℝ =>
      Real.sqrt (blockReference (fun t=>D t/a) v+
        (I (fun k=>v (some false,k))+I (fun k=>v (some true,k))))
    let P := fittedCorrection terminal F hr hr1 x u
    let A := fun p : V (Fin d)×V (Fin d)=>S p gain
    let M := fun y=>-((fderiv ℝ φ.symm (φ y)).comp (centerJac A X y))
    let J := jointSkew M
    let Θ := fun y : Joint (Fin d)=>y+P y
    let N := fun y=>δ • ((fderiv ℝ Θ y).comp (J y))

    let c := VisitSkewMarkPolynomial.P q*a
    Bound (b0 N Z) H c c ∧ Bound (b1 N Z) H c c ∧ Bound (b2 N Z) H c c
end ColdStartV13.VisitLiteralSkewMark

namespace ColdStartV13.ClockScheduledHstarPrice.Data
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledPathWords
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitActualPathHessianPrice ColdStartV13.ClockActualSurvivalRows
open ColdStartV13.ClockPathSpareRieszBank ColdStartV13.VisitPrecisionAverage
open ColdStartV13.GainAngleFlow ColdStartV13.GainAngleRead ColdStartV13.GainActualForwardClock
open ColdStartV13.ImplicitRowKernelExact ColdStartV13.V13PosteriorForce
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.VisitShift
open InformationTheory
open scoped ENNReal NNReal ContDiff
/-- Scheduled source row, with all inputs and the original evaluation points explicit. -/
def MarkTableTablePrice : Prop := ∀ {D : ℕ} (C : ColdStartV13.ClockScheduledHstarPrice.Data D) (step : ℕ) {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice)
    (Λ : Measure (Space D×Space D)) [IsProbabilityMeasure Λ] (ν : Measure (Space D)) [IsProbabilityMeasure ν]
    (_hKL : klDiv Λ (ν.prod (stdGaussian (Space D)))≠⊤) (ζ : Reduction C.p C.H) (Ipos : ℝ≥0∞),
    (∫⁻ s,(∑ j : Discrete C.p C.H,C.bank ht u Λ ζ (some j) s)+
      ENNReal.ofReal (t^2)*C.bank ht u Λ ζ none s ∂ClockSurvivalTablePrice.survivalMeasure D step) ≤
      pricePolynomial C.q⁻¹*(C.maximum step Λ+Ipos+
        ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*excess Λ ν+ENNReal.ofReal (Precision.ε₀ C.A C.k)^2)

end ColdStartV13.ClockScheduledHstarPrice.Data

namespace ColdStartV13.VisitCommonMarkCoefficient
open ColdStartV13.ComparisonTableBounds ColdStartV13.VisitScheduledInverseScore
def MarkTableCoefficient : Prop := ∀ {B K s : ℕ} (_hB : 90≤B) (_hK : 16≤K)
    (_hdy : K=2^s) (_hCut : B^2≤K) {r : ℝ} (_hr : 0<r) (_hr1 : r≤1),
    let p := s*B
    let q := Precision.q B K
    8*rowBound p q+4*r≤C q ∧ 1024*r*(q⁻¹)^8≤C q ∧ 257*r*q⁻¹≤C q ∧
    2+1792*(q⁻¹)^5≤C q ∧ 12*priceC q≤C q ∧ VisitSkewMarkPolynomial.P q≤C q ∧
    1000000000*(q⁻¹)^16≤C q ∧ 14680064*(q⁻¹)^5≤C q
end ColdStartV13.VisitCommonMarkCoefficient

namespace ColdStartV13.VisitPhysicalClockReadback
open Set ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitScoreBlockCoordinates ColdStartV13.VisitPhysicalChartInverse
open ColdStartV13.VisitLocalAugmentedClockRows ColdStartV13.VisitLocalPositionClockEnergy
open ColdStartV13.ClockActualFittedWeightedBanks ColdStartV13.VisitScheduledPhysicalScore
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitCoefficients ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.VisitInitialMarkedReadWeights
def MarkTableLocalReadback : Prop := ∀ {ι : Type} [Fintype ι] {p : ℕ} {q L r : ℝ} (terminal : Bool) (F : Frame p q L (V ι)) (hr : 0<r) (hr1 : r≤1)
    (x : V ι) (u : ℝ) (y : Joint ι),
    let A₀ := WithLp.toLp 2 (projectBlock (some false) y,projectBlock (some true) y)
    let θ := localClock terminal F hr hr1 (projectBlock none y) u A₀
    let P := fittedCorrection terminal F hr hr1 x u
    let z := chart none r (includeBlock none x) P y
    projectBlock none z=projectBlock none y ∧ projectBlock (some false) z=θ.fst ∧ projectBlock (some true) z=θ.snd
def MarkTableInitialReadback : Prop := ∀ {ι : Type} [Fintype ι] {p : ℕ} {q L : ℝ} (F : Frame p q L (V ι)) (t : ℝ) (y : VisitInitialMarkedClock.Joint ι),
    let P := includeBlock true ∘ VisitInitialPhysicalMarks.read F t false
    let z := chart false 1 0 P y
    projectBlock false z=projectBlock false y ∧ projectBlock true z=initialB F (identityReads p (V ι)) (2*t)
      (projectBlock false y,projectBlock true y)
end ColdStartV13.VisitPhysicalClockReadback

namespace ColdStartV13.VisitScheduledMarkTable
/-- Original §6.2 clock derivatives and Hessian prices. The coefficient rows cover both score blocks, velocity and local residual; the last component is the survival price of the same Hessians. Fresh, increment and stacked estimates are separate statements. -/
theorem scheduled_mark_table :
    ColdStartV13.VisitLocalLagTableEnergy.MarkTableLocalLag ∧
    ColdStartV13.VisitLocalPositionClockEnergy.MarkTableLocalVelocity ∧
    ColdStartV13.VisitLocalOutputTableEnergy.MarkTableLocalResidual ∧
    ColdStartV13.VisitInitialLagMarkedEnergy.MarkTableInitialB ∧
    ColdStartV13.VisitLiteralCorrectionMarks.MarkTableLocalCorrectionJets ∧
    ColdStartV13.VisitClockMarkPolynomial.MarkTableLocalVelocityJets ∧
    ColdStartV13.VisitInitialPhysicalMarks.MarkTableInitialJets ∧
    ColdStartV13.VisitScheduledPhysicalScore.MarkTableLocalScore ∧
    ColdStartV13.VisitScheduledPhysicalScore.MarkTableInitialScore ∧
    ColdStartV13.VisitLiteralSkewMark.MarkTableLocalSkew ∧
    ColdStartV13.VisitPhysicalClockReadback.MarkTableLocalReadback ∧
    ColdStartV13.VisitPhysicalClockReadback.MarkTableInitialReadback ∧
    ColdStartV13.VisitCommonMarkCoefficient.MarkTableCoefficient ∧
    ColdStartV13.ClockScheduledHstarPrice.Data.MarkTableTablePrice := by
  exact ⟨@ColdStartV13.VisitLocalLagTableEnergy.scheduled_lagB_first_energy,
    @ColdStartV13.VisitLocalPositionClockEnergy.scheduled_localClock_velocity_first_energy,
    @ColdStartV13.VisitLocalOutputTableEnergy.scheduled_fitted_residual_first_energy,
    @ColdStartV13.VisitInitialLagMarkedEnergy.scheduled_initial_mark,
    @ColdStartV13.VisitLiteralCorrectionMarks.scheduled_literal_correction_first_three,
    @ColdStartV13.VisitClockMarkPolynomial.scheduled_marked_velocity_first_three,
    @ColdStartV13.VisitInitialPhysicalMarks.actual_initial_marked_jets,
    @ColdStartV13.VisitScheduledPhysicalScore.scheduled_local_physical_score,
    @ColdStartV13.VisitScheduledPhysicalScore.scheduled_initial_physical_score,
    @ColdStartV13.VisitLiteralSkewMark.scheduled_polynomial_skew_mark,
    @ColdStartV13.VisitPhysicalClockReadback.local_physical_readback,
    @ColdStartV13.VisitPhysicalClockReadback.initial_physical_readback,
    @ColdStartV13.VisitCommonMarkCoefficient.scheduled_common_mark_coefficient,
    @ColdStartV13.ClockScheduledHstarPrice.Data.eq_table_price⟩
end ColdStartV13.VisitScheduledMarkTable
#print axioms ColdStartV13.VisitScheduledMarkTable.scheduled_mark_table
