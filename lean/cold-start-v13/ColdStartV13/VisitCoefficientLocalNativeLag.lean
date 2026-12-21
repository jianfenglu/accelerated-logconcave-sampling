import ColdStartV13.VisitCoefficientLocalPiolaChart
import ColdStartV13.VisitCoefficientLocalZeroResidual
import ColdStartV13.VisitFreshLocalEndpoint
namespace ColdStartV13.VisitCoefficientLocalNativeLag
open Set Finset MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableBounds ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitShift
open ColdStartV13.VisitFreshPiola ColdStartV13.VisitFreshPhysicalTriple ColdStartV13.VisitFreshPhysicalSplit
open ColdStartV13.VisitScheduledPhysicalScore ColdStartV13.VisitCoefficientPairPiola ColdStartV13.VisitCoefficientLocalPiolaLift
open ColdStartV13.VisitCoefficientLocalPiolaChart ColdStartV13.VisitLocalPositionClockEnergy ColdStartV13.LocalResidualNodes
open ColdStartV13.ClockActualFittedWeightedBanks ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshLocalRows
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.VisitFreshPullback ColdStartV13.VisitFreshNativeLag
open ColdStartV13.VisitFreshPairScore ColdStartV13.VisitFreshPairForce ColdStartV13.VisitFreshOutputEnergy
open ColdStartV13.GaussianObservationTwo ColdStartV13.VisitLocalLagTableEnergy ColdStartV13.VisitFreshActualPairChart
open ColdStartV13.VisitCoefficientLocalBarePoint ColdStartV13.VisitCoefficientLocalBareDirection ColdStartV13.VisitCoefficientBareOutputs
open ColdStartV13.VisitCoefficientLocalZeroFibre ColdStartV13.VisitCoefficientLocalNativePrice ColdStartV13.VisitCoefficientBlockExtraction
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientJointFramePrice
open scoped ENNReal ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "W" => V (Option Bool×Fin d)
local notation "Y" => X×(X×X)

def Matches (C : Data d) {r : ℝ} (hr : 0<r) (hr1 : r≤1) (b : Bool) (u : Icc (0:ℝ) 1) (θ : X→(X×X)≃ᵐ(X×X)) :=
  ∀x z,θ x z=z+VisitFreshLiteralPair.correction C.frame hr hr1 (times b u) x z
def logChart (C : Data d) (r : ℝ) (b : Bool) (θ : X→(X×X)≃ᵐ(X×X)) (y : Y) :=
  let μ := gibbs (scaledPotential C.U C.a)
  chartLog gaussianPairPDF (fun z=>gaussianPairPDF z*pairForceWeight μ y.1 r (VisitLocalLagTableEnergy.gain b C.q) 0 z)
    (θ y.1) (fun z=>fderiv ℝ (θ y.1) z) y.2

theorem force_read (C : Data d) {r : ℝ} (hr : 0<r) (hr1 : r≤1) (b : Bool) (u : Icc (0:ℝ) 1)
    {θ : X→(X×X)≃ᵐ(X×X)} (hθ : Matches C hr hr1 b u θ) (x : X) (z : X×X) :
    let g := VisitLocalLagTableEnergy.gain b C.q
    let Q := meanForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a)
       (r*noiseScale g 0) (x+r • (g • (θ x z).1+ (0:ℝ) • (θ x z).2))
    lagOutput b C.frame hr hr1 x u (WithLp.toLp 2 z)=Q := by
  intro g Q
  have hA : 90≤C.A := by have := C.hA;omega
  have hforce (s : ℝ) : C.frame.force s=meanForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a) s := by
    unfold Data.frame ScheduledComparisonLaw.posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hA C.k16 rfl C.cut=hD
    rcases hD with ⟨_,_,_,_,_,_,_⟩
    rfl
  have hclk : clk b C.frame hr hr1 u (x,z)=θ x z := (add_chart b C.frame hr hr1 u (x,z)).trans (hθ x z).symm
  have hR : 0≤1-(C.q^2)^2 := by nlinarith [sq_nonneg C.q,sq_nonneg (C.q^2-1/2),mul_self_le_mul_self (sq_nonneg C.q) C.frame.q_ceil]
  have hs : noiseScale (endpoint (C.q^2)) 0=C.q^2 := by
    rw [noiseScale,gainNorm,sq_sqrt (by positivity)]
    rw [show (0:ℝ)^2=0 by norm_num,add_zero,endpoint,sq_sqrt hR,sub_sub_cancel,sqrt_sq (sq_nonneg C.q)]
  cases b
  · simp [lagOutput,Q,g,VisitLocalLagTableEnergy.gain,noiseScale,gainNorm,hforce]
  · change C.frame.force (r*C.q^2) (x+(r*endpoint (C.q^2)) • (clk true C.frame hr hr1 u (x,z)).1)=_
    simp only [hforce,hclk,Q,g,VisitLocalLagTableEnergy.gain,ite_true,hs,zero_smul,add_zero,smul_smul]

theorem row (C : Data d) (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H) (term : Bool)
    (θ : X→(X×X)≃ᵐ(X×X)) (x : X) (z : X×X) (k : Option Bool×Fin d) :
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
    let r := radius C.q i.val (List.ofFn a.2)
    let t := u i a
    Matches C hr.1 hr.2 term t θ →
     gaussianE C u i a term .lag x z.1 z.2 k=
      ((fderiv ℝ (logChart C r term θ) (x,z)).comp (liftMap (fun y : Y=>θ y.1 y.2) (x,z)))
       (direction r (basisDir k)) := by
  intro hr r t hθ
  let ψ := fun y : Y=>θ y.1 y.2
  let μ := gibbs (scaledPotential C.U C.a)
  let g := VisitLocalLagTableEnergy.gain term C.q
  let v := direction r (basisDir k)
  let Q := meanForce μ (scaledPotential C.U C.a) (r*noiseScale g 0) (x+r • (g • (θ x z).1+(0:ℝ) • (θ x z).2))
  let Q₀ := meanForce μ (scaledPotential C.U C.a) r x
  have hA : 90≤C.A := by have := C.hA;omega
  have hforce : C.frame.force r x=Q₀ := by
    unfold Data.frame ScheduledComparisonLaw.posteriorFrame scheduledFrame Q₀ μ
    generalize scheduled_row_inputs hA C.k16 rfl C.cut=hD
    rcases hD with ⟨_,_,_,_,_,_,_⟩
    rfl
  have hfit := (add_chart term C.frame hr.1 hr.2 t (x,z)).trans (hθ x z).symm
  have hW : (localClock term C.frame hr.1 hr.2 x t (WithLp.toLp 2 z)).fst=(θ x z).1 := congrArg Prod.fst hfit
  have hG : (localClock term C.frame hr.1 hr.2 x t (WithLp.toLp 2 z)).snd=(θ x z).2 := congrArg Prod.snd hfit
  have hq : lagOutput term C.frame hr.1 hr.2 x t (WithLp.toLp 2 z)=Q := force_read C hr.1 hr.2 term t hθ x z
  have hb : bareField C u i a term .lag x (marksCLM d (Y0 r x z.1 z.2)) k=
      inner ℝ (Q-Q₀) v.1+inner ℝ ((θ x z).1-z.1+(r*g) • Q) v.2.1+
      inner ℝ ((θ x z).2-z.2+(r*0) • Q) v.2.2 := by
    rw [VisitCoefficientLocalZeroResidual.refresh_marks]
    change lagPack d (lagB term C.frame hr.1 hr.2 x t (WithLp.toLp 2 z)) k=_
    rcases k with ⟨_|b,k⟩
    · rw [(lagPack_coordinate _ _).1]
      simp only [v,direction,R,projectBlock_basis,ContinuousLinearMap.prod_apply,Prod.smul_fst,Prod.smul_snd]
      simp [lagB,hq,basisDir,EuclideanSpace.inner_single_right]
      exact congrArg (fun v:X=>v k) hforce
    · cases b
      · rw [(lagPack_coordinate _ _).2.1]
        simp only [v,direction,R,projectBlock_basis,ContinuousLinearMap.prod_apply,Prod.smul_fst,Prod.smul_snd]
        simp [lagB,hq,hW,basisDir,EuclideanSpace.inner_single_right,real_inner_smul_right,g]
        dsimp only [r]
        field_simp [hr.1.ne']
      · rw [(lagPack_coordinate _ _).2.2]
        simp only [v,direction,R,projectBlock_basis,ContinuousLinearMap.prod_apply,Prod.smul_fst,Prod.smul_snd]
        simp [lagB,hq,hG,basisDir,EuclideanSpace.inner_single_right,real_inner_smul_right]
        exact Or.inl rfl
  have hg : g^2+(0:ℝ)^2<1 := by
    cases term
    · norm_num [g,VisitLocalLagTableEnergy.gain]
    · have hw := VisitCoefficientConcreteMatrices.gain_range C
      simp only [g,VisitLocalLagTableEnergy.gain,ite_true]
      norm_num1
      nlinarith [mul_pos (sub_pos.mpr hw.2) (by linarith [hw.1] : 0<1+endpoint (C.q^2))]
  have H := VisitFreshScheduledLag.local_row hA C.k16 rfl C.cut C.hk hr.1 hr.2 C.hsc C.hU C.hlip C.x₀ C.hmode
      (times term t) hg θ hθ (x,z) v
  change ((fderiv ℝ (logChart C r term θ) (x,z)).comp (liftMap ψ (x,z))) v=
    inner ℝ (Q-Q₀) v.1+inner ℝ ((θ x z).1-z.1+(r*g) • Q) v.2.1+
    inner ℝ ((θ x z).2-z.2+(r*0) • Q) v.2.2-(_-divCorrection ψ (x,z) v) at H
  have hga := VisitCoefficientPairPiola.compressed (nodeSlot C i a) (mtx C u i a term .lag) (regular C u i a term .lag) k r x z
  have he : VisitCoefficientPairPiola.tape (mtx C u i a term .lag) k r x =
      fun z'=>(lift ψ (x,z') v).2-v.2 := funext (VisitCoefficientLocalPiolaChart.tape_eq C term hr.1 hr.2 t θ hθ k x)
  rw [H,←hb]
  change _-VisitCoefficientZeroAdjoint.gauss _ _ k (Y0 r x z.1 z.2) (slots z.1 z.2)=_
  rw [hga,he]
  rfl
end
end ColdStartV13.VisitCoefficientLocalNativeLag
#print axioms ColdStartV13.VisitCoefficientLocalNativeLag.row

