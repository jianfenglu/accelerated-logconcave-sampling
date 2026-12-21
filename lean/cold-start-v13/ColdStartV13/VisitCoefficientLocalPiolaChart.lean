import ColdStartV13.VisitCoefficientLocalPiolaLift
import ColdStartV13.VisitCoefficientLocalZeroFibre
import ColdStartV13.VisitFreshActualPairChart
namespace ColdStartV13.VisitCoefficientLocalPiolaChart
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitFreshPiola ColdStartV13.VisitFreshPhysicalTriple
open ColdStartV13.VisitScheduledPhysicalScore ColdStartV13.VisitScoreBlockCoordinates
open ColdStartV13.VisitCoefficientPairPiola ColdStartV13.VisitCoefficientLocalPiolaLift
open ColdStartV13.VisitLocalAugmentedClockRows ColdStartV13.VisitLocalPositionClockEnergy
open ColdStartV13.ClockActualFittedWeightedBanks ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.VisitFreshLocalRows ColdStartV13.LocalZeroGainBlock
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitCoefficients
open scoped ContDiff
noncomputable section
variable {d p : ℕ} {q L r : ℝ}
local notation "X" => Space d
local notation "W" => V (Option Bool×Fin d)
local notation "Y" => X×(X×X)

def u01 (b : Bool) : Icc (0:ℝ) 1 := if b then ⟨1,by norm_num⟩ else ⟨0,by norm_num⟩
def times (b : Bool) (u : Icc (0:ℝ) 1) : Times := (u,u01 b,⟨1/2,by norm_num⟩)
theorem weights (term side : Bool) (p : ℕ) (q L r : ℝ) (u : Icc (0:ℝ) 1) :
    clockWeight term side p q L r u=pairWeights p r q L (times term u) side := by
  cases term <;> cases side <;> simp [clockWeight,pairWeights,times,u01,zeroRowW_eq,zeroRowG_eq (p:=p) (q:=q) (L:=L) (r:=r)]

def clk (term : Bool) (F : Frame p q L X) (hr : 0<r) (hr1 : r≤1) (u : ℝ) (y : Y) : X×X :=
  WithLp.ofLp (localClock term F hr hr1 y.1 u (WithLp.toLp 2 y.2))

theorem add_chart (term : Bool) (F : Frame p q L X) (hr : 0<r) (hr1 : r≤1) (u : Icc (0:ℝ) 1) (y : Y) :
    clk term F hr hr1 u y=y.2+VisitFreshLiteralPair.correction F hr hr1 (times term u) y.1 y.2 := by
  have h := actual_augmented_clock_readouts term F hr hr1 y.1 (u:ℝ) (threeBlock ((0:X),y.2))
  simp only [threeBlock_none,threeBlock_W,threeBlock_G,smul_zero,add_zero] at h
  apply Prod.ext
  · have hh := h.1
    simp only [physicalClockRows,threeBlock_none,threeBlock_W,threeBlock_G,smul_zero,add_zero,weights] at hh
    exact eq_add_of_sub_eq' hh.symm
  · have hh := h.2
    simp only [physicalClockRows,threeBlock_none,threeBlock_W,threeBlock_G,smul_zero,add_zero,weights] at hh
    exact eq_add_of_sub_eq' hh.symm

theorem scaled_clk (term : Bool) (F : Frame p q L X) (hr : 0<r) (hr1 : r≤1) (u : ℝ) (y : Y) :
    scaled r y+fittedCorrection term F hr hr1 0 u (scaled r y)=scaled r (y.1,clk term F hr hr1 u y) := by
  have hsc (z : Y) : scaled r z=threeBlock (r⁻¹ • z.1,z.2) := rfl
  simp only [hsc,fittedCorrection,threeBlock_none,threeBlock_W,threeBlock_G,
    smul_smul,mul_inv_cancel₀ hr.ne',one_smul,zero_add]
  change (includeBlock none (r⁻¹ • y.1)+includeBlock (some false) y.2.1+includeBlock (some true) y.2.2)+
    (includeBlock (some false) ((clk term F hr hr1 u y).1-y.2.1)+includeBlock (some true) ((clk term F hr hr1 u y).2-y.2.2))=
    includeBlock none (r⁻¹ • y.1)+includeBlock (some false) ((clk term F hr hr1 u y).1)+includeBlock (some true) ((clk term F hr hr1 u y).2)
  rw [map_sub,map_sub]
  abel

theorem tape_eq (C : Data d) (term : Bool) (hr : 0<r) (hr1 : r≤1) (u : Icc (0:ℝ) 1)
    (θ : X→(X×X)≃ᵐ(X×X)) (hθ : ∀ x z,θ x z=z+VisitFreshLiteralPair.correction C.frame hr hr1 (times term u) x z)
    (k : Option Bool×Fin d) (x : X) (z : X×X) :
    let P := fittedCorrection term C.frame hr hr1 0 u
    let ψ := fun y : Y=>θ y.1 y.2
    VisitCoefficientPairPiola.tape (physicalN none r P) k r x z=
      (lift ψ (x,z) (direction r (basisDir k))).2-(direction r (basisDir k)).2 := by
  intro P ψ
  have hA : 90≤C.A := by have := C.hA;omega
  obtain ⟨θ',hθ',_,hdθ,hjet⟩ := VisitFreshActualPairChart.actual_pair_chart hA C.k16 rfl C.cut C.hk hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode (times term u)
  have heq : θ'=θ := by funext w;apply MeasurableEquiv.ext;funext a;exact (hθ' w a).trans (hθ w a).symm
  subst θ'
  have hψ : Differentiable ℝ ψ := hdθ.differentiable (by simp)
  have hj (a : Y) : (jac ψ a).det≠0 := by rw [jac_eq_fibre ψ hψ a];exact (hjet a).2.1.ne'
  obtain ⟨e,he,hd,hd'⟩ := (scheduled_local_physical_score hA C.k16 rfl C.cut C.hk hr hr1 C.hU C.hsc C.hlip
    C.x₀ C.hmode term (0:X) u.property 0).1
  have hP : Differentiable ℝ P := by
    have hh : P=⇑e-id := by funext w;change P w=e w-w;rw [he];abel
    rw [hh];exact (hd.differentiable (by simp)).sub differentiable_id
  have hchart (a : Y) : e (scaled r a)=scaled r (a.1,ψ a) := by
    rw [he,scaled_clk,add_chart]
    exact congrArg (fun c=>scaled r (a.1,c)) (hθ a.1 a.2).symm
  have hn := VisitCoefficientLocalPiolaLift.actual P hP e he (hd.differentiable (by simp)) (hd'.differentiable (by simp)) ψ hψ hj hr hchart (x,z) k
  show R d (VisitCoefficientZeroAdjoint.phi (physicalN none r P) k (VisitCoefficientLocalZeroFibre.Y0 r x z.1 z.2))=_
  rw [show VisitCoefficientLocalZeroFibre.Y0 r x z.1 z.2=scaled r (x,z) from by
    simp [VisitCoefficientLocalZeroFibre.Y0,VisitCoefficientLocalZeroFibre.slots,scaled,threeBlock,add_assoc]]
  exact hn
end
end ColdStartV13.VisitCoefficientLocalPiolaChart
#print axioms ColdStartV13.VisitCoefficientLocalPiolaChart.tape_eq

