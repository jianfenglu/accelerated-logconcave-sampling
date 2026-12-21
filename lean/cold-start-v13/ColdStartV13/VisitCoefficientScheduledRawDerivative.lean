
import ColdStartV13.VisitCoefficientDerivativeFixture
import ColdStartV13.VisitCoefficientPhysicalDerivativePrice
namespace ColdStartV13.VisitCoefficientScheduledRawDerivative
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.QuadratureError
open ColdStartV13.Quadrature ColdStartV13.QuadratureTensor ColdStartV13.VisitGrid
open ColdStartV13.GainAngleFlow ColdStartV13.GainActualForwardClock ColdStartV13.VisitCoefficients
open ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitGaussianJointStencilChart ColdStartV13.VisitCoefficientDerivativeFixture
open ColdStartV13.VisitCoefficientLocalNativeLagThreshold ColdStartV13.VisitCoefficientNativePortPipeline
open ColdStartV13.VisitCoefficientZeroSkewOrbit ColdStartV13.VisitCoefficientNativePortEnd
open ColdStartV13.VisitGaussianInitialMismatch
open scoped ContDiff
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

def Frows (C:Data d) (r:ℝ) (A:ℝ→ℝ→E→E→E) (Ψ:ℝ→Z→Z) (x:E) (t v c:ℝ) (z:Z):E :=
  row A (force C) C.p r (R C) C.L x (v,c,Ψ t z)

def DZ (C:Data d) (r:ℝ) (A:ℝ→ℝ→E→E→E) (Ψ:ℝ→Z→Z) (x:E) (u v:ℝ) (z:Z):E :=
  tiltSlope A (force C) C.p r (R C) C.L x (v,1/2,Ψ u z)

def DU (C:Data d) (r:ℝ) (A:ℝ→ℝ→E→E→E) (Ψ:ℝ→Z→Z) (x:E) (u v:ℝ) (z:Z):E :=
  derivWithin (fun t=>Frows C r A Ψ x t v (1/2) z) unit u

def cap (C:Data d) (r BV BS BU:ℝ) (b term:Bool):ℝ:=
  VisitCoefficientExactRatePrice.cap C.q C.L r BV BS BU b term

theorem price (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1)
    (A:ℝ→ℝ→E→E→E) (φ:E→E≃E) (Ψ:E→ℝ→Z→Z) (HG:Genuine C r A φ Ψ)
    (hA:ContDiffOn ℝ 1 (fun p:AngleState E=>A p.1 p.2.1 p.2.2.1 p.2.2.2) (Ioo (-(tube C)) (tube C) ×ˢ univ))
    (hP:∀t∈Ioo (-(tube C)) (tube C),∀θ,|θ|≤tiltRadius C→0<1-t^2-θ^2)
    (hEven:∀t∈Icc (0:ℝ) (s C),∀θ x w,A t (-θ) x w=A t θ x w)
    (hφ:∀x,ContDiff ℝ 1 (φ x) ∧ ContDiff ℝ 1 ((φ x).symm)) (x:E)
    {BV BS BU:ℝ} (hBS:0≤BS) (hBU:0≤BU) {u:ℝ} (hu:u∈unit):
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    let Q:=Frows C r A (Ψ x) x
    let M:=fun v=>VisitCoefficientRawRatePieces.Qval C.p Q u v (1/2)-Q u v (1/2)
    let S:=fun v=>VisitCoefficientRawRatePieces.Qtilt C.p Q u v-DZ C r A (Ψ x) x u v
    let U:=fun v=>VisitCoefficientRawRatePieces.Qclock C.p Q u v-DU C r A (Ψ x) x u v
    (∀v∈unit,MemLp (M v) 2 Γ ∧ rms Γ (M v)≤BV)→
    (∀v∈unit,MemLp (S v) 2 Γ ∧ rms Γ (S v)≤BS)→
    (∀v∈unit,MemLp (U v) 2 Γ ∧ rms Γ (U v)≤BU)→
    ∀b term,let D:=Raw C r x (Ψ x) A u true b term (φ x) (velocity C x hr hr1)
      MemLp D 2 Γ ∧ rms Γ D≤cap C r BV BS BU b term :=by
  intro Γ Q M S U HM HS HU b term D
  have h90:90≤C.A:=by have:=C.hA;omega
  obtain ⟨hp,_,_,hL,hα,_,_⟩:=scheduled_row_inputs h90 C.k16 rfl C.cut
  have hψ:0<(C.q^2)^2/(C.L:ℝ):=div_pos (pow_pos (sq_pos_of_pos C.frame.q_pos) 2) (lt_of_lt_of_le (by norm_num) hL)
  have hf:ContDiffOn ℝ 1 (Function.uncurry (force C)) (Ioi (0:ℝ) ×ˢ (univ:Set E)):=
    actual_meanForce_joint_smooth C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode 1
  obtain ⟨hd,hK,hH,hΨ,hJ,hθ,hF⟩:=known C hr A φ Ψ HG hA hP hEven (fun y=>(hφ y).1) x
  have hpD:=VisitCoefficientPhysicalDerivativePrice.actual Γ A (force C) x C.p hp
    hr (by positivity) hψ hBS hBU hα hu hf hA hd (φ x) (hφ x).1 (hφ x).2
    (K C A x) hK (H C r x (φ x)) hH (Ψ x) (fun s hs=>((HG.2.2.2 x).2 s hs).1.measurable)
    hΨ hJ hθ hF HM HS HU b term
  change MemLp (Raw C r x (Ψ x) A u true b term (φ x) (velocity C x hr hr1)) 2 Γ ∧
    rms Γ (Raw C r x (Ψ x) A u true b term (φ x) (velocity C x hr hr1))≤cap C r BV BS BU b term
  rw [←VisitCoefficientDerivativeFixture.field C hr hr1 A φ Ψ HG x]
  let Eraw:Z→E:=fun z=>
    (∑j:Cube C.p,VisitCoefficientAllClockRows.coeff C.p C.q C.L r u true b term j •
      Q (node ((2^C.p)^2) j.1) (node (2^C.p) j.2.1) (node (2^C.p) j.2.2) z)-
      fderiv ℝ (VisitFreshSignedEndpoint.read (φ x) b term) (Ψ x u z) (vec C r A x (φ x) (Ψ x u z))
  have Hraw:MemLp Eraw 2 Γ ∧ rms Γ Eraw≤cap C r BV BS BU b term:=hpD
  have eq:Raw C r x (Ψ x) A u true b term (φ x) (vec C r A x (φ x))=Eraw:=by
    funext z
    unfold Raw
    simp only [Eraw,VisitCoefficientAllClockRows.datum,ite_true,zero_add,observe]
    rfl
  rw [eq]
  exact Hraw
end
end ColdStartV13.VisitCoefficientScheduledRawDerivative
#print axioms ColdStartV13.VisitCoefficientScheduledRawDerivative.price

