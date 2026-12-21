import ColdStartV13.V0808DirectT4ClockLowerRead
import ColdStartV13.V0808MixedHeldNativeScheduledJetRead

/-! The true native log loses only an additive spare-constant. The chart
determinant and Haar normalization are not differentiated in the spare. -/
namespace ColdStartV13.V0808DirectT4ClockLowerSplit
open MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift lift_isometry)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitSparePhysical (basis basis_unit basis_adjoint)
open ColdStartV13.VisitNativeTraceRead (atom peek)
open ColdStartV13.ComparisonPhysicalDraws (readBlock_apply)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos pairDensity)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitMovingGainScore (readL)
open ColdStartV13.VisitChartContinuity (obs det_inverse)
open ColdStartV13.V0808InitialHeldSideHaar (restore rootLift)
open ColdStartV13.V0808MixedHeldNativeScheduledJetRead (insertSpare inverseRow jac inverse_read)
open ColdStartV13.V0808DirectT4ClockLowerRead (physical)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "Y" => State d n
local notation "Z" => X × X
local notation "P" => Joint X

theorem stdDensity_split (j : Fin n) (a : A) (ha : (rootLift j).adjoint a=0) (o : X) :
    stdDensity (a + rootLift j o) = (stdDensity a / stdDensity (0:X)) * stdDensity o := by
  let L := rootLift (d:=d) j
  have hL : L.adjoint.comp L = ContinuousLinearMap.id ℝ X :=
    lift_isometry _ (basis_unit j)
  have hz : L.adjoint (L o) = o := DFunLike.congr_fun hL o
  have hnorm : ‖L o‖^2 = ‖o‖^2 := by
    rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,←L.adjoint_inner_right,hz]
  have h1 : inner ℝ (L o) a = 0 := by
    rw [←L.adjoint_inner_right]
    change inner ℝ o ((rootLift j).adjoint a)=0
    rw [ha,inner_zero_right]
  have h0 : inner ℝ a (L o) = 0 := (real_inner_comm _ _).trans h1
  have hsq : ‖a+L o‖^2=‖a‖^2+‖o‖^2 := by
    rw [←real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_add_right,h0,h1,
      add_zero,zero_add,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hnorm]
  have he : stdDensity (a+L o)=stdDensity a*Real.exp (-‖o‖^2/2) := by
    unfold stdDensity
    rw [hsq,show -(‖a‖^2+‖o‖^2)/2=(-‖a‖^2/2)+(-‖o‖^2/2) by ring,Real.exp_add,mul_assoc]
  have ho : stdDensity o = stdDensity (0:X)*Real.exp (-‖o‖^2/2) := by
    unfold stdDensity
    simp
  rw [he,ho,←mul_assoc,div_mul_cancel₀ _ (stdDensity_pos (0:X)).ne']

theorem native_split (E : Y ≃ Y) (hE : Differentiable ℝ E) (hI : Differentiable ℝ E.symm)
    (j : Fin n) (hShift : ∀ y u,E (y+atom j u)=E y+atom j u)
    (hSpare : ∀ y,peek j (E y)=peek j y)
    (k : P → ℝ) (hkP : ∀ w,0<k w) (b : Fin n → ℝ)
    (a : A) (ha : peek j ((0:X),a)=0) (J : X → ℝ) {B : ℝ} (hB : 0<B)
    (x : X) :
    let G := fun z : Z => obs E (raw k b) (restore j (a,z))/B
    ∃ C : ℝ, (fun o : X=>Real.log (G (x,o))+J x-Real.log (stdDensity o)) =
      fun o=>C+Real.log (k (physical E j b a (x,o))) := by
  intro G
  let y := inverseRow E a x
  have hy : E y=(x,a) := E.apply_symm_apply _
  have hY : (rootLift j).adjoint y.2=0 := by
    have hh := hSpare y
    rw [hy] at hh
    have hx : peek j (x,a)=0 := ha
    rw [hx] at hh
    calc
      (rootLift j).adjoint y.2 = peek j y := by
        ext i
        change ((lift (basis j)).adjoint y.2) i=(ComparisonPhysicalDraws.readBlock j y.2) i
        rw [basis_adjoint,readBlock_apply]
      _ = 0 := hh.symm
  have hDet : 0<jac E a x := by
    unfold jac
    exact abs_pos.mpr (det_inverse (C:=E.symm) hI hE (x,a)).1
  let c := jac E a x * (stdDensity y.1 * (stdDensity y.2/stdDensity (0:X)))
  have hc : 0<c := mul_pos hDet (mul_pos (stdDensity_pos _) (div_pos (stdDensity_pos _) (stdDensity_pos _)))
  have hRaw (o : X) : G (x,o) =
      (c * stdDensity o * k (physical E j b a (x,o))) / B := by
    have hFill : restore j (a,(x,o))=insertSpare j a x o := by
      change (x,a+rootLift j o)=(x+0,a+(lift (basis j)) o)
      exact Prod.ext (add_zero x).symm rfl
    obtain ⟨hInv,_,hJac⟩ := inverse_read E hI j hShift a x o
    change (|(fderiv ℝ E.symm (restore j (a,(x,o)))).det| *
      (pairDensity stdDensity (E.symm (restore j (a,(x,o)))) *
        k (physical E j b a (x,o))))/B=_
    rw [hFill,hJac,show E.symm (insertSpare j a x o)=y+atom j o from hInv]
    change (jac E a x * ((stdDensity (y.1+0)*stdDensity (y.2+rootLift j o)) *
      k (physical E j b a (x,o))))/B=_
    rw [add_zero,stdDensity_split j y.2 hY]
    dsimp [c]
    ring
  refine ⟨Real.log c - Real.log B + J x, ?_⟩
  funext o
  rw [hRaw,Real.log_div (mul_pos (mul_pos hc (stdDensity_pos _)) (hkP _)).ne' hB.ne',
    Real.log_mul (mul_pos hc (stdDensity_pos _)).ne' (hkP _).ne',
    Real.log_mul hc.ne' (stdDensity_pos _).ne']
  ring


end
end ColdStartV13.V0808DirectT4ClockLowerSplit
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockLowerSplit.native_split

