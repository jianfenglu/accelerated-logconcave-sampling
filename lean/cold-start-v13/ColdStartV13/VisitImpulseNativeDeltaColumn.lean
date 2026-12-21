import ColdStartV13.VisitImpulseNativeDeltaRow

namespace ColdStartV13.VisitImpulseNativeDeltaColumn
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitCoefficientLocalNativePrice ColdStartV13.VisitCoefficientLocalZeroFibre
open ColdStartV13.VisitCoefficientLocalZeroVelocity ColdStartV13.VisitCoefficientZeroSkewOrbit
open ColdStartV13.VisitCoefficientOrbitMatrix ColdStartV13.VisitCoefficientCanonicalSkew
open ColdStartV13.VisitCoefficientActualAngular ColdStartV13.VisitCoefficientSkewColumns
open ColdStartV13.VisitCoefficientSkewNativeRead ColdStartV13.VisitScheduledPhysicalScore
open ColdStartV13.ClockActualJointSkew ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ClockActualFittedWeightedBanks ColdStartV13.VisitFreshFittedClock
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "W" => V (Option Bool×Fin d)
local notation "Z" => V (Bool×Fin d)

/-- Exact contribution of the nonzero physical score to the input
skew velocity. A G-only score loads only the W direction, because the
skew is off-diagonal. No replacement at retained coefficient zero. -/
def skewScore (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1)
    (x : X) (w : X×X) (v : X) : X×X :=
  ((1/2:ℝ) • matV C x hr hr₁ w.1 v,0)

theorem native_column (C : Data d) (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H)
    (term : Bool) (x : X) (w : X×X) (v : X) (k : Option Bool×Fin d) :
    let r := radius C.q i.val (List.ofFn a.2)
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
    let t := (u i a:ℝ)
    let T := Y0 r x w.1 w.2
    (mtx C u i a term .vel T (includeBlock (some true) v)) k =
      k.1.elim 0 (fun b=>(fderiv ℝ (clock b term C.frame hr.1 hr.2 x t) w
        (skewScore C hr.1 hr.2 x w v)) k.2) := by
  intro r hr t T
  let P := fittedCorrection term C.frame hr.1 hr.2 0 t
  let A := fun z=>flow C hr.1 hr.2 z (endpoint (C.q^2))
  let b : W := includeBlock none (r⁻¹ • x)
  let h := skewScore C hr.1 hr.2 x w v
  let E := fun z : W=>z+P z
  have hA : 90≤C.A := by have := C.hA; omega
  obtain ⟨D,hD,hE,_⟩ := (scheduled_local_physical_score hA C.k16 rfl C.cut C.hk hr.1 hr.2
    C.hU C.hsc C.hlip C.x₀ C.hmode term (0:X) (u i a).property 0).1
  have hdiff : Differentiable ℝ E := by
    rw [show E=⇑D from funext (fun z=>(hD z).symm)]
    exact hE.differentiable (by simp)
  have hT : T=b+twoBlocks (join w) := Yjoin r x w
  have hx : r • projectBlock none T=x := by
    rw [hT,base,smul_smul,mul_inv_cancel₀ hr.1.ne',one_smul]
  have hw : projectBlock (some false) T=w.1 := by
    rw [hT,source]
    exact congrArg Prod.fst (cut_join w)
  have hz : projectBlock (some false) (includeBlock (some true) v)=0 := by
    ext j
    simp
  have hK : (1/2:ℝ) • nativeSkew A r T (includeBlock (some true) v)=twoBlocks (join h) := by
    change (1/2:ℝ) • (includeBlock (some false) (mat A (r • projectBlock none T,projectBlock (some false) T)
      (projectBlock (some true) (includeBlock (some true) v))) -
      includeBlock (some true) ((realAdj (mat A (r • projectBlock none T,projectBlock (some false) T)))
        (projectBlock (some false) (includeBlock (some true) v))))=_
    rw [hx,hw,project_includeBlock,hz,map_zero,map_zero,sub_zero,←map_smul,←Zjoin]
    change _=includeBlock (some false) ((1/2:ℝ) • matV C x hr.1 hr.2 w.1 v)+includeBlock (some true) 0
    rw [map_zero,add_zero]
    rfl
  let Q := fun z : Z=>E (b+twoBlocks z) k
  have hp := readof E hdiff b k (join w) (join h)
  change fderiv ℝ Q (join w) (join h)=(fderiv ℝ E (b+twoBlocks (join w)) (twoBlocks (join h))) k at hp
  have hOut :
      (mtx C u i a term .vel T (includeBlock (some true) v)) k=
      fderiv ℝ Q (join w) (join h) := by
    change ((1/2:ℝ) • (fderiv ℝ E T (nativeSkew A r T (includeBlock (some true) v)))) k=_
    rw [←map_smul,hK,hT]
    exact hp.symm
  rw [hOut]
  rcases k with ⟨_|j,k⟩
  · have H : Q=fun _=>((r⁻¹ • x) k) := funext (fun z=>packed_read C.frame hr.1 hr.2 term t x z (none,k))
    rw [H,fderiv_const_apply]
    rfl
  · let Φ := clock j term C.frame hr.1 hr.2 x t
    let L : X→L[ℝ]ℝ := EuclideanSpace.proj k
    have H : Q=L ∘ Φ ∘ cut := funext (fun z=>packed_read C.frame hr.1 hr.2 term t x z (some j,k))
    have hs := (rows hA C.k16 rfl C.cut C.hk hr.1 hr.2 C.hU C.hsc C.hlip C.x₀ C.hmode
      j term x (u i a).property).1
    change ContDiff ℝ ω Φ at hs
    have hd := (L.hasFDerivAt.comp (join w)
      (((hs.differentiable (by simp) _).hasFDerivAt.comp (join w) cut.hasFDerivAt))).fderiv
    rw [H,hd]
    simp only [ContinuousLinearMap.comp_apply,cut_join,Option.elim_some]
    rfl

end
end ColdStartV13.VisitImpulseNativeDeltaColumn
#print axioms ColdStartV13.VisitImpulseNativeDeltaColumn.native_column
