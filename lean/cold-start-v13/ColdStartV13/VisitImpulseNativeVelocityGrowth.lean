import ColdStartV13.VisitImpulseNativeRawVelocity
import ColdStartV13.VisitImpulseNativePullVelocityEnvelope
import ColdStartV13.VisitImpulseLocalRawFieldBaseL2

namespace ColdStartV13.VisitImpulseNativeVelocityGrowth
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap Finset
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitCoefficientPhysicalChart
open ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitImpulseFullArrayPair
open ColdStartV13.VisitImpulseNativeNonzeroAdjoint ColdStartV13.VisitImpulseNativeFullLog
open ColdStartV13.VisitImpulseNativeRawRate ColdStartV13.VisitImpulseCompactLagMeas
open ColdStartV13.VisitImpulseJointLagContinuity ColdStartV13.VisitImpulsePhi0Frozen
open ColdStartV13.VisitImpulseLocalRawFieldBaseL2 ColdStartV13.VisitImpulseScheduledFibrePrice
open ColdStartV13.VisitTerminalBlockPrice ColdStartV13.VisitFreshRootHigher
open ColdStartV13.LocalZeroGainBlock
open scoped ContDiff NNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "Z" => X×B
local notation "Op" => B→L[ℝ]B

/-- At the genuine fixed clock time and physical radius, the ordinary
input pullback V and its full derivative have linear growth. All
constants are finite and no dimension/precision claim is needed for
this noncompact integration domain. -/
theorem native (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) (t : Icc (0:ℝ) 1)
    (x : X) (i : Clock C.p) (l : List (Clock C.p)) (j : Fin (size C.p C.H)) :
    ∃ N≥(0:ℝ),∀ y : Tape C,
      ‖v C hr hr₁ t x i l j y‖≤N*(1+‖y‖) ∧
      ‖fderiv ℝ (v C hr hr₁ t x i l j) y‖≤N*(1+‖y‖) := by
  let R := fun y : Tape C=>(center C.frame x i l y,pair j y)
  let Φ := phi0 C.frame hr hr₁ t
  let j₀ := fun a : Z=>(fderiv ℝ Φ a).comp (ContinuousLinearMap.inr ℝ X B)
  let w₀ := fun a : Z=>W C hr hr₁ t a.1 a.2
  let J := j₀ ∘ R
  let W₀ := w₀ ∘ R
  let P : Z→L[ℝ]B := ContinuousLinearMap.snd ℝ X B
  let I : B→L[ℝ]Z := ContinuousLinearMap.inr ℝ X B
  let A := fun b (z : Z)=>injections C.frame hr hr₁ b z.1 z.2
  obtain ⟨b,hb⟩ := center_lip C x i l
  let pairR : Tape C→L[ℝ]B := ((readBlock (noise j).castSucc).prod (readBlock (active j).castSucc))
  have hRL : LipschitzWith (max b ‖pairR‖₊) R := hb.prodMk pairR.lipschitzWith
  have hRC : ContDiff ℝ 1 R := ((center_smooth C x i l).of_le (by simp)).prodMk pairR.contDiff
  have hF (s : ℝ) (hs : 0<s) (_ : s≤1) : ContDiff ℝ 2 (C.frame.force s) :=
    scheduled_force_two C s hs
  have hΦ : ContDiff ℝ 2 Φ :=
    contDiff_snd.sub (correction_contDiff C.frame hr hr₁ t hF (by norm_num))
  have hJac (a : Z) : j₀ a=fderiv ℝ (fun z=>Φ (a.1,z)) a.2 :=
    (VisitImpulseJointLagContinuity.fderiv_right Φ (hΦ.differentiable (by norm_num)) a.1 a.2).symm
  have hJC : ContDiff ℝ 1 J :=
    (((hΦ.fderiv_right (show (1:ℕ∞ω)+1≤2 by norm_num)).clm_comp contDiff_const).comp hRC)
  have hAA : 90≤C.A := by have := C.hA; omega
  let u : VisitFreshLocalRows.Times := (t,⟨0,by norm_num⟩,⟨1/2,by norm_num⟩)
  let D := fun z : Z=>VisitFreshLiteralPair.correction C.frame hr hr₁ u z.1 z.2
  have hD := (raw_pair hAA C.k16 rfl C.cut C.hk hr hr₁ C.hU C.hsc C.hlip C.x₀ C.hmode u).2
  have hd : Φ=fun z=>P z+D z := by
    funext z
    change z.2-correction C.frame hr hr₁ t z=z.2+D z
    rw [signed_correction C.frame hr hr₁ t.property z.1 z.2,sub_neg_eq_add]
  have hd' : fderiv ℝ Φ=fun z=>P+fderiv ℝ D z := by
    rw [hd]
    exact funext fun z=>(P.hasFDerivAt.add (hD.diff z).hasFDerivAt).fderiv
  let L₀ := (ContinuousLinearMap.compL ℝ B Z B).flip I
  have hJL : ∃ K : NNReal,LipschitzWith K J := by
    rw [show J=L₀ ∘ fderiv ℝ Φ ∘ R from rfl,hd']
    have hLipD := ((LipschitzWith.const P).add hD.dlip).comp hRL
    exact ⟨_,L₀.lipschitzWith.comp hLipD⟩
  have hF₁ (s : ℝ) (hs : 0<s) (hs' : s≤1) : ContDiff ℝ 1 (C.frame.force s) :=
    (hF s hs hs').of_le (by norm_num)
  let k₀ := C.frame.lip*((1-C.frame.lip*C.frame.localBound)⁻¹*3)
  have hA (i : Bool×Cube C.p) : ContDiff ℝ 1 (A i) ∧ LipschitzWith k₀ (A i) := by
    obtain ⟨b,k⟩ := i
    have h := actualForce_contDiff C.frame hr hr₁ hF₁ one_ne_zero k
    have hL := actualForce_lipschitz C.frame hr hr₁ k
    cases b
    · exact ⟨h.prodMk contDiff_const,(hL.prodMk (LipschitzWith.const (0:X))).weaken (max_le le_rfl (by positivity))⟩
    · exact ⟨contDiff_const.prodMk h,((LipschitzWith.const (0:X)).prodMk hL).weaken (max_le (by positivity) le_rfl)⟩
  have hWC : ContDiff ℝ 1 W₀ := by
    apply ContDiff.comp _ hRC
    exact ContDiff.sum (fun b _=>(hA b).1.const_smul (rates C.p C.q C.L r t b))
  have hWL : ∃ K : NNReal,LipschitzWith K W₀ := by
    have h : LipschitzWith (∑ b,‖rates C.p C.q C.L r t b‖₊*k₀) w₀ := by
      apply LipschitzWith.of_dist_le_mul
      intro y z
      rw [dist_eq_norm,dist_eq_norm]
      change ‖(∑ b,rates C.p C.q C.L r t b • A b y)-
        (∑ b,rates C.p C.q C.L r t b • A b z)‖≤_
      rw [←Finset.sum_sub_distrib]
      simp only [←smul_sub,NNReal.coe_sum,NNReal.coe_mul,coe_nnnorm,Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun b _=>by
        rw [norm_smul,mul_assoc]
        exact mul_le_mul_of_nonneg_left ((hA b).2.norm_sub_le y z) (norm_nonneg _)))
    exact ⟨_,h.comp hRL⟩
  obtain ⟨k,hk,hLip⟩ := scheduled_correction C hr hr₁ t
  have hU (y : Tape C) : IsUnit (J y) ∧ ‖Ring.inverse (J y)‖≤(1-(k:ℝ))⁻¹ := by
    obtain ⟨_,E,hE,hB,_⟩ := VisitImpulseFibreInverse.native_local C.frame hr hr₁ t hLip hk
      hF (R y).1 (R y).2
    have hJ : (E : Op)=J y := hE.trans (hJac (R y)).symm
    have hU := unit_fibre E
    refine ⟨hJ ▸ hU,?_⟩
    have hJ' : Ring.inverse (J y)=E.symm.toContinuousLinearMap := by
      have ha : E.toContinuousLinearMap*E.symm.toContinuousLinearMap=1 :=
        ContinuousLinearMap.ext E.apply_symm_apply
      have hb : E.symm.toContinuousLinearMap*E.toContinuousLinearMap=1 :=
        ContinuousLinearMap.ext E.symm_apply_apply
      let E₀ : Opˣ := ⟨E,E.symm,ha,hb⟩
      rw [←hJ,show (E:Op)=(E₀:Op) from rfl,Ring.inverse_unit]
      rfl
    rwa [hJ']
  have hEq : v C hr hr₁ t x i l j=fun y=>Ring.inverse (J y) (W₀ y) := by
    funext y
    change Ring.inverse (fderiv ℝ (fun w=>Φ ((R y).1,w)) (R y).2) (w₀ (R y))=
      Ring.inverse (j₀ (R y)) (w₀ (R y))
    rw [hJac]
  obtain ⟨_,hJₗ⟩ := hJL
  obtain ⟨_,hWₗ⟩ := hWL
  have hN : 0≤(1-(k:ℝ))⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast hk.le))
  have h := VisitImpulseNativePullVelocityEnvelope.bound J W₀ (hJC.differentiable one_ne_zero)
    (hWC.differentiable one_ne_zero) hJₗ hWₗ hN (fun y=>(hU y).1) (fun y=>(hU y).2)
  rw [hEq]
  refine ⟨_,by positivity,h⟩

end
end ColdStartV13.VisitImpulseNativeVelocityGrowth
#print axioms ColdStartV13.VisitImpulseNativeVelocityGrowth.native
