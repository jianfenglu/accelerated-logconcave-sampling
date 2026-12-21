import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808ClosedNativeChart
import ColdStartV13.V0808InitialPositionChart
import ColdStartV13.VisitGainTimeInitialFullHessianPrice

/-! The dimension-free inverse and second-jet prices on the literal
continuously fitted initial row. The inverse price uses the previously
checked native displacement theorem, not a matrix condition number
on the full padded ambient state. -/
namespace ColdStartV13.V0808DirectFourthNativeGeometry
open Set ContinuousLinearMap InnerProductSpace
open scoped NNReal
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift_isometry)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitFullArrayChart (replaceRow rowEquiv)
open ColdStartV13.VisitFreshInitialPricing (actual_root_price)
open ColdStartV13.VisitSparePhysical (basis_unit)
open ColdStartV13.V0808ClosedNativeChart (root slice)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => State d n

theorem hessian (C : Data d) : 8*(14680064*C.q⁻¹^5*C.a)≤117440512 := by
  have hq₀ : 0<C.q := C.frame.q_pos
  have hq₂ : C.q^2≤1/2 := C.frame.q_ceil
  have hq₁ : C.q≤1 := by nlinarith only [hq₂,sq_nonneg (C.q-1)]
  have hA : 5≤C.A := by have := C.hA; omega
  have hqA : C.a=C.q^5*C.q^(C.A-5) := by
    change C.q^C.A = _
    rw [←pow_add,show 5+(C.A-5)=C.A by omega]
  have ha : C.q⁻¹ ^ 5 * C.a=C.q^(C.A-5) := by
    rw [hqA,inv_pow,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hq₀.ne'),one_mul]
  calc
    _ = 117440512 * (C.q⁻¹^5 * C.a) := by ring
    _ ≤ 117440512 * 1 := mul_le_mul_of_nonneg_left
      (ha.symm ▸ pow_le_one₀ hq₀.le hq₁) (by norm_num)
    _ = _ := mul_one _

theorem inverse (R : X→L[ℝ]A) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (D : X→X≃X)
    (hD : ∀x z x' z',‖((D x).symm z-z)-((D x').symm z'-z')‖≤
      ‖x-x'‖+(1/2)*‖z-z'‖) :
    LipschitzWith (10:ℝ≥0) (rowEquiv R hR D).symm := by
  let P₁ := fst ℝ X A
  let P₂ := snd ℝ X A
  let B := R.adjoint.comp P₂
  let P := P₁.prod B
  let I := (inr ℝ X A).comp R
  let δ := fun y : X×X=>(D y.1).symm y.2-y.2
  have hRW := (R.norm_map_iff_adjoint_comp_self).2 hR
  have hRn : ‖R‖≤1 := opNorm_le_bound _ zero_le_one (fun x=>by rw [hRW,one_mul])
  have hRa : ‖R.adjoint‖≤1 := by rwa [adjoint.norm_map]
  have hBn : ‖B‖≤1 := (opNorm_comp_le _ _).trans
    (by simpa using mul_le_mul hRa (norm_snd_le ℝ X A) (norm_nonneg _) zero_le_one)
  have hIn : ‖I‖≤1 := (opNorm_comp_le _ _).trans
    (by simpa using mul_le_mul (norm_inr_le_one ℝ X A) hRn (norm_nonneg _) zero_le_one)
  have hPn : ‖P‖≤1 := by
    change ‖P₁.prod B‖≤1
    rw [opNorm_prod,Prod.norm_def]
    exact max_le (norm_fst_le ℝ X A) hBn
  have hδ : ∀x y : X×X,‖δ x-δ y‖≤(3/2:ℝ)*‖x-y‖ := by
    intro x y
    have h1 : ‖x.1-y.1‖≤‖x-y‖ := le_max_left _ _
    have h2 : ‖x.2-y.2‖≤‖x-y‖ := le_max_right _ _
    exact (hD x.1 x.2 y.1 y.2).trans (by linarith only [h1,h2])
  have he (x : S) : (rowEquiv R hR D).symm x=x+I (δ (P x)) := by
    apply Prod.ext
    · change x.1=x.1+0
      exact (add_zero _).symm
    · rfl
  apply lipschitzWith_iff_norm_sub_le.2
  intro x y
  have hPz : ‖P x-P y‖≤‖x-y‖ := by
    rw [←map_sub]
    exact (P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hPn)
  have hIz : ‖I (δ (P x)-δ (P y))‖≤‖δ (P x)-δ (P y)‖ :=
    (I.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hIn)
  calc
    _ = ‖(x-y)+I (δ (P x)-δ (P y))‖ := by
      rw [he x,he y,add_sub_add_comm,←I.map_sub (δ (P x)) (δ (P y))]
    _ ≤ ‖x-y‖+‖I (δ (P x)-δ (P y))‖ := norm_add_le _ _
    _ ≤ ‖x-y‖+(3/2:ℝ)*‖x-y‖ := add_le_add le_rfl
      (hIz.trans ((hδ _ _).trans (mul_le_mul_of_nonneg_left hPz (by norm_num))))
    _ ≤ _ := by push_cast; linarith only [norm_nonneg (x-y)]

set_option maxHeartbeats 1200000 in
theorem chart {m : ℕ} (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (E : State d (m+1)≃State d (m+1)) (he : ∀y,E y=slice C t y) :
    ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm ∧
    (∀x,‖fderiv ℝ E.symm (E x)‖≤10) ∧
    (∀x,‖fderiv ℝ (fderiv ℝ E) x‖≤117440512) := by
  obtain ⟨D,_,hB,hRow,_,_,_⟩ := V0808InitialPositionChart.actual C ht
  have hA : 90≤C.A := by have := C.hA; omega
  have hv : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  obtain ⟨D',hD',hP⟩ := actual_root_price hA C.k16 (show C.k=2^C.s from rfl)
    C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode (2*t) hv
  have hSame : D=D' := funext (fun x=>Equiv.ext (fun z=>(hRow x z).trans (hD' x z).symm))
  subst D'
  let R := root (d:=d) (n:=m)
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X := lift_isometry _ (basis_unit _)
  have hE : E=rowEquiv R hR D := by
    apply Equiv.ext
    intro y
    rw [he]
    change replaceRow R (fun x z=>V0808ClosedNativeChart.momentum C (2*t) x z) y=
      replaceRow R (fun x z=>D x z) y
    exact congrArg (fun g : X→X→X=>replaceRow R g y)
      (funext (fun x=>funext (fun z=>(hRow x z).symm)))
  have hL : LipschitzWith (10:ℝ≥0) E.symm := by
    rw [hE]
    apply inverse R hR D
    intro x z x' z'
    have hN : 0≤‖x-x'‖+(1/2:ℝ)*‖z-z'‖ :=
      add_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))
    exact ((hP x z x' z').2).trans
      ((mul_le_mul_of_nonneg_right C.pars.2.1 hN).trans_eq (one_mul _))
  obtain ⟨Es,hEs⟩ := V0808ClosedNativeChart.smooth (n:=m) C
  obtain ⟨hEq,hC,hI⟩ := hEs t ht
  have hE' : E=Es t := Equiv.ext (fun y=>(he y).trans (hEq y).symm)
  rw [←hE'] at hC hI
  refine ⟨hC,hI,fun x=>((hI.differentiable (by norm_num) (E x)).hasFDerivAt).le_of_lipschitz hL,?_⟩
  intro x
  rw [hE]
  exact (VisitGainTimeInitialFullHessianPrice.actual C ht R hR D hB x).trans
    (hessian C)

end
end ColdStartV13.V0808DirectFourthNativeGeometry
#assert_standard_axioms ColdStartV13.V0808DirectFourthNativeGeometry.hessian
#assert_standard_axioms ColdStartV13.V0808DirectFourthNativeGeometry.inverse
#assert_standard_axioms ColdStartV13.V0808DirectFourthNativeGeometry.chart
#print axioms ColdStartV13.V0808DirectFourthNativeGeometry.chart
