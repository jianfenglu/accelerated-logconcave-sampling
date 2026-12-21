import ColdStartV13.ClockScheduledPhysicalSkewMark
import ColdStartV13.RegSpaceOperatorNorm
open private ColdStartV13.ClockFittedAllSlots.twoTensor_b0 ColdStartV13.ClockFittedAllSlots.zeroRelabel
  ColdStartV13.ClockFittedAllSlots.entry_adjoint from ColdStartV13.ClockFittedAllSlots
open private ColdStartV13.ClockAllSlotMatrixProduct.transpose_tensor from ColdStartV13.ClockAllSlotMatrixProduct
open private ColdStartV13.ClockScheduledPhysicalSkewMark.bound_grow from ColdStartV13.ClockScheduledPhysicalSkewMark
namespace ColdStartV13.VisitInverseScoreBanks
open Finset Set ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.ClockFittedAllSlots ColdStartV13.ClockAllSlotMatrixProduct
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowStars
open ColdStartV13.GainAxisWeightedInverse (d dd)
open scoped ContDiff
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "W" => V I
local notation "Op" => W→L[ℝ]W

theorem b0_op_of_splits (K : W→Op) (z : W) {m : ℝ} (hm : 0≤m)
    (h : allSplits (matrixTensor (b0 K z)) m) : ‖K z‖≤m := by
  let M := (continuousMultilinearCurryFin1 ℝ W W).symm (K z)
  have he : rename ColdStartV13.ClockFittedAllSlots.zeroRelabel (matrixTensor (b0 K z)) = coeffTensor M := rfl
  have hh := allSplits_rename ColdStartV13.ClockFittedAllSlots.zeroRelabel h
  rw [he] at hh
  have hs := RegSpaceOperatorNorm.multilinear_norm_le_split (by decide : 0<1) M hm hh
  rw [show ‖M‖=‖K z‖ from LinearIsometryEquiv.norm_map _ _] at hs
  exact hs

def A (K : W→Op) (w : W) : Op := ContinuousLinearMap.id ℝ W + K w
def J (K : W→Op) (w : W) : Op := Ring.inverse (A K w)
def E₀ (K : W→Op) (w : W) : Op := J K w - ContinuousLinearMap.id ℝ W

omit [DecidableEq I] in
theorem inverse_facts (K : W→Op) (hK : ContDiff ℝ 2 K)
    (hsmall : ∀ w,‖K w‖≤1/2) :
    ContDiff ℝ 2 (A K) ∧ ContDiff ℝ 2 (J K) ∧
    (∀ w,(A K w).comp (J K w)=ContinuousLinearMap.id ℝ W) ∧
    (∀ w,(J K w).comp (A K w)=ContinuousLinearMap.id ℝ W) ∧
    (∀ w,‖J K w‖≤2) := by
  have hUnit (w) : IsUnit (A K w) := by
    have hu := isUnit_one_sub_of_norm_lt_one (x:=-K w) ((norm_neg _).le.trans_lt ((hsmall w).trans_lt (by norm_num)))
    rw [sub_neg_eq_add] at hu
    exact hu
  have hA : ContDiff ℝ 2 (A K) := contDiff_const.add hK
  have hJ : ContDiff ℝ 2 (J K) := by
    apply contDiff_iff_contDiffAt.mpr
    intro w
    obtain ⟨u,hu⟩ := hUnit w
    have hh : ContDiffAt ℝ 2 Ring.inverse (A K w) := hu ▸ contDiffAt_ringInverse ℝ u
    exact hh.comp w (hA.contDiffAt)
  have hAJ (w) : (A K w).comp (J K w)=ContinuousLinearMap.id ℝ W := Ring.mul_inverse_cancel _ (hUnit w)
  have hJA (w) : (J K w).comp (A K w)=ContinuousLinearMap.id ℝ W := Ring.inverse_mul_cancel _ (hUnit w)
  refine ⟨hA,hJ,hAJ,hJA,fun w=>?_⟩
  apply opNorm_le_bound _ (by norm_num)
  intro v
  let y := J K w v
  have e : y + K w y = v := congrArg (fun M : Op=>M v) (hAJ w)
  have hb : ‖y‖≤‖v‖+‖K w y‖ := by
    have he : y=v-K w y := eq_sub_of_add_eq e
    calc ‖y‖=‖v-K w y‖:=congrArg norm he
         _ ≤ _ := norm_sub_le _ _
  have hc := ((K w).le_opNorm y).trans (mul_le_mul_of_nonneg_right (hsmall w) (norm_nonneg y))
  change ‖y‖≤2*‖v‖
  linarith

private theorem b1_A (K : W→Op) (z : W) : b1 (A K) z=b1 K z := by
  funext w i j
  have hh : fderiv ℝ (A K)=fderiv ℝ K := funext (fun x=>fderiv_const_add _)
  simp only [b1,d,hh]
private theorem b2_A (K : W→Op) (z : W) : b2 (A K) z=b2 K z := by
  funext w i j
  have hh : fderiv ℝ (A K)=fderiv ℝ K := funext (fun x=>fderiv_const_add _)
  simp only [b2,dd,d,hh]
private theorem b1_E₀ (K : W→Op) (z : W) : b1 (E₀ K) z=b1 (J K) z := by
  funext w i j
  have hh : fderiv ℝ (E₀ K)=fderiv ℝ (J K) := funext (fun x=>fderiv_sub_const _)
  simp only [b1,d,hh]
private theorem b2_E₀ (K : W→Op) (z : W) : b2 (E₀ K) z=b2 (J K) z := by
  funext w i j
  have hh : fderiv ℝ (E₀ K)=fderiv ℝ (J K) := funext (fun x=>fderiv_sub_const _)
  simp only [b2,dd,d,hh]

theorem inverse_banks (K : W→Op) (hK : ContDiff ℝ 2 K) (z : W) (H : (I→ℝ)→ℝ)
    (hH : ∀ w,0≤H w) {m : ℝ} (hm : 0≤m) (hsmall : ∀ w,‖K w‖≤1/2)
    (h₀ : Bound (b0 K z) H m m) (h₁ : Bound (b1 K z) H m m) (h₂ : Bound (b2 K z) H m m) :
    let e : Price := (2*m,2*m)
    let u : Price := (m,m)
    Bound (b0 (E₀ K) z) H e.1 e.2 ∧
    Bound (b1 (E₀ K) z) H (js e u).1 (js e u).2 ∧
    Bound (b2 (E₀ K) z) H (j2 e u u).1 (j2 e u u).2 := by
  intro e u
  obtain ⟨hA,hJ,hAJ,hJA,hN⟩ := inverse_facts K hK hsmall
  have hKK : (fun y=>A K y-ContinuousLinearMap.id ℝ W)=K := by
    funext y
    exact add_sub_cancel_left _ _
  have h₀' := h₀
  rw [←hKK] at h₀'
  have hPrice := actual_inverse_deviation_b0 (A K) (J K) z H h₀' (hAJ z) (hJA z) (hN z)
  have heq : E₀ K z = -((J K z).comp (K z)) := by
    have ee : J K z+(J K z).comp (K z)=ContinuousLinearMap.id ℝ W := by
      simpa only [A,ContinuousLinearMap.comp_add,ContinuousLinearMap.comp_id] using hJA z
    unfold E₀
    rw [←ee]
    abel
  have hBound : Bound (b0 (E₀ K) z) H e.1 e.2 := by
    refine ⟨b0_allSplits_op (E₀ K) z (2*m) ?_,hPrice.2⟩
    rw [heq,norm_neg]
    exact (opNorm_comp_le _ _).trans (mul_le_mul (hN z) (b0_op_of_splits K z hm h₀.1) (norm_nonneg _) (by norm_num))
  have hB := actual_inverse_allSlots (A K) (J K) z hA hJ hAJ hJA H hH
    (e:=e) (a1:=u) (a2:=u) (show 0≤2*m by positivity) hm hm hBound
    (b1_A K z ▸ h₁) (b2_A K z ▸ h₂)
  exact ⟨hBound,b1_E₀ K z ▸ hB.1,b2_E₀ K z ▸ hB.2⟩
def score (K : W→Op) (r : ℝ) (w : W) : Op := r⁻¹ • (E₀ K w).adjoint

omit [DecidableEq I] in
private theorem adj_d (F : W→Op) (hF : Differentiable ℝ F) (x u : W) :
    d (fun v=>(F v).adjoint) x u=(d F x u).adjoint := by
  let M : Op ≃ₗᵢ[ℝ] Op := ContinuousLinearMap.adjoint
  have he := (M.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x (hF x).hasFDerivAt).fderiv
  exact congrArg (fun k : W→L[ℝ] Op=>k u) he

theorem adj_banks (F : W→Op) (hF : ContDiff ℝ 2 F) (z : W) :
    b0 (fun v=>(F v).adjoint) z=transpose (b0 F z) ∧
    b1 (fun v=>(F v).adjoint) z=transpose (b1 F z) ∧
    b2 (fun v=>(F v).adjoint) z=transpose (b2 F z) := by
  have hd := hF.differentiable (by norm_num)
  refine ⟨?_,?_,?_⟩
  · funext w i j; exact ColdStartV13.ClockFittedAllSlots.entry_adjoint _ i j
  · funext w i j
    unfold b1 transpose
    rw [adj_d _ hd]
    exact ColdStartV13.ClockFittedAllSlots.entry_adjoint _ i j
  · funext w i j
    let u := basisDir (w (.inl PUnit.unit))
    let v := basisDir (w (.inr PUnit.unit))
    change entry (d (fun y=>d (fun w=>(F w).adjoint) y u) z v) i j=entry (dd F z u v) j i
    have hD : Differentiable ℝ (fun y=>d F y u) :=
      ((hF.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).clm_apply contDiff_const).differentiable one_ne_zero
    rw [show (fun y=>d (fun w=>(F w).adjoint) y u)=(fun y=>(d F y u).adjoint) from funext (fun y=>adj_d _ hd y u),
      adj_d _ hD]
    exact ColdStartV13.ClockFittedAllSlots.entry_adjoint _ i j

omit [DecidableEq I] in
theorem bound_transpose {D : Type} [Fintype D] {M : (D→I)→I→I→ℝ} {H : (I→ℝ)→ℝ} {p t : ℝ}
    (h : Bound M H p t) : Bound (transpose M) H p t := by
  unfold Bound
  rw [ColdStartV13.ClockAllSlotMatrixProduct.transpose_tensor]
  exact ⟨allSplits_rename _ h.1,allTests_rename _ h.2⟩

private theorem small_prices {m : ℝ} (hm : 0≤m) (hsm : m≤1/2) :
    let e : Price := (2*m,2*m)
    let u : Price := (m,m)
    (js e u).1≤12*m ∧ (js e u).2≤12*m ∧
    (j2 e u u).1≤12*m ∧ (j2 e u u).2≤12*m := by
  intro e u
  let l := m+2*m*m
  let k := l+l*(2*m)
  have hl : l≤2*m := by dsimp only [l];nlinarith only [mul_le_mul_of_nonneg_right hsm hm]
  have hk : k≤4*m := by
    dsimp only [k];nlinarith only [hl,mul_le_mul_of_nonneg_left hsm (show 0≤l by dsimp [l];positivity)]
  have hcross : k*l≤4*m := by
    exact (mul_le_mul_of_nonneg_left (hl.trans (show 2*m≤1 by linarith)) (show 0≤k by dsimp [k,l];positivity)).trans (by simpa using hk)
  have hr : m+m*(2*m)=l := by dsimp [l];ring
  simp only [js,jl,jr,pc,pa,j2,e,u,max_self,hr]
  change k≤12*m ∧ k≤12*m ∧ k*l+k*l+k≤12*m ∧ k*l+k*l+k≤12*m
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem normalized_score_banks (K : W→Op) (hK : ContDiff ℝ 2 K) (z : W) (H : (I→ℝ)→ℝ)
    (hH : ∀ w,0≤H w) {r m : ℝ} (hr : 0<r) (hm : 0≤m) (hsm : m≤1/2)
    (hsmall : ∀ w,‖K w‖≤1/2)
    (h₀ : Bound (b0 K z) H m m) (h₁ : Bound (b1 K z) H m m) (h₂ : Bound (b2 K z) H m m) :
    let c := r⁻¹*(12*m)
    Bound (b0 (score K r) z) H c c ∧ Bound (b1 (score K r) z) H c c ∧
    Bound (b2 (score K r) z) H c c := by
  intro c
  obtain ⟨h0,h1,h2⟩ := inverse_banks K hK z H hH hm hsmall h₀ h₁ h₂
  have p := small_prices hm hsm
  have he₀ := ColdStartV13.ClockScheduledPhysicalSkewMark.bound_grow hH h0
    (show 2*m≤12*m by linarith) (show 2*m≤12*m by linarith)
  have he₁ := ColdStartV13.ClockScheduledPhysicalSkewMark.bound_grow hH h1 p.1 p.2.1
  have he₂ := ColdStartV13.ClockScheduledPhysicalSkewMark.bound_grow hH h2 p.2.2.1 p.2.2.2
  have hJ := (inverse_facts K hK hsmall).2.1
  have hE : ContDiff ℝ 2 (E₀ K) := hJ.sub contDiff_const
  obtain ⟨t0,t1,t2⟩ := adj_banks (E₀ K) hE z
  let M : Op ≃ₗᵢ[ℝ]Op := ContinuousLinearMap.adjoint
  have hAdj : ContDiff ℝ 2 (fun v=>(E₀ K v).adjoint) := M.toContinuousLinearEquiv.contDiff.comp hE
  change Bound (b0 (fun v=>r⁻¹ • (E₀ K v).adjoint) z) H c c ∧ _ ∧ _
  unfold score
  rw [b0_smul,b1_smul _ hAdj,b2_smul _ hAdj,t0,t1,t2]
  have hAbs : |r⁻¹|=r⁻¹ := abs_of_nonneg (inv_nonneg.mpr hr.le)
  obtain ⟨p0,p1,p2⟩ := And.intro ((bound_transpose he₀).smul r⁻¹) (And.intro ((bound_transpose he₁).smul r⁻¹) ((bound_transpose he₂).smul r⁻¹))
  rw [hAbs] at p0 p1 p2
  exact ⟨p0,p1,p2⟩

end
end ColdStartV13.VisitInverseScoreBanks
#print axioms ColdStartV13.VisitInverseScoreBanks.inverse_banks
#print axioms ColdStartV13.VisitInverseScoreBanks.normalized_score_banks
