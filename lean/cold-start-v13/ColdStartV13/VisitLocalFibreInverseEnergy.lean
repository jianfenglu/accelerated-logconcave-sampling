import ColdStartV13.VisitLocalLagTableEnergy
import ColdStartV13.VisitComparisonChartBudget

/-! Zero-gain diagonal array block of the genuine lag inverse.
The perturbation is the derivative of the actual numerical clock, and
both inverse difference identities are needed for the two weighted tests. -/
namespace ColdStartV13.VisitLocalFibreInverseEnergy

open Set Finset MeasureTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature
open ColdStartV13.VisitGrid ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainClock
open ColdStartV13.VisitLocalMomentumTableEnergy ColdStartV13.VisitLocalPositionClockEnergy
open ColdStartV13.VisitLocalOutputTableEnergy ColdStartV13.VisitLocalLagTableEnergy
open ColdStartV13.VisitComparisonChartBudget
open scoped InnerProduct ContDiff

noncomputable section

private theorem inverse_diagonal_first {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (A : E→L[ℝ]E) (hA : ‖A‖≤1/2) :
    let N := Ring.inverse (1+A)-1
    ‖N‖≤2*‖A‖ ∧
      (∀ v : E, ‖N v‖≤2*‖A v‖) ∧
      (∀ v : E, ‖N.adjoint v‖≤2*‖A.adjoint v‖) := by
  intro N
  obtain ⟨U,hU,hNorm⟩ := small_operator_inverse (by norm_num : (1/2:ℝ)<1) hA
  let S := (U.symm : E→L[ℝ]E)
  let W : (E→L[ℝ]E)ˣ := ⟨U,S,by ext1 v; exact U.apply_symm_apply v,by ext1 v; exact U.symm_apply_apply v⟩
  have hW : (W : E→L[ℝ]E)=1+A := hU
  have hS : Ring.inverse (1+A)=S := by rw [← hW,Ring.inverse_unit]; rfl
  have hSn : ‖S‖≤2 := hNorm.trans_eq (by norm_num)
  have hNₗ : N=-(S.comp A) := by
    change Ring.inverse (1+A)-1=_
    rw [hS]
    ext1 v
    have hv := U.symm_apply_apply v
    change S ((U : E→L[ℝ]E) v)=v at hv
    rw [hU,add_apply] at hv
    change S (v+A v)=v at hv
    rw [map_add] at hv
    change S v-v = -(S (A v))
    calc
      S v-v = S v-(S v+S (A v)) := congrArg (fun q=>S v-q) hv.symm
      _ = _ := by abel
  have hNᵣ : N=-(A.comp S) := by
    change Ring.inverse (1+A)-1=_
    rw [hS]
    ext1 v
    have hv := U.apply_symm_apply v
    change (U : E→L[ℝ]E) (S v)=v at hv
    rw [hU,add_apply] at hv
    change S v+A (S v)=v at hv
    change S v-v = -(A (S v))
    calc
      S v-v = S v-(S v+A (S v)) := congrArg (fun q=>S v-q) hv.symm
      _ = _ := by abel
  refine ⟨?_,?_,?_⟩
  · rw [hNₗ,norm_neg]
    exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right hSn (norm_nonneg _))
  · intro v
    rw [hNₗ,neg_apply,norm_neg,comp_apply]
    exact (S.le_opNorm _).trans (mul_le_mul_of_nonneg_right hSn (norm_nonneg _))
  · intro v
    rw [hNᵣ,map_neg,adjoint_comp,neg_apply,norm_neg,comp_apply]
    exact (S.adjoint.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (by simpa only [LinearIsometryEquiv.norm_map] using hSn) (norm_nonneg _))

set_option maxHeartbeats 700000 in
private theorem scheduled_inverse_small {B K s : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {r : ℝ} (hr : 0<r) (hr1 : r≤1) :
    r*(8*rowBound (s*B) (Precision.q B K)+4*r)*Precision.a B K≤1/2 := by
  obtain ⟨_,hq,hq2,_,_,_,_⟩ := scheduled_row_inputs hB hK hdy hCut
  let q := Precision.q B K
  let a := Precision.a B K
  let M := rowBound (s*B) q
  have hM₀ : 0≤M := by unfold M rowBound; positivity
  have hCard : (Fintype.card (Cube (s*B)):ℝ)≤8*(Precision.n B K:ℝ) := by
    have he : (2^(s*B):ℕ)^4=Precision.n B K := by unfold Precision.n; rw [Precision.M₀_dyadic hdy]
    exact_mod_cast (card_cube_le _).trans_eq (congrArg (8*·) he)
  have hnq : (Precision.n B K:ℝ)≤q⁻¹ := by
    change (Precision.n B K:ℝ)≤(((Precision.n B K:ℝ)^K)⁻¹)⁻¹
    rw [inv_inv]
    have hn : 1≤Precision.n B K := by
      unfold Precision.n Precision.M₀
      exact Nat.one_le_pow 4 _ (Nat.one_le_pow B K (by omega))
    simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ)≤Precision.n B K by exact_mod_cast hn)
      (show 1≤K by omega)
  have hAM : a*M≤1/32 := by
    calc
      _ ≤ q^B*((8*q⁻¹)*(112/q^4)) := by
        change q^B*((Fintype.card (Cube (s*B)):ℝ)*(112/q^4))≤_
        gcongr
        exact hCard.trans (mul_le_mul_of_nonneg_left hnq (by norm_num))
      _ = 896*q^(B-5) := by
        have hp : q^B=q^(B-5)*q^5 := by rw [← pow_add]; congr 1; omega
        rw [hp]
        calc
          _ = 896*q^(B-5)*(q*q⁻¹) := by field_simp [hq.ne']; ring
          _ = _ := by rw [mul_inv_cancel₀ hq.ne',mul_one]
      _ ≤ 896*(1/2:ℝ)^16 := by
        exact mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one hq.le (by linarith)
          (show 16≤B-5 by omega)).trans (pow_le_pow_left₀ hq.le hq2 _)) (by norm_num)
      _ ≤ _ := by norm_num
  have ha : a≤1/32 := by
    change q^B≤_
    exact ((pow_le_pow_of_le_one hq.le (by linarith) (show 5≤B by omega)).trans
      (pow_le_pow_left₀ hq.le hq2 _)).trans_eq (by norm_num)
  have ha₀ : 0≤a := (Precision.a_pos (by omega)).le
  change r*(8*M+4*r)*a≤_
  calc
    _ ≤ 1*(8*M+4*r)*a := by gcongr
    _ ≤ 1*(8*M+4*1)*a := by gcongr
    _ ≤ _ := by nlinarith only [hAM,ha]


set_option maxHeartbeats 2300000 in
/-- Exact zero-gain array-to-array inverse block, without assuming a
chart inverse or bounding marked tests by ambient Euclidean energy.
This does not include the center-to-array block or higher derivatives. -/
theorem scheduled_zeroGain_inverse_AA_energy {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ) {r : ℝ} (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (x : V (Fin d)) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) (Z : Marks (V (Fin d))) :
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let H := lagEnergy false μ F hr hr1 x u Z
    let N := Ring.inverse (fderiv ℝ (localClock false F hr hr1 x u) Z)-1
    let C := 2*r*(8*rowBound p q+4*r)
    ‖N‖≤C*a ∧
      (∀ v : Marks (V (Fin d)),‖N v‖≤C*Real.sqrt (a*(H v.fst+H v.snd))) ∧
      (∀ v : Marks (V (Fin d)),‖N.adjoint v‖≤C*Real.sqrt (a*(H v.fst+H v.snd))) := by
  intro p a q F μ H N C
  let E := V (Fin d)
  let M := Marks E
  let Θ := localClock false F hr hr1 x u
  let J := fderiv ℝ Θ Z-1
  let Lg := lagB false F hr hr1 x u
  let D := fderiv ℝ Lg Z
  let I := (WithLp.prodContinuousLinearEquiv 2 ℝ E M).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ E M)
  let C₀ := 8*rowBound p q+4*r
  have ha : 0<a := Precision.a_pos (by omega)
  have hF (t : ℝ) (ht : 0<t) (_ : t≤1) : ContDiff ℝ 2 (F.force t) := by
    have hForce : F.force=fun t=>ForceMixing.meanForce μ (scaledPotential U a) t := by
      unfold F ScheduledComparisonLaw.posteriorFrame scheduledFrame
      generalize scheduled_row_inputs hB hK hdy hCut = hData
      rcases hData with ⟨hp,hq,hQ,hL,hα,hM,hcon⟩
      rfl
    rw [hForce]
    exact ClockTableHessian.actual_physical_force_smooth hk ha hU hsc hLip x₀ hmode t ht 2
  have hΘ : ContDiff ℝ 2 Θ := by
    have he : Θ=fun A : M=>(WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm
        (phi0 F hr hr1 u (x,WithLp.ofLp A)) :=
      funext (localClock_zeroGain_eq F hr hr1 x u)
    rw [he]
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.contDiff.comp
      ((phi0_clock_contDiff F hr hr1 hF x).comp
        (contDiff_const.prodMk (WithLp.prodContinuousLinearEquiv 2 ℝ E E).contDiff))
  have hIe (v : M) : I v=WithLp.toLp 2 (0,v) := rfl
  have hIn (v : M) : ‖I v‖=‖v‖ := by
    rw [hIe]
    exact WithLp.norm_toLp_snd 2 E M v
  have hIAdj (v : M) : I.adjoint (I v)=v := by
    apply ext_inner_left ℝ
    intro w
    rw [adjoint_inner_right,hIe w,hIe v,WithLp.prod_inner_apply]
    change inner ℝ (0:E) 0 + inner ℝ w v = _
    simp
  have hLag (Y : M) : Lg Y=I (r⁻¹ • (Θ Y-Y)) := by
    rw [hIe]
    apply WithLp.ofLp_injective
    apply Prod.ext
    · change F.force r x-F.force r x=0
      exact sub_self _
    · apply WithLp.ofLp_injective
      apply Prod.ext
      · change r⁻¹ • ((Θ Y).fst-Y.fst)+(0:ℝ) • F.force r x=r⁻¹ • ((Θ Y).fst-Y.fst)
        rw [zero_smul,add_zero]
      · rfl
  have hD : D=I.comp (r⁻¹ • J) := by
    have hθ := (hΘ.differentiable (by norm_num) Z).hasFDerivAt
    have h := I.hasFDerivAt.comp Z ((hθ.sub (hasFDerivAt_id Z)).const_smul r⁻¹)
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall hLag)).fderiv
  have hDF (v : M) : ‖J v‖=r*‖D v‖ := by
    rw [hD,comp_apply,hIn,smul_apply,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),← mul_assoc,
      mul_inv_cancel₀ hr.ne',one_mul]
  have hDA (v : M) : ‖J.adjoint v‖=r*‖D.adjoint (I v)‖ := by
    rw [hD,adjoint_comp,comp_apply,hIAdj,map_smulₛₗ]
    change ‖J.adjoint v‖=r*‖r⁻¹ • J.adjoint v‖
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
  have h := scheduled_lagB_first_energy hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode false x hu Z
  have hC₀ : 0≤C₀ := by dsimp only [C₀,rowBound]; positivity
  have hC : C=2*(r*C₀) := by dsimp only [C,C₀]; ring
  have hJn : ‖J‖≤r*C₀*a := by
    apply opNorm_le_bound _ (by positivity)
    intro v
    rw [hDF]
    have hd : ‖D‖≤C₀*a := h.1
    exact (mul_le_mul_of_nonneg_left
      ((D.le_opNorm v).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))) hr.le).trans_eq (by ring)
  have hJ₁ (v : M) : ‖J v‖≤(r*C₀)*Real.sqrt (a*(H v.fst+H v.snd)) := by
    rw [hDF]
    exact (mul_le_mul_of_nonneg_left (h.2.1 v) hr.le).trans_eq (by ring)
  have hH0 : H (0:E)=0 := by
    simp [H,lagEnergy,tableEnergy,ForceMixing.smoothHessian]
  have hJ₂ (v : M) : ‖J.adjoint v‖≤(r*C₀)*Real.sqrt (a*(H v.fst+H v.snd)) := by
    rw [hDA]
    have hh : ‖D.adjoint (I v)‖≤C₀*Real.sqrt (a*(H (I v).fst+H (I v).snd.fst+H (I v).snd.snd)) := h.2.2 _
    rw [hIe] at hh
    change ‖D.adjoint (WithLp.toLp 2 (0,v))‖≤C₀*Real.sqrt (a*(H 0+H v.fst+H v.snd)) at hh
    rw [hH0,zero_add] at hh
    exact (mul_le_mul_of_nonneg_left hh hr.le).trans_eq (by ring)
  have hsmall : ‖J‖≤1/2 := hJn.trans (scheduled_inverse_small hB hK hdy hCut hr hr1)
  have hInv := inverse_diagonal_first J hsmall
  have hN : N=Ring.inverse (1+J)-1 := by
    change Ring.inverse (fderiv ℝ Θ Z)-1=_
    have he : (1+J)=fderiv ℝ Θ Z := by dsimp only [J]; abel
    rw [he]
  rw [hN,hC]
  refine ⟨hInv.1.trans ((mul_le_mul_of_nonneg_left hJn (by norm_num)).trans_eq (by ring)),?_,?_⟩
  · intro v
    exact (hInv.2.1 v).trans ((mul_le_mul_of_nonneg_left (hJ₁ v) (by norm_num)).trans_eq (by ring))
  · intro v
    exact (hInv.2.2 v).trans ((mul_le_mul_of_nonneg_left (hJ₂ v) (by norm_num)).trans_eq (by ring))

end
end ColdStartV13.VisitLocalFibreInverseEnergy

#print axioms ColdStartV13.VisitLocalFibreInverseEnergy.scheduled_zeroGain_inverse_AA_energy
