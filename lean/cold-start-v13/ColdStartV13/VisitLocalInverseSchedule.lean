import ColdStartV13.VisitLocalInverseJetAssembly

open private ColdStartV13.ImplicitRowStarCML.basisDir_sum from ColdStartV13.ImplicitRowStarCML
open private ColdStartV13.ImplicitRowTensorSlots.splitFor from ColdStartV13.ImplicitRowTensorSlots

namespace ColdStartV13.VisitLocalInverseSchedule
open Set Finset MeasureTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.VisitCoefficients
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitLocalAugmentedClockRows ColdStartV13.VisitLocalInverseJetAssembly
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowTensorPadding ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowTaylor
open ColdStartV13.RegSpaceFiniteRows ColdStartV13.V13PosteriorForce
open ColdStartV13.CumulantMajorant ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowLinearSplit
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.V13GainBoundedInverse ColdStartV13.V13GainCSecondDifferential
open scoped ContDiff InnerProduct NNReal

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

private theorem norm_of_first_split (L : V I→L[ℝ] V I) {c : ℝ} (hc : 0≤c)
    (h : splitBound (linearMatrix L) c) : ‖L‖≤c := by
  apply opNorm_le_bound _ hc
  intro x
  let y := L x
  have ha (i : I) : action (linearMatrix L) (fun k=>x k) i = y i := by
    have hh := congrArg ((PiLp.proj (𝕜:=ℝ) 2 (fun _ : I=>ℝ) i).comp L)
      (ColdStartV13.ImplicitRowStarCML.basisDir_sum x)
    simpa only [map_sum,map_smul,comp_apply,PiLp.proj_apply,smul_eq_mul,action,linearMatrix,mul_comm,y] using hh
  have he := h (fun i=>y i) (fun i=>x i)
  simp_rw [ha, sqrt_energy_eq_norm] at he
  have he' : (∑ j,y j*y j)=inner ℝ y y := by simp only [PiLp.inner_apply,Real.inner_apply]
  rw [he',real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at he
  rcases (norm_nonneg y).eq_or_lt with hy|hy
  · change ‖y‖≤c*‖x‖
    rw [← hy]
    positivity
  · exact le_of_mul_le_mul_left (by nlinarith only [he]) hy

private theorem first_split_of_jet {f : V I→V I} {x : V I} {c : ℝ} (hc : 0≤c)
    (h : allSplits (coeffTensor (jet f x 1)) c) :
    ‖fderiv ℝ f x‖≤c := by
  let S := PUnit.{1}⊕Fin 1
  let p : S→Prop := Sum.elim (fun _=>True) (fun _=>False)
  let a : Subtype p := ⟨.inl PUnit.unit,trivial⟩
  let b : {i // ¬p i} := ⟨.inr 0,by simp [p]⟩
  let _ : Unique (Subtype p) :=
    {default := a, uniq := by rintro ⟨i,hi⟩; cases i with
                           | inl u => cases u; rfl
                           | inr k => exact (False.elim hi)}
  let _ : Unique {i // ¬p i} :=
    {default := b, uniq := by rintro ⟨i,hi⟩; cases i with
                           | inl u => exact (False.elim (hi trivial))
                           | inr k => have he : k=0 := Subsingleton.elim _ _
                                      subst k; rfl}
  have hw := h p ⟨a.1,a.2⟩ ⟨b.1,b.2⟩
  let _ : Fintype (Subtype p→I) := Fintype.ofFinite _
  let _ : Fintype ({i // ¬p i}→I) := Fintype.ofFinite _
  have hw' : splitBound (flatten (coeffTensor (jet f x 1)) p) c := hw
  have he := splitBound_reindex hw' (Equiv.funUnique (Subtype p) I).symm
    (Equiv.funUnique {i // ¬p i} I).symm
  apply norm_of_first_split _ hc
  convert he using 1
  funext i j
  show linearMatrix (fderiv ℝ f x) i j = _
  unfold flatten coeffTensor jet linearMatrix
  simp [p,iteratedFDeriv_one_apply]

private theorem scheduled_tiny {B K s : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K) :
    Precision.a B K * rowBound (s*B) (Precision.q B K)≤1/64 := by
  obtain ⟨_,hq,hq2,_,_,_,_⟩ := scheduled_row_inputs hB hK hdy hCut
  let q := Precision.q B K
  let a := Precision.a B K
  let M := rowBound (s*B) q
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
  change a*M≤_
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
    _ ≤ 896*(1/2:ℝ)^16 :=
      mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one hq.le (by linarith)
        (show 16≤B-5 by omega)).trans (pow_le_pow_left₀ hq.le hq2 _)) (by norm_num)
    _ ≤ _ := by norm_num

set_option maxHeartbeats 2000000 in
/-- No smallness assumption remains on the actual chart in either
scheduled case. The global Jacobian is an actual two-sided unit. -/
theorem scheduled_bare_small {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ) {r : ℝ} (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (terminal : Bool) (x : V (Fin d)) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) (Z : Joint (Fin d)) :
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    ‖bare terminal F hr hr1 x u Z‖≤1/2 := by
  intro F
  let a := Precision.a B K
  let q := Precision.q B K
  let M := rowBound (s*B) q
  let s₀ := r*(q^2/2)
  have hs : 0<s₀ := mul_pos hr (div_pos (sq_pos_of_pos F.q_pos) two_pos)
  have ha : 0<a := Precision.a_pos (by omega)
  have hM : 0≤M := by unfold M rowBound; positivity
  have hh := (scheduled_correction_jets hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode
    terminal x hu Z (n:=1) Nat.zero_lt_one).1
  change allSplits (coeffTensor (jet (correction terminal F hr hr1 x u) Z 1))
      (2*(a*M*(16*r)^1*s₀/s₀^1)) at hh
  have he : 2*(a*M*(16*r)^1*s₀/s₀^1)=32*r*(a*M) := by
    rw [pow_one,pow_one,mul_div_cancel_right₀ _ hs.ne']
    ring
  rw [he] at hh
  change ‖-fderiv ℝ (correction terminal F hr hr1 x u) Z‖≤_
  rw [norm_neg]
  exact (first_split_of_jet (by positivity) hh).trans (calc
    _ ≤ 32*1*(1/64:ℝ) := by gcongr; exact scheduled_tiny hB hK hdy hCut
    _ = _ := by norm_num)

end
end ColdStartV13.VisitLocalInverseSchedule

#print axioms ColdStartV13.VisitLocalInverseSchedule.scheduled_bare_small
