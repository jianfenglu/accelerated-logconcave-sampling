import ColdStartV13.VisitLocalAugmentedReadoutJets
namespace ColdStartV13.VisitClockMarkPolynomial
open Set Finset MeasureTheory
open ColdStartV13.VisitLocalAugmentedReadoutJets
open ColdStartV13.VisitLocalAugmentedClockRows
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.VisitCoefficients
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ImplicitRowTensorPadding ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowTaylor
open ColdStartV13.RegSpaceFiniteRows ColdStartV13.V13PosteriorForce
open ColdStartV13.CumulantMajorant ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowTensorSlots
open scoped ContDiff InnerProduct NNReal
noncomputable section

theorem actual_velocity_prefactors {B K s : ℕ} (hB : 90≤B) (hK : 16≤K)
    (hdy : K=2^s) (hCut : B^2≤K) :
    let p := s*B
    let L := (Precision.bits B K s:ℝ)
    let q := Precision.q B K
    1≤q⁻¹ ∧ velocityScale p q L≤33*(q⁻¹)^7 ∧ rowBound p q≤896*(q⁻¹)^5 := by
  intro p L q
  obtain ⟨_,hq,_,hL,_,hs,_⟩ := scheduled_row_inputs hB hK hdy hCut
  let M := (↑(2^p:ℕ):ℝ)
  have hL₀ : 0≤L := by linarith
  have hM₁ : 1≤M := by
    change (1:ℝ)≤(↑(2^p:ℕ):ℝ)
    exact_mod_cast (Nat.one_le_pow p 2 (by decide))
  have hLM : L≤M := by
    calc
      L = L^1 := (pow_one _).symm
      _ ≤ L^6 := pow_le_pow_right₀ (by linarith : 1≤L) (by decide)
      _ = (L^3)^2 := by rw [← pow_mul]
      _ ≤ (Real.sqrt M)^2 := pow_le_pow_left₀ (by positivity) hs _
      _ = M := Real.sq_sqrt (by linarith)
  have hnq : (Precision.n B K:ℝ) ≤ q⁻¹ := by
    change (Precision.n B K:ℝ) ≤ (((Precision.n B K:ℝ)^K)⁻¹)⁻¹
    rw [inv_inv]
    have hn : 1≤Precision.n B K := by
      unfold Precision.n Precision.M₀
      exact Nat.one_le_pow 4 _ (Nat.one_le_pow B K (by omega))
    simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ)≤Precision.n B K by exact_mod_cast hn)
      (show 1≤K by omega)
  have hPow : M^4=(Precision.n B K:ℝ) := by
    have e : (2^p:ℕ)^4=Precision.n B K := by unfold p Precision.n; rw [Precision.M₀_dyadic hdy]
    unfold M
    exact_mod_cast e
  have hM4 : M^4≤q⁻¹ := by rw [hPow]; exact hnq
  have hMqi : M≤q⁻¹ := (show M≤M^4 by
    simpa only [pow_one] using pow_le_pow_right₀ hM₁ (by decide : 1≤4)).trans hM4
  have hi : 1≤q⁻¹ := hM₁.trans hMqi
  have hCard : (Fintype.card (Cube p):ℝ)≤8*q⁻¹ := by
    have hh : (Fintype.card (Cube p):ℝ)≤8*M^4 := by
      unfold M
      exact_mod_cast card_cube_le p
    exact hh.trans (mul_le_mul_of_nonneg_left hM4 (by norm_num))
  have hA : 16*L*M^4≤16*(q⁻¹)^7 := by
    calc
      _ ≤ 16*q⁻¹*q⁻¹ := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hLM.trans hMqi) (by norm_num))
          hM4 (by positivity) (by positivity)
      _ = 16*(q⁻¹)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hi (by decide : 2≤7)) (by norm_num)
  have hZ : 8*L^2*M/q^4≤8*(q⁻¹)^7 := by
    rw [div_eq_mul_inv,← inv_pow]
    calc
      _ ≤ 8*(q⁻¹)^2*q⁻¹*(q⁻¹)^4 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL₀ (hLM.trans hMqi) 2)
            (by norm_num)) hMqi (by positivity) (by positivity)) (by positivity)
      _ = _ := by ring

  refine ⟨hi,?_,?_⟩
  · change 9+16*L*M^4+8*L^2*M/q^4≤_
    linarith only [hA,hZ,one_le_pow₀ (n:=7) hi]
  · unfold rowBound
    rw [div_eq_mul_inv,← inv_pow]
    exact (mul_le_mul_of_nonneg_right hCard (by positivity : 0≤112*(q⁻¹)^4)).trans_eq (by ring)

theorem literal_scale_cancel {r q : ℝ} (hr : 0<r) (hq : 0<q) (hqi : 1≤q⁻¹)
    {n : ℕ} (hn : 0<n) (hn3 : n≤3) :
    (16*r)^n*(r*(q^2/2))/(r*(q^2/2))^n≤16384*r*(q⁻¹)^4 := by
  have h4 := one_le_pow₀ (n:=4) hqi
  have h24 := pow_le_pow_right₀ hqi (by decide : 2≤4)
  interval_cases n
  · rw [show (16*r)^1*(r*(q^2/2))/(r*(q^2/2))^1=16*r by field_simp]
    nlinarith only [mul_le_mul_of_nonneg_left h4 hr.le,hr.le]
  · rw [show (16*r)^2*(r*(q^2/2))/(r*(q^2/2))^2=512*r*(q⁻¹)^2 by field_simp; ring]
    nlinarith only [mul_le_mul_of_nonneg_left h24 hr.le, mul_nonneg hr.le (sq_nonneg (q⁻¹))]
  · exact (show (16*r)^3*(r*(q^2/2))/(r*(q^2/2))^3=16384*r*(q⁻¹)^4 by field_simp; ring).le

variable {r : ℝ}
theorem scheduled_marked_velocity_first_three {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (terminal : Bool) (x : V (Fin d)) {u : ℝ} (hu : u∈Icc (0:ℝ) 1)
    (Z : VisitLocalAugmentedReadoutJets.Joint (Fin d)) (out : Option Bool) {n : ℕ} (hn : 0<n) (hn3 : n≤3) :
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let L := (Precision.bits B K s:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let R := physicalClockRadius p q L r
    let Y := physicalClockRows terminal F hr hr1 x u
    let H := fun w => ∑ j : Cube p, smoothHessian μ (R (.inl j)) (Y Z (.inl j))
      (WithLp.toLp 2 w) (WithLp.toLp 2 w)
    (∀ b,ContDiff ℝ ω (fun v => localVelocity terminal F hr hr1 x u v b)) ∧
    (1000000000*(q⁻¹)^16*(a*r)) ∈ budgetSet
      (fun b=>padTensor (rowEmbedding out n)
        (mixedCoeff (jet (fun v=>localVelocity terminal F hr hr1 x u v b) Z n)))
      (fun _ w=>Real.sqrt (blockReference (fun w=>H w/a) w)) := by
  intro p a q L F μ R Y H
  obtain ⟨hS,hBudget⟩ := scheduled_raw_clock_velocity_jets hB hK hdy hCut hk hr hr1 hU hsc hLip
    x₀ hmode terminal x hu Z out hn
  obtain ⟨hi,hV,hRow⟩ := actual_velocity_prefactors hB hK hdy hCut
  have hq := F.q_pos
  have ha : 0<a := Precision.a_pos (by omega)
  let W := velocityScale p q L
  let b := q⁻¹
  let σ := r*(q^2/2)
  have hs := literal_scale_cancel hr hq hi hn hn3
  have hV0 : 0≤W := by unfold W velocityScale; positivity
  have hrow0 : 0≤rowBound p q := by unfold rowBound; positivity
  have hcalc : W*(a*rowBound p q*(16*r)^n*σ/σ^n)≤1000000000*b^16*(a*r) := by
    calc
      _ = (W*(a*rowBound p q))*((16*r)^n*(r*(q^2/2))/(r*(q^2/2))^n) := by unfold σ; ring
      _ ≤ ((33*b^7)*(a*(896*b^5)))*(16384*r*b^4) := by
        exact mul_le_mul (mul_le_mul hV (mul_le_mul_of_nonneg_left hRow ha.le)
          (mul_nonneg ha.le hrow0) (by positivity)) hs (by positivity) (by positivity)
      _ = 484442112*b^16*(a*r) := by ring
      _ ≤ _ := by gcongr; norm_num
  exact ⟨hS,budgetSet_mono (fun _ _=>Real.sqrt_nonneg _) hBudget hcalc⟩
end
end ColdStartV13.VisitClockMarkPolynomial
#print axioms ColdStartV13.VisitClockMarkPolynomial.actual_velocity_prefactors
#print axioms ColdStartV13.VisitClockMarkPolynomial.scheduled_marked_velocity_first_three
