import ColdStartV13.LocalZeroGainBlock
import ColdStartV13.InitialBlockCoordinates

/-! Actual scheduled first-derivative smallness and global triangular
coordinates of the zero-gain local clock. -/
open private ColdStartV13.VisitCoefficients.thetaW_bound ColdStartV13.VisitCoefficients.thetaG_bound
  ColdStartV13.VisitCoefficients.sizes_le from ColdStartV13.VisitCoefficients

namespace ColdStartV13.LocalZeroGainCoordinates
open Set Finset
open ColdStartV13.LocalZeroGainBlock ColdStartV13.InitialBlockCoordinates
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitCoefficients ColdStartV13.VisitShift ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonImpulseGrowth
open ColdStartV13.ImplicitRowMap ColdStartV13.Precision
open scoped NNReal ContDiff BigOperators

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p : ℕ} {q L r : ℝ}

theorem correction_lipschitz (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1) (u : ℝ) {B : NNReal}
    (hW : ∑ j, |zeroRowW p q L r u j| ≤ (B:ℝ)) (hG : ∑ j, |zeroRowG p u j| ≤ (B:ℝ)) :
    let k := B*(F.lip*((1-F.lip*F.localBound)⁻¹*3))
    LipschitzWith k (correction F hr hr1 u) := by
  intro k
  let a := F.lip*((1-F.lip*F.localBound)⁻¹*3)
  have h (w : Cube p→ℝ) (hw : ∑ j, |w j| ≤ (B:ℝ)) :
      LipschitzWith k (fun z : E×(E×E) => -(∑ j, w j • actualForce F hr hr1 z j)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm,dist_eq_norm,neg_sub_neg,← Finset.sum_sub_distrib]
    simp_rw [← smul_sub]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ ∑ j : Cube p, |w j| * ((a:ℝ)*‖x-y‖) := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact ((actualForce_lipschitz F hr hr1 j).norm_sub_le y x).trans_eq
          (by rw [norm_sub_rev])
      _ = (∑ j, |w j|)*((a:ℝ)*‖x-y‖) := (Finset.sum_mul _ _ _).symm
      _ ≤ (k:ℝ)*‖x-y‖ := by
        change _ ≤ ((B:ℝ)*(a:ℝ))*‖x-y‖
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hw (by positivity)
  have hpair := (h _ hW).prodMk (h _ hG)
  rw [max_self] at hpair
  exact hpair

theorem zeroRows_l1_le {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) {r : ℝ} (hr : 0<r) (hr1 : r≤1)
    (hq : 0<q) (hR : q^2≤1/2) (hL : 2≤L)
    (hα : (↑(2^p:ℕ):ℝ)*alpha p (q^2) ≤ L)
    (hM : L^3 ≤ √(↑(2^p:ℕ):ℝ)) :
    (∑ j, |zeroRowW p q L r u j|) ≤ rowBound p q ∧
      (∑ j, |zeroRowG p u j|) ≤ rowBound p q := by
  have hL' : 0<L := by linarith
  obtain ⟨s1,s2,s3,_⟩ := ColdStartV13.VisitCoefficients.sizes_le (sq_pos_of_pos hq) hR hL hM
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hmid : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hW := ColdStartV13.VisitCoefficients.thetaW_bound hr.le (by norm_num : (0:ℝ)≤1/2)
    (sq_pos_of_pos hq) hL' hα hu h0 hmid
  have hG := ColdStartV13.VisitCoefficients.thetaG_bound (p:=p) (R:=q^2) (r:=0) (δ:=1/2) (by norm_num)
    (by norm_num) hL' hu hmid
  have hRW : normRow (zeroRowW p q L r u) ≤ 112/q^4 := by
    rw [zeroRowW_eq]
    apply hW.trans
    have h1 : r*(24*L/√(↑(2^p:ℕ):ℝ)) ≤ 24*(1/((q^2)^2*L)) := by
      calc
        _ ≤ 24*(L/√(↑(2^p:ℕ):ℝ)) := by
          calc
            _ ≤ 24*L/√(↑(2^p:ℕ):ℝ) := mul_le_of_le_one_left (by positivity) hr1
            _ = _ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left s1 (by norm_num)
    have h2 : (1/2)/((q^2)^2/L)*(16*L/√(↑(2^p:ℕ):ℝ)) ≤
        8*(1/((q^2)^2*L)) := by
      convert mul_le_mul_of_nonneg_left s2 (show (0:ℝ)≤8 by norm_num) using 1; ring
    apply (add_le_add h1 h2).trans
    rw [show (q^2)^2 = q^4 by ring]
    have h0' : 0<q^4 := by positivity
    have hQL : 1*(q^4) ≤ q^4*L := by
      simpa using (mul_le_mul_of_nonneg_left (show (1:ℝ)≤L by linarith) h0'.le)
    calc
      _ = 32*(1/(q^4*L)) := by ring
      _ ≤ 32*(1/q^4) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact one_div_le_one_div_of_le h0' (by simpa using hQL)
      _ ≤ _ := by rw [mul_one_div]; gcongr; norm_num
  have hRG : normRow (zeroRowG p u) ≤ 112/q^4 := by
    rw [zeroRowG_eq p q L 0 u]
    apply hG.trans
    have h1 := mul_le_mul_of_nonneg_left s3 (show (0:ℝ)≤8 by norm_num)
    have h0' : 0<q^4 := by positivity
    have hQL : q^4 ≤ q^4*L := by
      simpa using (mul_le_mul_of_nonneg_left (show (1:ℝ)≤L by linarith) h0'.le)
    calc
      _ = 8*(1/(↑(2^p:ℕ):ℝ)) := by ring
      _ ≤ _ := h1
      _ = 8*(1/(q^4*L)) := by ring
      _ ≤ 8*(1/q^4) := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le h0' hQL) (by norm_num)
      _ ≤ _ := by rw [mul_one_div]; gcongr; norm_num
  have hsum (w : Cube p→ℝ) (hw : normRow w ≤ 112/q^4) : ∑ j, |w j| ≤ rowBound p q := by
    unfold rowBound
    exact (Finset.sum_le_sum fun j _ => (abs_coordinate_le_row w j).trans hw).trans_eq (by simp)
  exact ⟨hsum _ hRW, hsum _ hRG⟩

set_option maxHeartbeats 900000 in
theorem scheduled_local_residual_constant {A K s : ℕ} (hA : 90≤A) (hK : 16≤K)
    (hdy : K=2^s) (hCut : A^2≤K) :
    a A K*rowBound (s*A) (Precision.q A K) ≤ 1/8 := by
  obtain ⟨hp,hq,hqHalf,_,_,_,_⟩ := scheduled_row_inputs hA hK hdy hCut
  have hcard : (Fintype.card (Cube (s*A)):ℝ) ≤ 8*(Precision.n A K:ℝ) := by
    have h := card_cube_le (s*A)
    have he : (2^(s*A):ℕ)^4 = Precision.n A K := by unfold Precision.n; rw [M₀_dyadic hdy]
    rw [he] at h
    exact_mod_cast h
  have hnq : (Precision.n A K:ℝ) ≤ (Precision.q A K)⁻¹ := by
    change (Precision.n A K:ℝ) ≤ (((Precision.n A K : ℝ)^K)⁻¹)⁻¹
    rw [inv_inv]
    have h1 : (1:ℝ) ≤ Precision.n A K :=
      by exact_mod_cast (show 1 ≤ Precision.n A K by unfold Precision.n M₀; exact Nat.one_le_pow 4 (K^A) (Nat.one_le_pow A K (by omega)))
    simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ K by omega)
  calc
      _ ≤ (Precision.q A K)^A * ((8*(Precision.q A K)⁻¹)*(112/(Precision.q A K)^4)) := by
        change (Precision.q A K)^A * ((Fintype.card (Cube (s*A)):ℝ)*(112/(Precision.q A K)^4)) ≤ _
        gcongr
        exact hcard.trans (mul_le_mul_of_nonneg_left hnq (by norm_num))
      _ = 896*(Precision.q A K)^(A-5) := by
        have hpow : (Precision.q A K)^A = (Precision.q A K)^(A-5)*(Precision.q A K)^5 := by
          rw [← pow_add]
          congr 1
          omega
        rw [hpow]
        field_simp [hq.ne']; ring
      _ ≤ 896*(1/2:ℝ)^13 := by
        exact mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one hq.le (by linarith)
          (show 13 ≤ A-5 by omega)).trans (pow_le_pow_left₀ hq.le hqHalf _)) (by norm_num)
      _ ≤ 1/8 := by norm_num
set_option maxHeartbeats 900000 in
theorem scheduled_zero_small {A K s : ℕ} {E₀ : Type*} [NormedAddCommGroup E₀]
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    (f : ℝ→E₀→E₀)
    (hf : ∀ {r}, 0<r → r≤1 → LipschitzWith (⟨a A K,(a_pos (by omega)).le⟩:NNReal) (f r)) :
    let F := scheduledFrame hA hK hdy hCut f hf
    F.localBound*(F.lip*((1-F.lip*F.localBound)⁻¹*3)) < 1 := by
  intro F
  have hAB := scheduled_local_residual_constant hA hK hdy hCut
  have hBoth : (F.lip:ℝ) = a A K ∧ (F.localBound:ℝ) = rowBound (s*A) (Precision.q A K) := by
    unfold F scheduledFrame
    generalize scheduled_row_inputs hA hK hdy hCut = hData
    rcases hData with ⟨hp,hq,hQ,hL,hα,hM,hcon⟩
    exact ⟨rfl,rfl⟩
  obtain ⟨hLip,hBd⟩ := hBoth
  apply NNReal.coe_lt_coe.mp
  push_cast
  rw [NNReal.coe_sub F.local_contract.le,NNReal.coe_mul,NNReal.coe_one,hLip,hBd]
  have hD : 0<1-a A K*rowBound (s*A) (Precision.q A K) := by linarith
  rw [show rowBound (s*A) (Precision.q A K) * (a A K * ((1-a A K*rowBound (s*A) (Precision.q A K))⁻¹*3)) =
    3*(a A K*rowBound (s*A) (Precision.q A K))/(1-a A K*rowBound (s*A) (Precision.q A K)) by ring]
  apply (div_lt_iff₀ hD).mpr
  linarith

set_option maxHeartbeats 900000 in
omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem scheduled_zero_rows {A K s : ℕ} {r u : ℝ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    (f : ℝ→E→E)
    (hf : ∀ {r}, 0<r → r≤1 → LipschitzWith (⟨a A K,(a_pos (by omega)).le⟩:NNReal) (f r))
    (hr : 0<r) (hr1 : r≤1) (hu : u ∈ Icc (0:ℝ) 1) :
    let F := scheduledFrame hA hK hdy hCut f hf
    (∑ j, |zeroRowW (s*A) (Precision.q A K) (bits A K s) r u j|) ≤ (F.localBound:ℝ) ∧
      (∑ j, |zeroRowG (s*A) u j|) ≤ (F.localBound:ℝ) := by
  intro F
  have hBd : (F.localBound:ℝ) = rowBound (s*A) (Precision.q A K) := by
    unfold F scheduledFrame
    generalize scheduled_row_inputs hA hK hdy hCut = hData
    rcases hData with ⟨hp,hq,hQ,hL,hα,hM,hcon⟩
    rfl
  rw [hBd]
  obtain ⟨hp,hq,hQ,hL,hα,hM,_⟩ := scheduled_row_inputs hA hK hdy hCut
  exact zeroRows_l1_le hu hr hr1 hq F.q_ceil hL hα hM

def jointHomeomorph (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1) (u : ℝ) {k : NNReal}
    (hLip : LipschitzWith k (correction F hr hr1 u)) (hk : k<1) : (E×(E×E)) ≃ₜ (E×(E×E)) :=
  nearIdentityHomeomorph (fun z => ((0:E),correction F hr hr1 u z))
    ((LipschitzWith.const (0:E)).prodMk hLip) (by simpa using hk)

theorem jointHomeomorph_apply (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1) (u : ℝ) {k : NNReal}
    (hLip : LipschitzWith k (correction F hr hr1 u)) (hk : k<1) (z : E×(E×E)) :
    jointHomeomorph F hr hr1 u hLip hk z = (z.1,phi0 F hr hr1 u z) := by
  rw [jointHomeomorph,nearIdentityHomeomorph_apply]
  exact Prod.ext (sub_zero z.1) rfl

def fibreHomeomorph (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1) (u : ℝ) {k : NNReal}
    (hLip : LipschitzWith k (correction F hr hr1 u)) (hk : k<1) (x : E) : (E×E) ≃ₜ (E×E) :=
  nearIdentityHomeomorph (fun z => correction F hr hr1 u (x,z))
    ((hLip.comp ((LipschitzWith.const x).prodMk LipschitzWith.id)).weaken (by simp)) hk

theorem fibreHomeomorph_apply (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1) (u : ℝ) {k : NNReal}
    (hLip : LipschitzWith k (correction F hr hr1 u)) (hk : k<1) (x : E) (z : E×E) :
    fibreHomeomorph F hr hr1 u hLip hk x z = phi0 F hr hr1 u (x,z) := rfl

end
end ColdStartV13.LocalZeroGainCoordinates
