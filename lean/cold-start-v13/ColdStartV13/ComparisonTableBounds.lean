import ColdStartV13.ComparisonTableTree
import ColdStartV13.VisitValidity

/-! # Row contraction for the actual frozen comparison grids

One can use a deliberately crude cardinality times row-coordinate
bound. The manuscript's a=q^A absorbs this comfortably; no sharp
dimension-free constant is required for the tail argument. -/
namespace ColdStartV13.ComparisonTableBounds
open Set Finset Real
open ColdStartV13.ComparisonTableTree
open ColdStartV13.Precision ColdStartV13.VisitScales ColdStartV13.VisitShift
open ColdStartV13.VisitValidity ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients
open ColdStartV13.Quadrature ColdStartV13.QuadratureError
open ColdStartV13.VisitController ColdStartV13.InitialRow
open scoped BigOperators

noncomputable section

theorem abs_coordinate_le_row {ι : Type*} [Fintype ι] (a : ι → ℝ) (i : ι) :
    |a i| ≤ normRow a := by
  apply (sq_le_sq₀ (abs_nonneg _) (normRow_nn _)).mp
  rw [sq_abs,normRow_sq]
  exact Finset.single_le_sum (f:=fun j => (a j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem rootMatrix_entry_bound {p : ℕ} (hp : 1 ≤ p) (i j : Clock p) :
    |rootMatrix p i j| ≤ 1 := by
  let M := 2^p
  have hM : 2 ≤ M := by simpa only [M,pow_one] using Nat.pow_le_pow_right (by decide : 0<2) hp
  have ho : order (gridN p) = M^2 := order_gridN p hp
  have hv := node_mem_unitInterval ((2^p)^2) i
  unfold rootMatrix
  rw [rootCoeff_exact hp]
  exact (abs_coordinate_le_row _ _).trans ((coeff_bound hM ho hv.1 hv.2).trans (by
    apply (div_le_one (by positivity)).mpr
    have h : (2:ℝ) ≤ M := by exact_mod_cast hM
    linarith))

theorem localMatrix_entry_bound {p : ℕ} {q L r : ℝ} (hq : 0 < q) (hQ : q^2 ≤ 1/2)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hL : 2 ≤ L) (hα : (↑(2^p:ℕ):ℝ)*alpha p (q^2) ≤ L)
    (hM : L^3 ≤ √(↑(2^p:ℕ):ℝ)) (i j : Cube p) :
    |localMatrix p q L r i j| ≤ 112/q^4 := by
  unfold localMatrix
  refine (abs_coordinate_le_row _ _).trans ((coefficient_bound hr.le hr₁ le_rfl
    (sq_pos_of_pos hq) hQ hL hα hM i).trans ?_)
  have hq4 : 0 < q^4 := by positivity
  rw [← pow_mul, show 2*2=4 by norm_num]
  apply (div_le_div_iff₀ (show 0 < q^4*L by positivity) hq4).mpr
  have h : 112*(r*(1/2))*q^4 ≤ 112*L*q^4 :=
    mul_le_mul_of_nonneg_right (by linarith) hq4.le
  convert h using 1
  ring

def rowBound (p : ℕ) (q : ℝ) : ℝ := (Fintype.card (Cube p):ℝ)*(112/q^4)

theorem rootMatrix_row_bound {p : ℕ} (hp : 1 ≤ p) {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (i : Clock p) : ∑ j, |rootMatrix p i j| ≤ rowBound p q := by
  have hcard : Fintype.card (Clock p) ≤ Fintype.card (Cube p) := by
    simp only [Clock,Cube,Axis,Fintype.card_prod,Fintype.card_fin]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have h : 1 ≤ 112/q^4 := (le_div_iff₀ (by positivity)).mpr (by
    linarith [pow_le_one₀ (n:=4) hq.le hq₁])
  calc
    _ ≤ ∑ _ : Clock p, (1:ℝ) := Finset.sum_le_sum (fun j _ => rootMatrix_entry_bound hp i j)
    _ = (Fintype.card (Clock p) : ℝ) := by simp
    _ ≤ (Fintype.card (Cube p) : ℝ) := by exact_mod_cast hcard
    _ ≤ _ := by unfold rowBound; simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (Fintype.card (Cube p):ℝ)))

theorem localMatrix_row_bound {p : ℕ} {q L r : ℝ} (hq : 0 < q) (hQ : q^2 ≤ 1/2)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hL : 2 ≤ L) (hα : (↑(2^p:ℕ):ℝ)*alpha p (q^2) ≤ L)
    (hM : L^3 ≤ √(↑(2^p:ℕ):ℝ)) (i : Cube p) :
    ∑ j, |localMatrix p q L r i j| ≤ rowBound p q := by
  refine (Finset.sum_le_sum fun j _ => localMatrix_entry_bound hq hQ hr hr₁ hL hα hM i j).trans_eq ?_
  unfold rowBound
  simp

theorem card_cube_le (p : ℕ) : Fintype.card (Cube p) ≤ 8*(2^p : ℕ)^4 := by
  let M := (2^p : ℕ)
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by unfold M; positivity)
  have hM2 : 1 ≤ M^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  have h₀ : M^2+1 ≤ 2*M^2 := by nlinarith
  have h₁ : M+1 ≤ 2*M := by omega
  simp only [Cube,Clock,Axis,Fintype.card_prod,Fintype.card_fin]
  change (M^2+1)*((M+1)*(M+1)) ≤ _
  exact (Nat.mul_le_mul h₀ (Nat.mul_le_mul h₁ h₁)).trans_eq (by unfold M; ring)

theorem scheduled_row_inputs {A K s : ℕ} (hA : 90 ≤ A) (hK : 16 ≤ K)
    (hdy : K = 2^s) (hCut : A^2 ≤ K) :
    let p := s*A
    let L := (bits A K s:ℝ)
    let q := Precision.q A K
    1 ≤ p ∧ 0 < q ∧ q ≤ 1/2 ∧ 2 ≤ L ∧
      (↑(2^p:ℕ):ℝ)*alpha p (q^2) ≤ L ∧ L^3 ≤ √(↑(2^p:ℕ):ℝ) ∧
      a A K * rowBound p q < 1 := by
  intro p L q
  have hp : 1 ≤ p := Nat.mul_pos (by have := exponent_ge_four hK hdy; omega) (by omega)
  have hM : K ≤ M₀ A K := Nat.le_self_pow (by omega) _
  have hn : 2 ≤ Precision.n A K := (show 2 ≤ K by omega).trans
    (hM.trans (Nat.le_self_pow (by decide) _))
  obtain ⟨hq,hQ,_⟩ := schedule_q (show 1 ≤ K by omega) hn
  have hq' : 0 < q := hq
  have hQ' : q ≤ 1/2 := hQ
  have hL : 2 ≤ L := by
    have h : 2 ≤ bits A K s := (show 2 ≤ K^2 by nlinarith).trans (Nat.le_mul_of_pos_right _ hp)
    dsimp [L]
    exact_mod_cast h
  have hLS : L^3 ≤ √(↑(2^p:ℕ):ℝ) := by
    have hb : L ≤ (K:ℝ)^3 := by
      dsimp [L]
      exact_mod_cast bits_le hK hdy hCut
    have hM1 : (↑(2^p:ℕ):ℝ) = (M₀ A K : ℝ) := by unfold p; rw [M₀_dyadic hdy]
    rw [hM1]
    apply le_sqrt_of_sq_le
    calc
      (L^3)^2 = L^(3*2) := (pow_mul _ _ _).symm
      _ ≤ ((K:ℝ)^3)^(3*2) := pow_le_pow_left₀ (show 0 ≤ L by linarith) hb _
      _ = (K:ℝ)^(3*(3*2)) := (pow_mul _ _ _).symm
      _ ≤ _ := by
        unfold M₀
        push_cast
        exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ K by omega)) (by omega)
  have hα : (↑(2^p:ℕ):ℝ)*alpha p (q^2) ≤ L := by
    apply alpha_budget (l:=bits A K s)
    rw [← ε₀_dyadic hK hdy]
    have hk25 : 5 ≤ K/4 := by
      have h : 90^2 ≤ K := (Nat.pow_le_pow_left hA 2).trans hCut
      omega
    have hin : 1-endpoint (q^2) ≥ q^4/2 := by
      have hsq : 0 ≤ 1-q^4 := by linarith [pow_le_one₀ (n:=4) hq'.le (by linarith)]
      have he : Real.sqrt (1-q^4)^2 = 1-q^4 := Real.sq_sqrt hsq
      have hc := sq_nonneg (1-Real.sqrt (1-q^4))
      unfold endpoint
      rw [← pow_mul,show 2*2=4 by norm_num]
      linarith only [hc,he]
    change q^(K/4) ≤ _
    refine (pow_le_pow_of_le_one hq'.le (by linarith) hk25).trans ?_
    apply le_trans _ hin
    rw [show (5:ℕ)=4+1 by decide,pow_succ]
    exact (mul_le_mul_of_nonneg_left hQ' (by positivity)).trans_eq (by ring)
  have hcard : (Fintype.card (Cube p):ℝ) ≤ 8*(Precision.n A K:ℝ) := by
    have h := card_cube_le p
    have hh : (2^p:ℕ)^4 = Precision.n A K := by unfold Precision.n p; rw [M₀_dyadic hdy]
    rw [hh] at h
    exact_mod_cast h
  have hnq : (Precision.n A K:ℝ) ≤ q⁻¹ := by
    change (Precision.n A K:ℝ) ≤ (((Precision.n A K : ℝ)^K)⁻¹)⁻¹
    rw [inv_inv]
    have hh : (1:ℝ) ≤ Precision.n A K := by exact_mod_cast (show 1 ≤ Precision.n A K by omega)
    simpa only [pow_one] using pow_le_pow_right₀ hh (show 1 ≤ K by omega)
  refine ⟨hp,hq',hQ',hL,hα,hLS,?_⟩
  calc
    _ ≤ q^A*((8*q⁻¹)*(112/q^4)) := by
      change q^A * ((Fintype.card (Cube p):ℝ)*(112/q^4)) ≤ _
      gcongr
      exact hcard.trans (mul_le_mul_of_nonneg_left hnq (by norm_num))
    _ = 896*q^(A-5) := by
      nth_rewrite 1 [show A = A-5+5 by omega]
      rw [pow_add]
      field_simp
      ring
    _ ≤ 896*(1/2:ℝ)^10 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (pow_le_pow_of_le_one hq'.le (by linarith) (show 10 ≤ A-5 by omega)).trans
        (pow_le_pow_left₀ hq'.le hQ' _)
    _ < 1 := by norm_num

def scheduledFrame {A K s : ℕ} {E : Type*} [NormedAddCommGroup E]
    (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K = 2^s) (hCut : A^2 ≤ K)
    (f : ℝ → E → E)
    (hf : ∀ {r}, 0 < r → r ≤ 1 → LipschitzWith (⟨a A K,(a_pos (by omega)).le⟩:NNReal) (f r)) :
    Frame (s*A) (Precision.q A K) (bits A K s) E := by
  obtain ⟨hp,hq,hQ,hL,hα,hM,hcon⟩ := scheduled_row_inputs hA hK hdy hCut
  let q := Precision.q A K
  let L := (bits A K s : ℝ)
  let pr : NNReal := ⟨rowBound (s*A) q,by unfold rowBound q; positivity⟩
  have hQ2 : q^2 ≤ 1/2 := by
    have hp := pow_le_pow_left₀ hq.le hQ 2
    linarith
  let lip : NNReal := ⟨a A K,(a_pos (by omega)).le⟩
  have hc : lip*pr < 1 := by
    apply NNReal.coe_lt_coe.mp
    rw [NNReal.coe_mul,NNReal.coe_one]
    change a A K * rowBound (s*A) (Precision.q A K) < 1
    exact hcon
  exact {
    force := f
    lip := lip
    rootBound := pr
    localBound := pr
    q_pos := hq
    q_ceil := hQ2
    L_floor := hL
    force_lip := hf
    root_row := rootMatrix_row_bound hp hq (by linarith)
    local_row := fun _ hr hr₁ => localMatrix_row_bound hq hQ2 hr hr₁ hL hα hM
    root_contract := hc
    local_contract := hc
  }

end
end ColdStartV13.ComparisonTableBounds
