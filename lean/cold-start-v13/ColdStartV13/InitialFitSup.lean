import ColdStartV13.VisitCoefficients
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open private ColdStartV13.QuadratureFitTransfer.poly_to_modes from ColdStartV13.QuadratureFitTransfer
open private ColdStartV13.QuadratureFitTransfer.norm_le_of_dual
  ColdStartV13.QuadratureFitTransfer.dual_apply_abs_le
  ColdStartV13.QuadratureFitTransfer.sampleEnergy_le from ColdStartV13.QuadratureFitTransfer
open private ColdStartV13.VisitCoefficients.continuous_gram from ColdStartV13.VisitCoefficients

/-! Sharp in degree initial-fit inverse inequality without a Markov
black box: cosine orthogonality plus a short angular endpoint split. -/
namespace ColdStartV13.InitialFitSup
open Finset Real Set MeasureTheory Polynomial
open ColdStartV13.Quadrature ColdStartV13.QuadratureFit ColdStartV13.QuadratureFitTransfer
open ColdStartV13.QuadratureTail ColdStartV13.QuadratureExact
noncomputable section

theorem polynomial_L2_to_sup {M : ℕ} (hM : 0<M) {P : ℝ[X]} (hP : P∈degreeLT ℝ M)
    {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    |P.eval x|≤4*(M:ℝ)*Real.sqrt (∫ t in (0:ℝ)..1, (P.eval t)^2) := by
  obtain ⟨cs,hcs⟩ := ColdStartV13.QuadratureFitTransfer.poly_to_modes P M hP
  let m := (M:ℝ)
  have hm : 0<m := by dsimp [m]; exact_mod_cast hM
  have hm1 : 1≤m := by dsimp [m]; exact_mod_cast (Nat.succ_le_of_lt hM)
  have hπ := Real.pi_pos
  let s := fun t => P.eval (shiftedNode t)
  have hs : Continuous s := P.continuous.comp continuous_shiftedNode
  have hsMode (t : ℝ) : s t=∑ j ∈ range M, cs j*Real.cos ((j:ℝ)*t) := by
    have hmode (j : ℕ) : mode j (shiftedNode t)=Real.cos ((j:ℝ)*t) := by
      unfold mode shiftedNode
      rw [show 1-2*((1-Real.cos t)/2)=Real.cos t by ring,Chebyshev.T_real_cos]
      norm_cast
    change P.eval (shiftedNode t)=_
    rw [hcs]
    simp only [hmode,smul_eq_mul,mul_comm]
  let C := ∑ j ∈ range M, (cs j)^2
  let I := ∫ t in (0:ℝ)..Real.pi, (s t)^2
  have hC : 0≤C := sum_nonneg fun _ _ => sq_nonneg _
  have hI : (Real.pi/2)*C≤I := by
    have hGram := ColdStartV13.VisitCoefficients.continuous_gram (M-1) cs
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hM)] at hGram
    change _≤∫ t in (0:ℝ)..Real.pi, (s t)^2
    simp_rw [hsMode]
    rw [hGram,mul_sum]
    refine sum_le_sum fun j _ => ?_
    by_cases hj : j=0
    · rw [ite_eq_left hj,mul_comm (Real.pi/2)]
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg (cs j))
    · rw [ite_eq_right hj,mul_comm]
  obtain ⟨x₀,hx₀,hmax⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_isMaxOn
    ⟨0,by simp⟩ P.continuous.abs.continuousOn
  let S := |P.eval x₀|
  have hS : 0≤S := abs_nonneg _
  have hsmall (t : ℝ) : (s t)^2≤S^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hmax (shiftedNode_mem t)) 2
  have hCS := sum_mul_sq_le_sq_mul_sq (range M) (fun j => mode j x₀) cs
  have hmodes : (∑ j ∈ range M, (mode j x₀)^2)≤m := by
    calc
      _ ≤ ∑ _j ∈ range M, (1:ℝ) := by
        refine sum_le_sum fun j _ => ?_
        rw [← sq_abs (mode j x₀)]
        exact (pow_le_pow_left₀ (abs_nonneg _) (abs_mode_le_one j hx₀) 2).trans_eq (by norm_num)
      _ = _ := by simp [m]
  have hS2 : S^2≤m*C := by
    rw [show S^2=(P.eval x₀)^2 from sq_abs _,hcs]
    simp only [smul_eq_mul]
    exact hCS.trans (mul_le_mul_of_nonneg_right hmodes hC)
  let a := Real.pi/(8*m)
  let b := Real.pi-a
  have ha : 0<a := by dsimp [a]; positivity
  have ha₂ : a≤Real.pi/2 := by
    apply (div_le_iff₀ (by positivity : 0<8*m)).mpr
    nlinarith
  have hab : a≤b := by dsimp [b]; linarith
  have hb : b≤Real.pi := by dsimp [b]; linarith
  have hSin (t : ℝ) (ht : t∈Icc a b) : 1/(4*m)≤Real.sin t := by
    have he : (2/Real.pi)*a=1/(4*m) := by dsimp [a]; field_simp [hπ.ne',hm.ne']; ring
    rw [← he]
    by_cases htπ : t≤Real.pi/2
    · exact (mul_le_mul_of_nonneg_left ht.1 (by positivity)).trans
        (Real.mul_le_sin (ha.le.trans ht.1) htπ)
    · have ha' : a≤Real.pi-t := by linarith [ht.2]
      rw [← Real.sin_pi_sub]
      exact (mul_le_mul_of_nonneg_left ha' (by positivity)).trans
        (Real.mul_le_sin (ha.le.trans ha') (by linarith))
  let g := fun t => (Real.sin t/2)*(s t)^2
  have hg : Continuous g := (Real.continuous_sin.div_const 2).mul (hs.pow 2)
  let J := ∫ t in (0:ℝ)..1, (P.eval t)^2
  have hJ : 0≤J := intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => sq_nonneg _)
  have hj : (∫ t in (0:ℝ)..Real.pi,g t)=J := by
    simpa only [J,g,s,Function.comp_apply,Pi.pow_apply,smul_eq_mul,shiftedNode,Real.cos_zero,Real.cos_pi,
      sub_self,zero_div,sub_neg_eq_add,show (1:ℝ)+1=2 by norm_num,div_self (by norm_num : (2:ℝ)≠0)]
      using intervalIntegral.integral_deriv_smul_comp
        (a:=0) (b:=Real.pi) (fun t _ => shiftedNode_hasDerivAt t)
        (Real.continuous_sin.div_const 2).continuousOn (P.continuous.pow 2)
  have hsMid : (∫ t in a..b, (s t)^2)≤8*m*J := by
    have htPt (t : ℝ) (ht : t∈Icc a b) : (s t)^2≤(8*m)*g t := by
      have hSin' := (div_le_iff₀ (show 0<4*m by positivity)).mp (hSin t ht)
      have heq : (8*m)*g t=((Real.sin t)*(4*m))*(s t)^2 := by dsimp [g]; ring
      rw [heq]
      exact le_mul_of_one_le_left (sq_nonneg _) hSin'
    have hi := intervalIntegral.integral_mono_on (μ:=volume) hab
      ((hs.pow 2).intervalIntegrable _ _) ((hg.const_mul (8*m)).intervalIntegrable _ _) htPt
    change _≤∫ t in a..b,(8*m)*g t at hi
    rw [intervalIntegral.integral_const_mul] at hi
    apply hi.trans
    rw [← hj]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply intervalIntegral.integral_mono_interval ha.le hab hb _ (hg.intervalIntegrable _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2)
      (by norm_num)) (sq_nonneg _)
  have hsEdge (l r : ℝ) (hlr : l≤r) : (∫ t in l..r,(s t)^2)≤(r-l)*S^2 := by
    have he := intervalIntegral.integral_mono_on (μ:=volume) hlr
      ((hs.pow 2).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      (fun t _ => hsmall t)
    simpa only [Pi.pow_apply,intervalIntegral.integral_const,smul_eq_mul] using he
  have hiSplit := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    ((hs.pow 2).intervalIntegrable 0 a) ((hs.pow 2).intervalIntegrable a b)
  have hiSplit' := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    ((hs.pow 2).intervalIntegrable 0 b) ((hs.pow 2).intervalIntegrable b Real.pi)
  simp only [Pi.pow_apply] at hiSplit hiSplit'
  have hIUp : I≤2*a*S^2+8*m*J := by
    dsimp [I]
    rw [← hiSplit',← hiSplit]
    linarith [hsEdge 0 a ha.le,hsEdge b Real.pi hb,hsMid,show Real.pi-b=a by dsimp [b]; ring]
  have hScale : (Real.pi/(2*m))*S^2≤I := by
    apply le_trans _ hI
    have hc := mul_le_mul_of_nonneg_left hS2 (show 0≤Real.pi/(2*m) by positivity)
    have he : Real.pi/(2*m)*(m*C)=Real.pi/2*C := by field_simp [hm.ne']
    simpa only [he] using hc
  have ha' : 2*a=Real.pi/(4*m) := by dsimp [a]; ring
  rw [ha'] at hIUp
  have hUnit : (Real.pi/(4*m))*S^2≤8*m*J := by
    have hh := hScale.trans hIUp
    rw [show Real.pi/(2*m)*S^2=2*(Real.pi/(4*m)*S^2) by ring] at hh
    linarith only [hh]
  have hMul := mul_le_mul_of_nonneg_left hUnit (show 0≤4*m by positivity)
  have heq : 4*m*(Real.pi/(4*m)*S^2)=Real.pi*S^2 := by field_simp [hm.ne']
  rw [heq] at hMul
  have hsSq : S^2≤(4*m*Real.sqrt J)^2 := by
    rw [mul_pow,Real.sq_sqrt hJ]
    have hπ2 : (2:ℝ)≤Real.pi := by
      have h := Real.sin_lt Real.pi_div_two_pos
      rw [Real.sin_pi_div_two] at h
      linarith
    nlinarith only [hMul,mul_le_mul_of_nonneg_right hπ2 (sq_nonneg S)]
  exact (hmax hx).trans ((sq_le_sq₀ hS (by positivity)).mp hsSq)

/-- Dimension-free sharp O(M) sup bound for the actual Fejér
least-squares fit on any real normed target. -/
theorem fitFunction_sup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n M : ℕ} (hM : 2≤M) (horder : order n=M^2) (h : Grid n→E)
    {H x : ℝ} (hH : 0≤H) (hh : ∀ i, ‖h i‖≤H) (hx : x∈Icc (0:ℝ) 1) :
    ‖fitFunction n M h x‖≤4*(M:ℝ)*H := by
  apply ColdStartV13.QuadratureFitTransfer.norm_le_of_dual
  intro l hl
  rw [map_fitFunction hM horder]
  let data : Grid n→ℝ := fun i => l (h i)
  have hData (i : Grid n) : |data i|≤H :=
    (ColdStartV13.QuadratureFitTransfer.dual_apply_abs_le hl (h i)).trans (hh i)
  have hL2 := (weightedFit_L2_stability data hM horder).trans
    (ColdStartV13.QuadratureFitTransfer.sampleEnergy_le data hH hData)
  have hSup := polynomial_L2_to_sup (by omega : 0<M) (weightedFit_mem n M data) hx
  exact hSup.trans (mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_sqrt hL2).trans_eq (Real.sqrt_sq hH)) (by positivity))

end
end ColdStartV13.InitialFitSup

#print axioms ColdStartV13.InitialFitSup.polynomial_L2_to_sup
#print axioms ColdStartV13.InitialFitSup.fitFunction_sup
