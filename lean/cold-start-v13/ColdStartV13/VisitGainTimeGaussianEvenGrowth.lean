import ColdStartV13.HeatMixedJets

/-! All normalized even residual moments on a closed positive Gaussian
variance window. The constant depends only on a common lower ball mass,
so the same estimate applies to the genuine precision-varying heated
phase. No assertion of an exponential posterior tail is needed. -/
namespace ColdStartV13.VisitGainTimeGaussianEvenGrowth
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.HeatEquation (normalizer weight)
open ColdStartV13.HeatTail (ballMass normalizer_lower_on_window)
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem kernel (u : ℝ) (hu : 0<u) (n : ℕ) (y x : E) :
    weight u y x*(‖x-y‖^2)^n≤(2*u)^n*(n.factorial:ℝ) := by
  let b := ‖x-y‖^2
  let q := b/(2*u)
  have hq : 0≤q := div_nonneg (sq_nonneg _) (by positivity)
  have hFact : 0<(n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h := (div_le_iff₀ hFact).mp (Real.pow_div_factorial_le_exp q hq n)
  have h' : Real.exp (-q)*q^n≤(n.factorial:ℝ) := by
    calc
      Real.exp (-q)*q^n ≤ Real.exp (-q)*(Real.exp q*(n.factorial:ℝ)) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos (-q)).le
      _ = (n.factorial:ℝ) := by
        rw [←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  have hEq : (2*u)*q=b := mul_div_cancel₀ b (mul_ne_zero (by norm_num) hu.ne')
  unfold weight
  rw [neg_div]
  change Real.exp (-q)*b^n≤_
  rw [←hEq,mul_pow,show Real.exp (-q)*((2*u)^n*q^n)=(2*u)^n*(Real.exp (-q)*q^n) by ring]
  exact mul_le_mul_of_nonneg_left h' (by positivity)

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem split (n : ℕ) {a b u r : ℝ} (ha : 0<a) (hau : a≤u) (hub : u≤b) (y x : E) :
    weight u y x*(‖x-y‖^2)^n≤
      weight u y x*((2*b/a)*r^2)^n+(4*b)^n*(n.factorial:ℝ)*Real.exp (-(r^2)/(2*a)) := by
  have hu := ha.trans_le hau
  have hb := hu.trans_le hub
  by_cases h : ‖x-y‖^2 ≤ (2*b/a)*r^2
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h n)
      (Real.exp_pos _).le).trans (le_add_of_nonneg_right (by positivity))
  have hd : r^2/(2*a)≤‖x-y‖^2/(4*b) := by
    apply (le_div_iff₀ (by positivity : (0:ℝ)<4*b)).mpr
    convert (le_of_not_ge h) using 1
    field_simp [ha.ne']
    ring
  have hdu : ‖x-y‖^2/(4*b)≤‖x-y‖^2/(4*u) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hub (by positivity))
  have hw : weight (2*u) y x≤Real.exp (-(r^2)/(2*a)) := by
    unfold weight
    apply Real.exp_le_exp.mpr
    simp only [neg_div]
    apply neg_le_neg
    convert hd.trans hdu using 1
    ring
  have he : weight u y x=weight (2*u) y x*weight (2*u) y x := by
    unfold weight
    rw [←Real.exp_add]
    congr 1
    field_simp [hu.ne']
    ring
  have hV : weight (2*u) y x*(‖x-y‖^2)^n≤(4*b)^n*(n.factorial:ℝ) := by
    have hK := kernel (2*u) (by positivity) n y x
    have ha' : 2*(2*u)≤4*b := by linarith only [hub]
    exact hK.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) ha' _) (by positivity))
  calc
    _ = weight (2*u) y x*(weight (2*u) y x*(‖x-y‖^2)^n) := by rw [he,mul_assoc]
    _ ≤ Real.exp (-(r^2)/(2*a))*((4*b)^n*(n.factorial:ℝ)) :=
      mul_le_mul hw hV (by unfold weight; positivity) (Real.exp_pos _).le
    _ = (4*b)^n*(n.factorial:ℝ)*Real.exp (-(r^2)/(2*a)) := mul_comm _ _
    _ ≤ _ := le_add_of_nonneg_left (by unfold weight; positivity)

omit [NormedSpace ℝ E] in
theorem normalized (n : ℕ) (p : Measure E) [IsProbabilityMeasure p]
    {a b u R m : ℝ} (ha : 0<a) (hau : a≤u) (hub : u≤b)
    (hR : 0≤R) (hm : 0<m) (hM : m≤ballMass p R) (y : E) :
    (∫ x,weight u y x*(‖x-y‖^2)^n ∂p)/normalizer p u y≤
      ((2*b/a)*(‖y‖+R)^2)^n+((4*b)^n*(n.factorial:ℝ))/m := by
  have hu := ha.trans_le hau
  have hb := hu.trans_le hub
  let K := ((2*b/a)*(‖y‖+R)^2)^n
  let L := (4*b)^n*(n.factorial:ℝ)
  let c := Real.exp (-((‖y‖+R)^2)/(2*a))
  have hc : 0<c := Real.exp_pos _
  have hL : 0≤L := by dsimp [L]; positivity
  have hZ := (mul_le_mul_of_nonneg_right hM hc.le).trans (normalizer_lower_on_window p ha hau hR y)
  have hz : 0<normalizer p u y := (mul_pos hm hc).trans_le hZ
  have hW : Continuous (weight u y) := by unfold weight; fun_prop
  have hWI : Integrable (weight u y) p := by
    apply Integrable.of_bound hW.measurable.aestronglyMeasurable 1
    apply ae_of_all
    intro x
    unfold weight
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hI : Integrable (fun x:E=>weight u y x*(‖x-y‖^2)^n) p := by
    have hC : Continuous (fun x:E=>weight u y x*(‖x-y‖^2)^n) := by unfold weight; fun_prop
    apply Integrable.of_bound hC.measurable.aestronglyMeasurable ((2*u)^n*(n.factorial:ℝ))
    apply ae_of_all
    intro x
    have hw : 0≤weight u y x := Real.exp_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg hw (pow_nonneg (sq_nonneg _) _))]
    exact kernel u hu n y x
  have hh := integral_mono hI ((hWI.mul_const K).add (integrable_const (L*c)))
    (split (r:=‖y‖+R) n ha hau hub y)
  simp only [Pi.add_apply] at hh
  rw [integral_add (hWI.mul_const K) (integrable_const (L*c)),integral_mul_const,
    integral_const,probReal_univ,one_smul] at hh
  have hLC : L*c≤(L/m)*normalizer p u y := by
    have hp := mul_le_mul_of_nonneg_left hZ (div_nonneg hL hm.le)
    convert hp using 1
    field_simp [hm.ne']
  apply (div_le_iff₀ hz).2
  have hf := hh.trans (add_le_add le_rfl hLC)
  change (∫ x,weight u y x*(‖x-y‖^2)^n ∂p) ≤ normalizer p u y*K+(L/m)*normalizer p u y at hf
  rw [add_mul,mul_comm K (normalizer p u y)]
  exact hf

#print axioms kernel
#print axioms normalized
end
end ColdStartV13.VisitGainTimeGaussianEvenGrowth
