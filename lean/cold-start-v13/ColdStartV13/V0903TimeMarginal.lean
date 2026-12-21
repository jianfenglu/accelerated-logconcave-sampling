import ColdStartV13.V0903TimeLocalTail
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace ColdStartV13.V0903TimeMarginal
open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- Passing a signed time tangent through the *literal* dropped Gaussian
coordinates. All domination remains on fixed Haar fibres. Positivity,
continuity, Gaussian lower/upper bounds, and the signed KL test envelope
of the retained marginal are obtained simultaneously. -/
theorem actual (μ : Measure Y) (hm : ∀a:ℝ,0<a→Integrable (fun y:Y=>exp (-a*‖y‖^2)) μ)
    (hp : ∀a:ℝ,0<a→0<∫y:Y,exp (-a*‖y‖^2) ∂μ) (F J : ℝ→X×Y→ℝ)
    (D : Set ℝ) (hD : IsOpen D) {L U H a b : ℝ} (hL : 0<L) (hU : 0<U)
    (hH : 0≤H) (ha : 0<a) (hb : 0<b)
    (hc : ∀t∈D,Continuous (F t) ∧ Continuous (J t))
    (hR : ∀t∈D,∀z, HasDerivAt (fun u=>F u z) (J t z) t)
    (hEnv : ∀t∈D,∀z,L*exp (-b*‖z‖^2)≤F t z ∧ F t z≤U*exp (-a*‖z‖^2) ∧
      ‖J t z‖≤H*exp (-a*‖z‖^2)) :
    let f := fun t x=>∫y,F t (x,y) ∂μ
    let j := fun t x=>∫y,J t (x,y) ∂μ
    ∃ L'>0,∃ U'>0,∃ H'≥0,∀t∈D,Continuous (f t) ∧ Continuous (j t) ∧
      ∀x,HasDerivAt (fun u=>f u x) (j t x) t ∧
        L'*exp (-b*‖x‖^2)≤f t x ∧ f t x≤U'*exp (-(a/2)*‖x‖^2) ∧
        ‖j t x‖≤H'*exp (-(a/2)*‖x‖^2) := by
  intro f j
  let G := fun (r:ℝ) (x:Y)=>exp (-r*‖x‖^2)
  let g := fun (r:ℝ)=>∫y,G r y ∂μ
  have hhalf : 0<a/2 := by positivity
  have split (x:X) (y:Y) : exp (-a*‖(x,y)‖^2)≤exp (-(a/2)*‖x‖^2)*G (a/2) y := by
    rw [←exp_add]; apply exp_le_exp.mpr
    have hx := norm_fst_le (x,y)
    have hy := norm_snd_le (x,y)
    nlinarith only [mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hx) ha.le,
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hy) ha.le]
  have low (x:X) (y:Y) : exp (-b*‖x‖^2)*G b y≤exp (-b*‖(x,y)‖^2) := by
    rw [←exp_add,Prod.norm_def]; apply exp_le_exp.mpr
    rcases le_total ‖x‖ ‖y‖ with hx|hx
    · rw [max_eq_right hx];linarith only [mul_nonneg hb.le (sq_nonneg ‖x‖)]
    · rw [max_eq_left hx];linarith only [mul_nonneg hb.le (sq_nonneg ‖y‖)]
  have upper (t : ℝ) (ht : t∈D) (x:X) (y:Y) :
      ‖F t (x,y)‖≤U*exp (-(a/2)*‖x‖^2)*G (a/2) y ∧
      ‖J t (x,y)‖≤H*exp (-(a/2)*‖x‖^2)*G (a/2) y := by
    obtain ⟨l,u,h⟩ := hEnv t ht (x,y)
    rw [norm_of_nonneg ((mul_pos hL (exp_pos _)).le.trans l)]
    simp only [mul_assoc]
    exact ⟨u.trans (mul_le_mul_of_nonneg_left (split x y) hU.le),
      h.trans (mul_le_mul_of_nonneg_left (split x y) hH)⟩
  have base (t) (ht:t∈D) (x:X) (y:Y) :
      ‖F t (x,y)‖≤U*G (a/2) y ∧ ‖J t (x,y)‖≤H*G (a/2) y := by
    have h0 : exp (-(a/2)*‖x‖^2)≤1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
    exact ⟨(upper t ht x y).1.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hU.le h0) (exp_pos _).le),
      (upper t ht x y).2.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hH h0) (exp_pos _).le)⟩
  have hI (t) (ht:t∈D) (x:X) : Integrable (fun y=>F t (x,y)) μ ∧ Integrable (fun y=>J t (x,y)) μ :=
    ⟨((hm _ hhalf).const_mul U).mono' (((hc t ht).1.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (ae_of_all _ fun y=>(base t ht x y).1),((hm _ hhalf).const_mul H).mono'
      (((hc t ht).2.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (ae_of_all _ fun y=>(base t ht x y).2)⟩
  refine ⟨L*g b,mul_pos hL (hp b hb),U*g (a/2),mul_pos hU (hp _ hhalf),H*g (a/2),mul_nonneg hH (hp _ hhalf).le,?_⟩
  intro t ht
  have c (P : X×Y→ℝ) (hP : Continuous P) (V : ℝ) (hV : ∀x y,‖P (x,y)‖≤V*G (a/2) y) :
      Continuous (fun x:X=>∫y,P (x,y) ∂μ) :=
    continuous_of_dominated (μ:=μ) (F:=fun x y=>P (x,y))
      (fun x=>(hP.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun x=>ae_of_all _ (hV x)) ((hm _ hhalf).const_mul V)
      (ae_of_all _ (fun _=>hP.comp (continuous_id.prodMk continuous_const)))
  refine ⟨c _ (hc t ht).1 U (fun x y=>(base t ht x y).1),c _ (hc t ht).2 H (fun x y=>(base t ht x y).2),?_⟩
  intro x
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=fun u y=>F u (x,y))
    (F':=fun u y=>J u (x,y)) (hD.mem_nhds ht)
    (Filter.mem_of_superset (hD.mem_nhds ht) (fun u hu=>(hI u hu x).1.aestronglyMeasurable))
    (hI t ht x).1 (hI t ht x).2.aestronglyMeasurable
    (ae_of_all _ (fun y u hu=>(base u hu x y).2)) ((hm _ hhalf).const_mul H)
    (ae_of_all _ (fun y u hu=>hR u hu (x,y)))).2
  refine ⟨hder,?_,?_,?_⟩
  · change (L*(∫y,G b y ∂μ))*exp (-b*‖x‖^2)≤_
    rw [mul_right_comm,←integral_const_mul]
    apply integral_mono ((hm b hb).const_mul _) (hI t ht x).1
    intro y
    exact (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (low x y) hL.le : L*exp (-b*‖x‖^2)*G b y≤_).trans (hEnv t ht (x,y)).1
  · change _≤(U*(∫y,G (a/2) y ∂μ))*exp (-(a/2)*‖x‖^2)
    rw [mul_right_comm,←integral_const_mul]
    exact integral_mono (hI t ht x).1 ((hm _ hhalf).const_mul _)
      (fun y=>(le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (upper t ht x y).1))
  · change ‖∫y,J t (x,y) ∂μ‖≤(H*(∫y,G (a/2) y ∂μ))*exp (-(a/2)*‖x‖^2)
    rw [mul_right_comm,←integral_const_mul]
    exact (norm_integral_le_integral_norm _).trans (integral_mono (hI t ht x).2.norm
      ((hm _ hhalf).const_mul _) (fun y=>(upper t ht x y).2))

end
end ColdStartV13.V0903TimeMarginal
#print axioms ColdStartV13.V0903TimeMarginal.actual
