import ColdStartV13.VisitTiltedPositionAdjoint
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The easy mixed term in Appendix B

Cauchy–Schwarz is applied after the common tilted law and window have
been fixed. The position derivative of N^T w has the term N^T D_o u
and a differentiated-N term; the latter is measured exactly by its HS
energy rather than replacing the Hessian contribution by a dimension
factor.
-/

namespace ColdStartV13.VisitEasyMixedTerm

open Finset MeasureTheory Real

noncomputable section

variable {B X Y : Type*} [Fintype B] [MeasurableSpace X] [MeasurableSpace Y]

def sqEnergy (f : B → ℝ) : ℝ := ∑ i, (f i)^2

def pair (f g : B → ℝ) : ℝ := ∑ i, f i*g i

theorem abs_pair_le (f g : B → ℝ) :
    |pair f g| ≤ √(sqEnergy f)*√(sqEnergy g) := by
  unfold pair sqEnergy
  have h₀ : 0 ≤ ∑ i, (f i)^2 := sum_nonneg fun i _ => sq_nonneg _
  have h₁ : 0 ≤ ∑ i, (g i)^2 := sum_nonneg fun i _ => sq_nonneg _
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt h₀,Real.sq_sqrt h₁]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

private theorem measurable_energy (f : X → B → ℝ) (hf : ∀ i, Measurable (fun x => f x i)) :
    Measurable (fun x => sqEnergy (f x)) :=
  Finset.measurable_sum _ fun i _ => (hf i).pow_const 2

private theorem sqrt_energy_memLp (μ : Measure X) (f : X → B → ℝ)
    (hf : ∀ i, Measurable (fun x => f x i))
    (hF : Integrable (fun x => sqEnergy (f x)) μ) :
    MemLp (fun x => √(sqEnergy (f x))) 2 μ := by
  refine (memLp_two_iff_integrable_sq
    ((measurable_energy f hf).sqrt.aestronglyMeasurable)).2 ?_
  have he : (fun x => (√(sqEnergy (f x)))^2) = fun x => sqEnergy (f x) :=
    funext fun x => Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _)
  rwa [he]

theorem integrated_abs_pair_bound (μ : Measure X) (f g : X → B → ℝ)
    (hf : ∀ i, Measurable (fun x => f x i)) (hg : ∀ i, Measurable (fun x => g x i))
    (hF : Integrable (fun x => sqEnergy (f x)) μ)
    (hG : Integrable (fun x => sqEnergy (g x)) μ) :
    Integrable (fun x => pair (f x) (g x)) μ ∧
    (∫ x, |pair (f x) (g x)| ∂μ) ≤
      √(∫ x, sqEnergy (f x) ∂μ)*√(∫ x, sqEnergy (g x) ∂μ) := by
  let U := fun x => √(sqEnergy (f x))
  let V := fun x => √(sqEnergy (g x))
  have hU : MemLp U 2 μ := sqrt_energy_memLp μ f hf hF
  have hV : MemLp V 2 μ := sqrt_energy_memLp μ g hg hG
  have hU₀ (x : X) : 0 ≤ U x := sqrt_nonneg _
  have hV₀ (x : X) : 0 ≤ V x := sqrt_nonneg _
  have hU2 (x : X) : (U x)^2 = sqEnergy (f x) :=
    sq_sqrt (sum_nonneg fun i _ => sq_nonneg _)
  have hV2 (x : X) : (V x)^2 = sqEnergy (g x) :=
    sq_sqrt (sum_nonneg fun i _ => sq_nonneg _)
  have hUV : Integrable (fun x => U x*V x) μ := by
    refine ((hF.add hG).div_const 2).mono'
      (hU.aestronglyMeasurable.mul hV.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hU₀ x) (hV₀ x))]
    change U x*V x ≤ (sqEnergy (f x)+sqEnergy (g x))/2
    rw [← hU2,← hV2]
    nlinarith [sq_nonneg (U x - V x)]
  have hPairM : Measurable (fun x => pair (f x) (g x)) :=
    Finset.measurable_sum _ fun i _ => (hf i).mul (hg i)
  have hPair : Integrable (fun x => pair (f x) (g x)) μ :=
    hUV.mono' hPairM.aestronglyMeasurable (ae_of_all _ fun x => abs_pair_le (f x) (g x))
  refine ⟨hPair,(integral_mono hPair.abs hUV (fun x => abs_pair_le (f x) (g x))).trans ?_⟩
  have hpq : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) hpq (ae_of_all _ hU₀) (ae_of_all _ hV₀)
    (by simpa using hU) (by simpa using hV)
  simpa only [Real.rpow_two,hU2,hV2,← Real.sqrt_eq_rpow] using hh

theorem absolute_conditional_pair_bound (μ : Measure X) [SFinite μ] (ν : Measure Y) [SFinite ν]
    (f g : X × Y → B → ℝ)
    (hf : ∀ i, Measurable (fun z => f z i)) (hg : ∀ i, Measurable (fun z => g z i))
    (hF : Integrable (fun z => sqEnergy (f z)) (μ.prod ν))
    (hG : Integrable (fun z => sqEnergy (g z)) (μ.prod ν)) :
    (∫ x, |∫ y, pair (f (x,y)) (g (x,y)) ∂ν| ∂μ) ≤
      √(∫ z, sqEnergy (f z) ∂μ.prod ν)*√(∫ z, sqEnergy (g z) ∂μ.prod ν) := by
  obtain ⟨hPair,hAvg⟩ := integrated_abs_pair_bound (μ.prod ν) f g hf hg hF hG
  have hleft := hPair.integral_prod_left.abs
  have hright := hPair.abs.integral_prod_left
  refine (integral_mono hleft hright (fun x => abs_integral_le_integral_abs)).trans ?_
  rw [← integral_prod _ hPair.abs]
  exact hAvg

def acted {I K : Type*} [Fintype I] (N : I → K → ℝ) (DU : I → I → ℝ)
    (ai : K × I) : ℝ := ∑ j, N j ai.1*DU j ai.2

def differentiated {I K : Type*} [Fintype I] (DN : I → I → K → ℝ)
    (w : I → ℝ) (ai : K × I) : ℝ := ∑ j, DN ai.2 j ai.1 * w j

theorem acted_energy_le {I K : Type*} [Fintype I] [Fintype K] (N : I → K → ℝ)
    (h : ∀ v : I → ℝ, ∑ a, (∑ j, N j a*v j)^2 ≤ ∑ j, (v j)^2) (DU : I → I → ℝ) :
    sqEnergy (acted N DU) ≤ ∑ i, ∑ j, (DU j i)^2 := by
  unfold sqEnergy acted
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  exact sum_le_sum fun i _ => h (fun j => DU j i)

theorem position_product_rule {E I K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] (e : I → E) (N : E → I → K → ℝ) (w : E → I → ℝ) (x : E)
    (hN : ∀ i a, DifferentiableAt ℝ (fun x => N x i a) x)
    (hw : ∀ j, DifferentiableAt ℝ (fun x => w x j) x)
    (DU : I → I → ℝ) (hcross : ∀ j i, fderiv ℝ (fun x => w x j) x (e i) = DU j i)
    (ai : K × I) :
    fderiv ℝ (fun x => ∑ j, N x j ai.1*w x j) x (e ai.2) =
      acted (N x) DU ai +
        differentiated (fun i j a => fderiv ℝ (fun x => N x j a) x (e i)) (w x) ai := by
  classical
  unfold acted differentiated
  have hsum : fderiv ℝ (fun z => ∑ j, N z j ai.1*w z j) x =
       ∑ j, fderiv ℝ (fun z => N z j ai.1*w z j) x :=
    fderiv_fun_sum (u:=Finset.univ) (fun j _ => (hN j ai.1).mul (hw j))
  rw [hsum]
  simp only [_root_.sum_apply]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  change fderiv ℝ ((fun z => N z j ai.1)*(fun z => w z j)) x (e ai.2) = _
  rw [fderiv_mul (hN j ai.1) (hw j)]
  simp only [add_apply,smul_apply,smul_eq_mul,hcross]
  ring

theorem split_easy_conditional_bound (μ : Measure X) [SFinite μ] (ν : Measure Y) [SFinite ν]
    (F U N : X × Y → B → ℝ)
    (hF : ∀ i, Measurable (fun z => F z i))
    (hU : ∀ i, Measurable (fun z => U z i))
    (hN : ∀ i, Measurable (fun z => N z i))
    (hFi : Integrable (fun z => sqEnergy (F z)) (μ.prod ν))
    (hUi : Integrable (fun z => sqEnergy (U z)) (μ.prod ν))
    (hNi : Integrable (fun z => sqEnergy (N z)) (μ.prod ν)) :
    (∫ x, |∫ y, pair (fun i => U (x,y) i+N (x,y) i) (F (x,y)) ∂ν| ∂μ) ≤
      (√(∫ z, sqEnergy (U z) ∂μ.prod ν)+√(∫ z, sqEnergy (N z) ∂μ.prod ν))*
        √(∫ z, sqEnergy (F z) ∂μ.prod ν) := by
  obtain ⟨hUp,_⟩ := integrated_abs_pair_bound (μ.prod ν) U F hU hF hUi hFi
  obtain ⟨hNp,_⟩ := integrated_abs_pair_bound (μ.prod ν) N F hN hF hNi hFi
  have hE (x : X) : (fun y => pair (fun i => U (x,y) i+N (x,y) i) (F (x,y))) =
      fun y => pair (U (x,y)) (F (x,y))+pair (N (x,y)) (F (x,y)) := by
    funext y
    unfold pair
    simp_rw [add_mul,sum_add_distrib]
  have hL : Integrable (fun x => |∫ y, pair (fun i => U (x,y) i+N (x,y) i) (F (x,y)) ∂ν|) μ := by
    simp_rw [hE]
    exact (hUp.add hNp).integral_prod_left.abs
  have hR : Integrable (fun x => |∫ y, pair (U (x,y)) (F (x,y)) ∂ν|+
      |∫ y, pair (N (x,y)) (F (x,y)) ∂ν|) μ :=
    hUp.integral_prod_left.abs.add hNp.integral_prod_left.abs
  refine (integral_mono_ae hL hR ?_).trans ?_
  · filter_upwards [hUp.prod_right_ae,hNp.prod_right_ae] with x hx hy
    rw [hE,integral_add hx hy]
    exact abs_add_le _ _
  · have hA := integral_add hUp.integral_prod_left.abs hNp.integral_prod_left.abs
    rw [hA,add_mul]
    exact add_le_add (absolute_conditional_pair_bound μ ν U F hU hF hUi hFi)
      (absolute_conditional_pair_bound μ ν N F hN hF hNi hFi)

end
end ColdStartV13.VisitEasyMixedTerm
