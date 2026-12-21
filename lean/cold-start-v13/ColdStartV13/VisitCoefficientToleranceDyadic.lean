import ColdStartV13.VisitCoefficientPhysicalDyadic
import ColdStartV13.VisitCoefficientInitialNativeLag
import ColdStartV13.VisitCoefficientLocalNativeLagThreshold
open Set Real MeasureTheory
namespace ColdStartV13.VisitCoefficientToleranceDyadic
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientPhysicalDyadic ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitFreshScoreTolerance ColdStartV13.VisitFreshScoreThreshold
noncomputable section
structure Row where
  d:ℕ
  C:Data d
  i:Root C.p
  h:Prefix C.p C.H
  t:ℝ

def rad (z:Row):ℝ:=radius z.C.q z.i.val (List.ofFn z.h.2)
def δ (z:Row):ℝ:=base z.C
def Poly (n:ℕ) (f:Row→ℝ):Prop:=∃k:ℕ,∀z:Row,|z.t|≤(δ z)^n→|f z|≤(δ z)^k

theorem big (z:Row):2≤δ z:=(list_budget z.C z.i z.h).1
theorem pos (z:Row):0<δ z:=lt_of_lt_of_le (by norm_num) (big z)
theorem one (z:Row):1≤δ z:=(by norm_num: (1:ℝ)≤2).trans (big z)

theorem pconst (n:ℕ) (c:ℝ):Poly n (fun _=>c):=by
  obtain ⟨m,hm⟩:=exists_nat_ge |c|
  refine ⟨m,fun z _=>hm.trans ?_⟩
  have hh:(m:ℝ)≤(2:ℝ)^m:=by exact_mod_cast (Nat.lt_two_pow_self (n:=m)).le
  exact hh.trans (pow_le_pow_left₀ (by norm_num) (big z) _)

theorem padd {n:ℕ} {f g:Row→ℝ} (hf:Poly n f) (hg:Poly n g): Poly n (fun z=>f z+g z):=by
  obtain ⟨a,ha⟩:=hf;obtain ⟨b,hb⟩:=hg
  refine ⟨a+b+1,fun z h=>?_⟩
  have hh:=add_le_add ((ha z h).trans (pow_le_pow_right₀ (one z) (show a≤a+b by omega)))
    ((hb z h).trans (pow_le_pow_right₀ (one z) (show b≤a+b by omega)))
  refine (abs_add_le _ _).trans (hh.trans ?_)
  rw [pow_succ,←two_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (big z) (pow_nonneg (pos z).le _)

theorem pmul {n:ℕ} {f g:Row→ℝ} (hf:Poly n f) (hg:Poly n g): Poly n (fun z=>f z*g z):=by
  obtain ⟨a,ha⟩:=hf;obtain ⟨b,hb⟩:=hg
  refine ⟨a+b,fun z h=>?_⟩
  rw [abs_mul,pow_add];exact mul_le_mul (ha z h) (hb z h) (abs_nonneg _) (pow_nonneg (pos z).le _)

theorem ppow {n:ℕ} {f:Row→ℝ} (a:ℕ) (hf:Poly n f):Poly n (fun z=>f z^a):=by
  obtain ⟨b,hb⟩:=hf;refine ⟨b*a,fun z h=>?_⟩
  rw [abs_pow,pow_mul];exact pow_le_pow_left₀ (abs_nonneg _) (hb z h) _

theorem basic (n:ℕ) :
    Poly n (fun z=>(z.d:ℝ)) ∧ Poly n (fun z=>z.C.q⁻¹) ∧ Poly n (fun z=>(rad z)⁻¹) ∧
    Poly n (fun z=>z.C.a) ∧ Poly n (fun z=>z.t) := by
  refine ⟨⟨1,fun z _=>?_⟩,⟨1,fun z _=>?_⟩,⟨4,fun z _=>?_⟩,⟨0,fun z _=>?_⟩,⟨n,fun z h=>h⟩⟩
  · rw [abs_of_nonneg (Nat.cast_nonneg z.d : 0≤(z.d:ℝ)),pow_one];exact (list_budget z.C z.i z.h).2.1
  · rw [abs_of_nonneg (inv_nonneg.mpr z.C.frame.q_pos.le),pow_one];exact (list_budget z.C z.i z.h).2.2.2.1
  · have hR:0<rad z:=(radius_bounds z.C.frame.q_pos z.C.frame.q_ceil z.i.val (List.ofFn z.h.2)).1
    rw [abs_of_nonneg (inv_nonneg.mpr hR.le)];exact (list_budget z.C z.i z.h).2.2.2.2.1
  · simpa only [abs_of_nonneg z.C.pars.1.le,pow_zero] using z.C.pars.2.1

macro "dyadic_poly" : tactic =>
  `(tactic| repeat' first | assumption | apply pconst | apply padd | apply pmul | apply ppow)

set_option maxHeartbeats 1000000 in
theorem family (n:ℕ):Poly n (fun z=>VisitCoefficientInitialNativeLag.tolerance z.C z.t) ∧
    Poly n (fun z=>VisitCoefficientLocalNativeLagThreshold.τ z.C (rad z) z.t) := by
  obtain ⟨hd,hq,hr,ha,ht⟩:=basic n
  constructor
  · dsimp only [VisitCoefficientInitialNativeLag.tolerance,threshold,level,VisitFreshMomentPrices.price]
    simp only [show ∀z:Row,Module.finrank ℝ (Space z.d)=z.d from fun _=>finrank_euclideanSpace_fin]
    dyadic_poly
  · dsimp only [VisitCoefficientLocalNativeLagThreshold.τ,threshold,level,VisitFreshMomentPrices.price]
    simp only [show ∀z:Row,Module.finrank ℝ (Space z.d)=z.d from fun _=>finrank_euclideanSpace_fin]
    dyadic_poly

theorem absorb {D τ:ℝ} (hD:2≤D) (hτ:0<τ) (k:ℕ) (hk:τ≤D^k) :
    (D⁻¹)^(k*322+2)≤τ⁻¹^322/4 := by
  have hp:0<D:=lt_of_lt_of_le (by norm_num) hD
  have hI:(D^k)⁻¹≤τ⁻¹:=(inv_le_inv₀ (pow_pos hp _) hτ).2 hk
  have h2:D⁻¹^2≤1/4:=by
    have h':D⁻¹≤(2:ℝ)⁻¹:=(inv_le_inv₀ hp (by norm_num)).2 hD
    have h'':=pow_le_pow_left₀ (inv_nonneg.mpr hp.le) h' 2
    norm_num at h'' ⊢
    exact h''
  rw [pow_add,pow_mul,inv_pow]
  calc ((D^k)⁻¹)^322*D⁻¹^2≤(τ⁻¹)^322*(1/4):=mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr (pow_pos hp _).le) hI _) h2 (sq_nonneg _) (pow_nonneg (inv_nonneg.mpr hτ.le) _)
       _=τ⁻¹^322/4:=by ring

theorem tau_pos (z:Row) (ht:0≤z.t):
    0<VisitCoefficientInitialNativeLag.tolerance z.C z.t ∧ 0<VisitCoefficientLocalNativeLagThreshold.τ z.C (rad z) z.t:=by
  have prix(j:ℕ):0≤VisitFreshMomentPrices.price z.d j:=by
    have h:0≤VisitFreshMomentPrices.moment j:=integral_nonneg (fun x:ℝ=>pow_nonneg (abs_nonneg _) _)
    unfold VisitFreshMomentPrices.price;positivity
  have hP:=prix 2;have hQ:=prix 14
  have ha:=z.C.pars.1;have hq:=z.C.frame.q_pos
  have hr:0<rad z:=(radius_bounds z.C.frame.q_pos z.C.frame.q_ceil z.i.val (List.ofFn z.h.2)).1
  constructor
  · dsimp only [VisitCoefficientInitialNativeLag.tolerance,threshold,level];positivity
  · dsimp only [VisitCoefficientLocalNativeLagThreshold.τ,threshold,level];positivity

theorem scheduled (n:ℕ):∃B:ℕ,∀z:Row,0≤z.t→z.t≤(δ z)^n→
    ((δ z)⁻¹)^B≤(VisitCoefficientInitialNativeLag.tolerance z.C z.t)⁻¹^322/4 ∧
    ((δ z)⁻¹)^B≤(VisitCoefficientLocalNativeLagThreshold.τ z.C (rad z) z.t)⁻¹^322/4 := by
  obtain ⟨⟨k,hk⟩,⟨j,hj⟩⟩:=family n
  refine ⟨max k j*322+2,?_⟩;intro z ht hz
  have hT:|z.t|≤(δ z)^n:=by rwa [abs_of_nonneg ht]
  have he:(δ z)⁻¹≤1:=inv_le_one_of_one_le₀ (one z)
  have h0:0≤(δ z)⁻¹:=inv_nonneg.mpr (pos z).le
  obtain ⟨hi,hl⟩:=tau_pos z ht
  constructor
  · exact (pow_le_pow_of_le_one h0 he (by have:=le_max_left k j;omega : k*322+2≤max k j*322+2)).trans (absorb (big z) hi k ((le_abs_self _).trans (hk z hT)))
  · exact (pow_le_pow_of_le_one h0 he (by have:=le_max_right k j;omega : j*322+2≤max k j*322+2)).trans (absorb (big z) hl j ((le_abs_self _).trans (hj z hT)))

end
end ColdStartV13.VisitCoefficientToleranceDyadic
#print axioms ColdStartV13.VisitCoefficientToleranceDyadic.family

#print axioms ColdStartV13.VisitCoefficientToleranceDyadic.scheduled

