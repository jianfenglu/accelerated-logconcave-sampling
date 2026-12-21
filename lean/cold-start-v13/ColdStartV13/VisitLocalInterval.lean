import ColdStartV13.VisitFittedLocal

/-! Interval substitution and the independent initial scalar slice
of the actual local observation tensor. -/
namespace ColdStartV13.VisitLocalInterval
open Finset Function
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients ColdStartV13.VisitFittedLocal
open ColdStartV13.VisitClockCancellation ColdStartV13.Quadrature ColdStartV13.ImplicitRowMap
open scoped BigOperators NNReal
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem grade_interval_substitution [CompleteSpace V] (p : ℕ) (R v : ℝ)
    (F : ℝ→V) (hF : Continuous F) :
    (∫ w in (0:ℝ)..v, gradeWeight p R w • F (time p R w)) =
      ∫ t in (0:ℝ)..time p R v, F t := by
  simpa only [Function.comp_apply,time_zero] using
    intervalIntegral.integral_deriv_smul_comp
      (a:=0) (b:=v) (fun w _ => grade_deriv p R w)
      (grade_cont p R).continuousOn hF

private theorem integ_zero (n : ℕ) (w : ℝ→ℝ) (i : Index n) :
    integ n w 0 i=0 := by
  simp [integ,readRow,datumWeight,moments]

private theorem zdRow_zero (p : ℕ) (R : ℝ) : zdRow p R 0=0 := by
  funext j
  change integ ((2^p)^2) _ 0 j.1 * _ * _=0
  rw [integ_zero,zero_mul,zero_mul]

private theorem gRow_zero (p : ℕ) : gRow p 0=0 := by
  funext j
  change integ ((2^p)^2) _ 0 j.1 * _ * _ -
    integ ((2^p)^2) _ 0 j.1 * _ * _=0
  simp only [integ_zero,zero_mul,sub_self]

/-- The genuine zero-gain path starts exactly at the input Gaussian
pair. This holds for any force table, before using its row equation. -/
theorem fitted_zero_gain_initial (p : ℕ) (r δ R L : ℝ) (W G : V) (Q : Cube p→V) :
    (fittedC p r δ R L W Q 0+r • rowEval (dRow p R 0 1 (1/2)) Q,
      fittedG p δ G Q 0)=(W,G) := by
  simp [fittedC,fittedG,zdRow_zero,gRow_zero,rowEval]

def midAxis (p : ℕ) : Axis p :=
  ⟨2^p/2, Nat.lt_succ_of_le (Nat.div_le_self _ _)⟩

def initialRayIndex (p : ℕ) (i : Axis p) : Cube p := (0,i,midAxis p)

/-- Exactly the restriction of the source signed row to u=0 and z=1/2.
Only values of Q on that same scalar slice can contribute. -/
theorem initial_ray_coefficient {p : ℕ} (hp : 1≤p) (r δ R L : ℝ)
    (i : Axis p) (j : Cube p) :
    coefficient p r δ R L (initialRayIndex p i) j =
      if j.1=0 ∧ j.2.2=midAxis p then
        (r*time p R (node (2^p) i)) *
          (-(r * integ (2^p) (gradeWeight p R) (node (2^p) i) j.2.1))
      else 0 := by
  have hu : node ((2^p)^2) ((0 : Clock p):ℕ)=0 := by simp [node,angle]
  have hz : node (2^p) (midAxis p)=1/2 := mid_node hp
  have ht : tAt p R (initialRayIndex p i) = time p R (node (2^p) i) := rfl
  have ha : θAt p R L (initialRayIndex p i)=0 := by
    change tilt R L (node (2^p) (midAxis p))=0
    rw [hz]
    simp [tilt]
  unfold coefficient
  change ((r*tAt p R (initialRayIndex p i)) •
    thetaW p r δ R L (node ((2^p)^2) ((0 : Clock p):ℕ)) (node (2^p) i)
      (node (2^p) (midAxis p)) +
    (r*θAt p R L (initialRayIndex p i)) •
      thetaG p r δ R L (node ((2^p)^2) ((0 : Clock p):ℕ)) (node (2^p) (midAxis p))) j = _
  rw [hu,hz,ht,ha]
  simp only [mul_zero,zero_smul,add_zero,thetaW,zdRow_zero,smul_zero,sub_zero,sub_self,
    zero_sub,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
  change _ * (r * -((value ((2^p)^2) 0 j.1) *
    integ (2^p) (gradeWeight p R) (node (2^p) i) j.2.1 *
      value (2^p) (1/2) j.2.2)) = _
  conv_lhs => rw [← hu,← hz]
  rw [value_at_node (by positivity : 0<((2^p)^2:ℕ)),
    value_at_node (by positivity : 0<(2^p:ℕ))]
  by_cases a : j.1=0 <;> by_cases b : j.2.2=midAxis p <;> simp [a,b]

/-- The actual finite row at time zero and angle one half is a closed
scalar-index equation with no G input and no off-slice force. -/
theorem initial_ray_closed [CompleteSpace V] {p : ℕ} (hp : 1≤p) (r δ R L : ℝ)
    (x W G : V) (f : ℝ→V→V) {a m : NNReal}
    (hF : ∀ j : Cube p, LipschitzWith a (f (r*scale p R L j)))
    (hrow : ∀ i : Cube p, (∑ j, |coefficient p r δ R L i j|)≤(m:ℝ))
    (hsmall : a*m<1) (i : Axis p) :
    let T := coefficient p r δ R L
    let force := fun j => f (r*scale p R L j)
    let rhs := fun i : Cube p => x+(r*tAt p R i) • W+(r*θAt p R L i) • G
    let Y := solve T force hF hrow hsmall rhs
    let k := initialRayIndex p i
    Y k=x+(r*tAt p R k) • W+
      ∑ j : Axis p, ((r*tAt p R k) *
          (-(r * integ (2^p) (gradeWeight p R) (node (2^p) i) j))) •
        force (initialRayIndex p j) (Y (initialRayIndex p j)) := by
  classical
  intro T force rhs Y k
  have ha : θAt p R L k=0 := by
    change tilt R L (node (2^p) (midAxis p))=0
    rw [show node (2^p) (midAxis p)=1/2 from mid_node hp]
    simp [tilt]
  have h := congrFun (solve_eq T force hF hrow hsmall rhs) k
  change Y k=x+(r*tAt p R k) • W+(r*θAt p R L k) • G+
    ∑ j : Cube p, coefficient p r δ R L (initialRayIndex p i) j • force j (Y j) at h
  rw [ha] at h
  simp only [mul_zero,zero_smul,add_zero,initial_ray_coefficient hp,ite_smul,zero_smul] at h
  simp only [Fintype.sum_prod_type,ite_and,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    Finset.sum_ite_irrel,Finset.sum_const_zero] at h
  simpa [initialRayIndex,k,tAt] using h

end
end ColdStartV13.VisitLocalInterval

#print axioms ColdStartV13.VisitLocalInterval.grade_interval_substitution
#print axioms ColdStartV13.VisitLocalInterval.fitted_zero_gain_initial
#print axioms ColdStartV13.VisitLocalInterval.initial_ray_closed
