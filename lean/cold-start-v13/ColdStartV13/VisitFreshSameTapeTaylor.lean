import ColdStartV13.VisitFreshAnchoredInterpolation
namespace ColdStartV13.VisitFreshSameTapeTaylor
open MeasureTheory ProbabilityTheory Real
open ColdStartV13.VisitFreshGaussianShift ColdStartV13.VisitFreshAnchoredInterpolation
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
private local instance {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] :
    NormedAddCommGroup (F→L[ℝ]G) := ContinuousLinearMap.toNormedAddCommGroup
private local instance {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] :
    NormedSpace ℝ (F→L[ℝ]G) := ContinuousLinearMap.toNormedSpace

private local instance : NormedAddCommGroup ((E×E)→L[ℝ]ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ ((E×E)→L[ℝ]ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup ((E×E)→L[ℝ]((E×E)→L[ℝ]ℝ)) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ ((E×E)→L[ℝ]((E×E)→L[ℝ]ℝ)) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup ((E×(E×E))→L[ℝ]ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ ((E×(E×E))→L[ℝ]ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup ((E×(E×E))→L[ℝ]((E×(E×E))→L[ℝ]ℝ)) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ ((E×(E×E))→L[ℝ]((E×(E×E))→L[ℝ]ℝ)) := ContinuousLinearMap.toNormedSpace

def logBudget {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] (γ : Measure F) (C cost s : ℝ) :=
  (s^2+(1+s)*(C*sqrt (3*(1+4*(∫ a : F, ‖a‖^2 ∂γ)+cost))*sqrt cost))/s
def fourthBudget {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] (γ : Measure F) (C b : ℝ) :=
  sqrt b * sqrt ((b+C*(∫ a : F,(1+‖a‖)^2 ∂γ)+C)^7 * ∫ a : F,(1+‖a‖)^14 ∂γ)

section Core
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
theorem uniform_fourth (γ : Measure F) [IsGaussian γ] (θ : F ≃ᵐ F)
    {L : NNReal} (hinv : LipschitzWith L θ.symm) (T : F→F) (hT : Measurable T)
    (j : F→ℝ) (hj : Differentiable ℝ j) {C : ℝ} (hC : 0≤C)
    (hgrad : ∀ a, ‖fderiv ℝ j a‖≤C*(1+‖a‖))
    (hσ : (γ.map T).map θ.symm = γ.withDensity (fun a => ENNReal.ofReal (exp (-j a))))
    (hfit : MemLp (fun a=>T a-θ a) 2 γ) {s cost : ℝ} (hs : 0<s)
    (hcost : (L:ℝ)^2*(∫ a, ‖T a-θ a‖^2 ∂γ) ≤ cost) :
    Integrable (fun a=>j a^4) γ ∧
      (∫ a, j a^4 ∂γ) ≤ fourthBudget γ C (logBudget γ C cost s) := by
  let c := (L:ℝ)^2*(∫ a, ‖T a-θ a‖^2 ∂γ)
  have hc : 0≤c := mul_nonneg (sq_nonneg _) (integral_nonneg fun _=>sq_nonneg _)
  have hm : 0≤∫ a : F, ‖a‖^2 ∂γ := integral_nonneg fun _=>sq_nonneg _
  have hB : logBudget γ C c s ≤ logBudget γ C cost s := by
    unfold logBudget
    gcongr
  have h := fresh_same_tape γ θ hinv T hT j hj hC hgrad hσ hfit hs
  have hL : (∫ a, |j a| ∂γ) ≤ logBudget γ C cost s := h.1.trans hB
  exact anchored_fourth γ j hj hC hgrad hL
end Core


/-- The scalar fresh Taylor estimate charges just the actual physical same-tape
fit cost, numerical derivative growth, and explicit unshifted Gaussian moments. -/
theorem scalar_same_tape_taylor (θ : E→E ≃ᵐ E) {L : NNReal} (hinv : ∀ x,LipschitzWith L (θ x).symm)
    (T : E→E→E) (hT : ∀ x,Measurable (T x))
    (j : E×E→ℝ) (hj : Differentiable ℝ j) (hj₂ : Differentiable ℝ (fderiv ℝ j))
    {G H D s t : ℝ} (hG : 0≤G) (hH : 0≤H) (hs : 0<s) (ht : 0<t) (ht1 : t≤1)
    (hgrad : ∀ x a, ‖fderiv ℝ (fun w=>j (x,w)) a‖≤G*(1+‖a‖))
    (hHess : ∀ p, ‖fderiv ℝ (fderiv ℝ j) p‖≤H*(1+‖p.2‖))
    (hσ : ∀ x, ((stdGaussian E).map (T x)).map (θ x).symm =
      (stdGaussian E).withDensity (fun a => ENNReal.ofReal (exp (-j (x,a)))))
    (hfit : ∀ x, MemLp (fun a=>T x a-θ x a) 2 (stdGaussian E))
    (hcost : ∀ x, (L:ℝ)^2*(∫ a, ‖T x a-θ x a‖^2 ∂(stdGaussian E)) ≤ D)
    (x : E) (v : E×E) (hv : ‖v‖≤1) :
    let γ := (stdGaussian E)
    let B := fourthBudget γ G (logBudget γ G D s)
    t^2*(∫ a, (fderiv ℝ j (x,a) v)^2 ∂γ) ≤
      3*(sqrt B + sqrt B*sqrt (exp (‖t • v.2‖^2)) +
        t^4*∫ a : E, (H*(2+‖a‖))^2 ∂γ) := by
  intro γ B
  have hm (y : E) : Differentiable ℝ (fun a : E=>j (y,a)) :=
    hj.comp (show Differentiable ℝ (fun a=>(y,a)) by fun_prop)
  have hm' (y : E) := uniform_fourth γ (θ y) (hinv y) (T y) (hT y) _ (hm y)
    hG (hgrad y) (hσ y) (hfit y) hs (hcost y)
  have h := scalar_joint_energy j hj hj₂ H hH hHess x v hv ht ht1 (fun y=>(hm' y).1)
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (sqrt_le_sqrt (hm' x).2)
    (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (hm' (x+t • v.1)).2) (sqrt_nonneg _))) le_rfl) (by norm_num))
#print axioms scalar_same_tape_taylor

/-- The pair fresh Taylor estimate charges just the actual physical same-tape
fit cost, numerical derivative growth, and explicit unshifted Gaussian moments. -/
theorem pair_same_tape_taylor (θ : E→(E×E) ≃ᵐ (E×E)) {L : NNReal} (hinv : ∀ x,LipschitzWith L (θ x).symm)
    (T : E→(E×E)→(E×E)) (hT : ∀ x,Measurable (T x))
    (j : E×(E×E)→ℝ) (hj : Differentiable ℝ j) (hj₂ : Differentiable ℝ (fderiv ℝ j))
    {G H D s t : ℝ} (hG : 0≤G) (hH : 0≤H) (hs : 0<s) (ht : 0<t) (ht1 : t≤1)
    (hgrad : ∀ x a, ‖fderiv ℝ (fun w=>j (x,w)) a‖≤G*(1+‖a‖))
    (hHess : ∀ p, ‖fderiv ℝ (fderiv ℝ j) p‖≤H*(1+‖p.2‖))
    (hσ : ∀ x, (((stdGaussian E).prod (stdGaussian E)).map (T x)).map (θ x).symm =
      ((stdGaussian E).prod (stdGaussian E)).withDensity (fun a => ENNReal.ofReal (exp (-j (x,a)))))
    (hfit : ∀ x, MemLp (fun a=>T x a-θ x a) 2 ((stdGaussian E).prod (stdGaussian E)))
    (hcost : ∀ x, (L:ℝ)^2*(∫ a, ‖T x a-θ x a‖^2 ∂((stdGaussian E).prod (stdGaussian E))) ≤ D)
    (x : E) (v : E×(E×E)) (hv : ‖v‖≤1) :
    let γ := ((stdGaussian E).prod (stdGaussian E))
    let B := fourthBudget γ G (logBudget γ G D s)
    t^2*(∫ a, (fderiv ℝ j (x,a) v)^2 ∂γ) ≤
      3*(sqrt B + sqrt B*sqrt (exp (‖(t • v.2).1‖^2+‖(t • v.2).2‖^2)) +
        t^4*∫ a : (E×E), (H*(2+‖a‖))^2 ∂γ) := by
  intro γ B
  have hm (y : E) : Differentiable ℝ (fun a : (E×E)=>j (y,a)) :=
    hj.comp (show Differentiable ℝ (fun a=>(y,a)) by fun_prop)
  have hm' (y : E) := uniform_fourth γ (θ y) (hinv y) (T y) (hT y) _ (hm y)
    hG (hgrad y) (hσ y) (hfit y) hs (hcost y)
  have h := pair_joint_energy j hj hj₂ H hH hHess x v hv ht ht1 (fun y=>(hm' y).1)
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (sqrt_le_sqrt (hm' x).2)
    (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (hm' (x+t • v.1)).2) (sqrt_nonneg _))) le_rfl) (by norm_num))
#print axioms pair_same_tape_taylor
#print axioms uniform_fourth
end
end ColdStartV13.VisitFreshSameTapeTaylor

