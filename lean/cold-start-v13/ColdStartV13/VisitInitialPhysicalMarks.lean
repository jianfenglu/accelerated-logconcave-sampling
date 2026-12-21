import ColdStartV13.VisitInitialMarkedReadWeights
import ColdStartV13.VisitInitialMarkedClock
import ColdStartV13.VisitClockMarkPolynomial
namespace ColdStartV13.VisitInitialPhysicalMarks
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitInitialMarkedClock ColdStartV13.VisitInitialMarkedReadWeights
open ColdStartV13.VisitClockMarkPolynomial ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowTensorSlots
open ColdStartV13.ImplicitRowTensorPadding ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowTaylor
open ColdStartV13.GibbsCurvature ColdStartV13.SmoothGibbsCurvature ColdStartV13.V13PosteriorForce
open ColdStartV13.RegSpaceFiniteRows ColdStartV13.RegSpaceForceIdentity ColdStartV13.ForceMixing
open ColdStartV13.CumulantMajorant
open scoped BigOperators ContDiff
noncomputable section
variable {ι : Type} [Fintype ι] {p : ℕ} {q L : ℝ}
def read (F : Frame p q L (V ι)) (t : ℝ) (b : Bool) (v : Joint ι) : V ι :=
  let X := projectBlock false v
  let Z := projectBlock true v
  let B := fun s=>initialB F (identityReads p (V ι)) (2*s) (X,Z)
  match b with
  | false => B t-Z
  | true => deriv B t

theorem actual (F : Frame p q L (V ι)) (t : ℝ) (b : Bool) (v : Joint ι) :
    read F t b v=Y F (weights p t) v (.inr b) := by
  cases b with
  | false => exact add_sub_cancel_left _ _
  | true => exact (initialB_time_derivative F (projectBlock false v) (projectBlock true v) t).deriv

theorem actual_initial_marked_jets {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (Z : Joint (Fin d)) (out : Bool) {n : ℕ} (hn : 0<n) (hn3 : n≤3) :
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let X := projectBlock false Z
    let V₀ := projectBlock true Z
    let H := fun w=>∑ j : Clock p,smoothHessian μ (rootRadius p j) (F.rootSolve X V₀ j)
      (WithLp.toLp 2 w) (WithLp.toLp 2 w)
    (∀ b,ContDiff ℝ ω (read F t b)) ∧ 14680064*(q⁻¹)^5*a∈budgetSet
      (fun b=>padTensor (rowEmbedding out n) (mixedCoeff (jet (read F t b) Z n)))
      (fun _ w=>Real.sqrt (blockReference (fun w=>H w/a) w)) := by
  intro p a q F μ X V₀ H
  obtain ⟨hp,hq,hq2,_,_,_,_⟩ := scheduled_row_inputs hB hK hdy hCut
  let w := weights p t
  have hw (b : Bool) : ∑ j,|w b j|≤rowBound p q := weights_row hp hq (hq2.trans (by norm_num)) ht b
  obtain ⟨hY,hcap⟩ := scheduled_initial_read_rows_jets hB hK hdy hCut hk hU hsc hLip x₀ hmode w hw Z out hn
  obtain ⟨_,_,hrow⟩ := actual_velocity_prefactors hB hK hdy hCut
  have ha : 0<a := Precision.a_pos (by omega)
  have scale : (16:ℝ)^n*(1/2)/(1/2:ℝ)^n≤16384 := by interval_cases n <;> norm_num
  have hcalc : a*rowBound p q*(16:ℝ)^n*(1/2)/(1/2:ℝ)^n≤14680064*(q⁻¹)^5*a := by
    calc
      _ = (a*rowBound p q)*((16:ℝ)^n*(1/2)/(1/2:ℝ)^n) := by ring
      _ ≤ (a*(896*(q⁻¹)^5))*16384 := mul_le_mul (mul_le_mul_of_nonneg_left hrow ha.le)
        scale (by positivity) (by positivity)
      _ = _ := by ring
  have he (b : Bool) : read F t b=(fun v=>Y F w v (.inr b)) := funext (actual F t b)
  constructor
  · intro b
    rw [he]
    exact contDiff_pi.mp hY (.inr b)
  · simp only [he]
    exact budgetSet_mono (fun _ _=>Real.sqrt_nonneg _) hcap hcalc
end
end ColdStartV13.VisitInitialPhysicalMarks
#print axioms ColdStartV13.VisitInitialPhysicalMarks.actual_initial_marked_jets
