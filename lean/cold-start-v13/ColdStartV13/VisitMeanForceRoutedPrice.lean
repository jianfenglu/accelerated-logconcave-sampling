import ColdStartV13.VisitMeanForceTraceRestriction
import ColdStartV13.VisitStackRoutedSmall
import ColdStartV13.VisitStackFlatRows
import ColdStartV13.VisitStackWholeNativeDerivative

/-! Dimension-free spatial routing from the true chronological
array derivative to the physical leaf center. -/
namespace ColdStartV13.VisitMeanForceRoutedPrice
open Set Finset
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitMeanForceTraceRestriction
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramLinearRoutes
open ColdStartV13.VisitStackArrayScale ColdStartV13.VisitStackRoutedSmall
open ColdStartV13.VisitStackFlatRows ColdStartV13.VisitStackWholeNativeDerivative
noncomputable section
variable {p h n d:ℕ}
local notation "X"=>V (Fin d)

theorem traceCoeff_le (i:Root p) (e:Fin (Total p (h+1)+1)→ℝ) {B:ℝ}
    (hB:∀j,‖e j‖≤B) (l:List (Clock p)) (hl:l.length≤h):
    ‖traceCoeff i e l hl‖≤B:=by
  induction l with
  | nil => exact hB 0
  | cons j l ih =>
    have hs:l.length<h:=by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    change ‖(traceCoeff i e l hs.le,(e (noiseAt i l hs),e (activeAt i l hs)))‖≤B
    simp only [Prod.norm_def,max_le_iff]
    exact ⟨ih hs.le,hB _,hB _⟩

theorem traceCoeff_two (i:Root p) (e:Fin (Total p (h+1)+1)→ℝ)
    (hB:mass e≤4) (l:List (Clock p)) (hl:l.length≤h):
    ‖traceCoeff i e l hl‖≤2:=by
  apply traceCoeff_le i e _ l hl
  intro j
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [Real.norm_eq_abs,sq_abs]
  exact (Finset.single_le_sum (f:=fun i=>(e i)^2)
    (fun _ _=>sq_nonneg _) (Finset.mem_univ j)).trans (hB.trans_eq (by norm_num))

theorem center_forward (R:Radii n) (P:Program X n) (u:Array X n):
    Center P (0,u)=Center (scaled R P) (0,forward R u):=by
  rw [center_eq,center_eq,pack_forward,(center_and_chart_conjugate R P).1]

theorem route_norm (R:Radii n) (P:Program X n)
    (hR:unitRadii R) (hP:weightsOk (scaled R P)) (u:Array X n):
    ‖Center P (0,u)‖≤(2+2*(n:ℝ))*‖flatten (d:=d) u‖:=by
  rw [center_forward R P]
  have hU:=center_bound (scaled R P) hP (0:X) (forward R u)
  simp only [norm_zero,max_eq_right (norm_nonneg (forward R u))] at hU
  apply hU.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hL:=((forward R).le_opNorm u).trans
    ((mul_le_mul_of_nonneg_right (forward_norm_le R hR) (norm_nonneg u)).trans_eq (one_mul _))
  exact hL.trans (flatten_norm_bounds u).1

def leafPrice (q:ℝ) (n:ℕ):ℝ:=4*(2+2*(n:ℝ))^2*firstC q 1 n

theorem square_price (q a:ℝ) (ha:0≤a) (R:Radii n) (P:Program X n)
    (hR:unitRadii R) (hP:weightsOk (scaled R P))
    (u:Array X n) (w:Array ℝ n) (hw:‖w‖≤2)
    {H:ℝ} (hH:0≤H) (hW:‖flatten (d:=d) u‖^2≤firstC q a n*‖w‖^2*H):
    ‖Center P (0,u)‖^2≤leafPrice q n*a*H:=by
  have hFn:0≤firstC q a n:=by unfold firstC; positivity
  have hws:‖w‖^2≤4:=by
    simpa only [show (2:ℝ)^2=4 from by norm_num] using
      ((sq_le_sq₀ (norm_nonneg w) (by norm_num : (0:ℝ)≤2)).mpr hw)
  have h₁:= (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (route_norm R P hR hP u)
  rw [mul_pow] at h₁
  calc
    _ ≤ (2+2*(n:ℝ))^2*‖flatten (d:=d) u‖^2:=h₁
    _ ≤ (2+2*(n:ℝ))^2*(firstC q a n*‖w‖^2*H):=
      mul_le_mul_of_nonneg_left hW (sq_nonneg _)
    _ ≤ (2+2*(n:ℝ))^2*(firstC q a n*4*H):=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hws hFn) hH) (sq_nonneg _)
    _ = _:=by unfold leafPrice firstC; ring

end
end ColdStartV13.VisitMeanForceRoutedPrice
#print axioms ColdStartV13.VisitMeanForceRoutedPrice.traceCoeff_two
#print axioms ColdStartV13.VisitMeanForceRoutedPrice.square_price
