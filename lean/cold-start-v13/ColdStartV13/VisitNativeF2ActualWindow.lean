import ColdStartV13.VisitStackSameFibre
import ColdStartV13.VisitStackDiscreteCurvatureCap
import ColdStartV13.VisitActualPathHessianPrice
import ColdStartV13.VisitActualMatrixAdjoint
import ColdStartV13.VisitScheduledAccuracy

namespace ColdStartV13.VisitNativeF2ActualWindow
open Set MeasureTheory ContinuousLinearMap
open scoped NNReal ContDiff
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitScheduledInverseScore
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackArrayScale
open ColdStartV13.VisitStackMixedScale ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackNativeLeaves ColdStartV13.VisitStackNativeFibreChart
open ColdStartV13.VisitStackArrayRows ColdStartV13.VisitStackPhysicalJetField
open ColdStartV13.VisitStackFlatRows ColdStartV13.VisitStackScalarColumn
open ColdStartV13.VisitPositionFixedStackChart (input)
open ColdStartV13.VisitGramGeometry
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitStackWholeNativeDerivative ColdStartV13.VisitStackScheduleNativeProbe
open ColdStartV13.VisitStackSameFibre ColdStartV13.VisitStackDiscreteCurvatureCap
open ColdStartV13.VisitActualPathHessianPrice ColdStartV13.VisitScheduledAccuracy
noncomputable section
set_option maxHeartbeats 700000
variable {m n d : ℕ}
local notation "X" => Space d
local notation "A" => Array X n
local notation "F" => ArraySpace m d

def HSprice (B K s n : ℕ) : ℝ :=
  4*(secondC (Precision.q B K) (Precision.a B K) n (Fintype.card (Cube (s*B))) *
    ((2+2*(n:ℝ))*(3/2))^2)

def windowPrice (B K s n : ℕ) : ℝ :=
  Precision.a B K+HSprice B K s n*(21*(Precision.q B K)⁻¹^2*Precision.a B K)

theorem precision_upper {B K s : ℕ} (hB : 90≤B) (hK : 16≤K)
    (hdy : K=2^s) (hCut : B^2≤K) {p : ℝ}
    (hP : p≤100*(Precision.bits B K s:ℝ)+16) :
    3*p≤(Precision.q B K)⁻¹^12 := by
  let q := Precision.q B K
  have hq : 0<q := (scheduled_row_inputs hB hK hdy hCut).2.1
  have hq' : q≤1/2 := (scheduled_row_inputs hB hK hdy hCut).2.2.1
  have h2 : 2≤q⁻¹ := by
    have hh := (inv_le_inv₀ (by norm_num : (0:ℝ)<1/2) hq).2 hq'
    norm_num at hh
    exact hh
  have hKd : (K:ℝ)≤q⁻¹ := schedule_depth_le_inverse_q hK (by omega)
  have hL : (Precision.bits B K s:ℝ)≤(K:ℝ)^3 := by
    exact_mod_cast Precision.bits_le hK hdy hCut
  have hb := hL.trans (pow_le_pow_left₀ (by positivity : (0:ℝ)≤K) hKd 3)
  have hp3 : 3*p≤348*q⁻¹^3 := by
    have ht : (1:ℝ)≤q⁻¹^3 := (by norm_num : (1:ℝ)≤2^3).trans
      (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) h2 3)
    linarith only [hP,hb,ht]
  change 3*p≤q⁻¹^12
  calc
    3*p≤348*q⁻¹^3 := hp3
    _ ≤ q⁻¹^9*q⁻¹^3 := mul_le_mul_of_nonneg_right
      ((by norm_num : (348:ℝ)≤2^9).trans (pow_le_pow_left₀ (by norm_num) h2 9)) (by positivity)
    _ = q⁻¹^12 := by rw [←pow_add]

private theorem shifted_hessian (W : X→ℝ) (c x z : X) :
    fderiv ℝ (fderiv ℝ (fun u=>W (u+c))) x z z =
      fderiv ℝ (fderiv ℝ W) (x+c) z z := by
  have h : fderiv ℝ (fun u=>W (u+c))=(fun u=>fderiv ℝ W (u+c)) :=
    funext (fun _=>fderiv_comp_add_right c)
  rw [h,fderiv_comp_add_right]

/-- The precise native fixed-observation Hilbert–Schmidt bill of the
real chronological program. In particular the chronological Hessian is
the realized discrete posterior table, with no assumed cap. -/
theorem fixed_hs {B K s : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s)
    (hCut : B^2≤K) (hn : n≤K) {U : X→ℝ} {κ₀ : ℝ} (hk₀ : 1≤κ₀)
    (hU : ContDiff ℝ 1 U) (hSC : StrongConvexOn Set.univ κ₀⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : X)
    (hMode : ∀ x,U x₀≤U x) (R : Radii n) (P : Program X n) (hs : smooth 3 P)
    (hP : Realized (posteriorFrame hB hK hdy hCut hk₀ hSC hU hLip x₀ hMode)
      (scheduled_row_inputs hB hK hdy hCut).1 R P)
    (hFib : KnownFibres P) (hR : unitRadii R) (hw : weightsOk (scaled R P))
    (hSmall : smallBlocks (rowPrice B K hK) (scaled R P))
    (hMixed : mixedBlocks (rowPrice B K hK) R P)
    (e : X×A≃X×A) (hpos : ∀ y,(e y).1=y.1) (hObs : ∀ y,(e y).2=observedArray P y)
    (x : X) (a' : A) (w : Array ℝ n) (z : X) (hu : ‖w‖≤2) :
    let f := fun y=>liftField P (colArray w z) (y,input e y a')
    hsSq (std (I:=Fin d)) ((flatten (d:=d)).comp ((forward R).comp (fderiv ℝ f x))) ≤
      (HSprice B K s n*(21*(Precision.q B K)⁻¹^2*Precision.a B K))*‖z‖^2 := by
  classical
  intro f
  let a := Precision.a B K
  let q₀ := Precision.q B K
  have ha : 0<a := Precision.a_pos (by omega)
  let Q := 21*q₀⁻¹^2*a
  let D := secondC q₀ a n (Fintype.card (Cube (s*B)))*((2+2*(n:ℝ))*(3/2))^2
  have hD : 0≤D := by
    unfold D secondC firstC
    positivity
  have hQ : 0≤Q := by unfold Q; positivity
  have hW₂ : ‖w‖^2≤4 := by
    have h := (sq_le_sq₀ (norm_nonneg w) (show (0:ℝ)≤2 by norm_num)).mpr hu
    norm_num at h
    exact h
  obtain ⟨c,hc,hce,hci,H,hcObs,hH,hPrice⟩ :=
    shared_prices hB hK hdy hCut hn hk₀ hU hSC hLip x₀ hMode R P hs hP hFib hR hw hSmall hMixed
  have heq := same_native_chart P e c hpos hObs hc hcObs
  subst c
  have hCurv : H (nativeRead R P (x,input e x a')) z≤Q*‖z‖^2 :=
    scheduled_discrete_cap hB hK hdy hCut hn hk₀ ha hU.differentiable_one hSC hLip x₀ hMode
      _ hH _ _
  calc
    _ ≤ D*‖w‖^2 * H (nativeRead R P (x,input e x a')) z :=
      (hPrice (std (I:=Fin d)) x a' w z).2.1
    _ ≤ D*‖w‖^2*(Q*‖z‖^2) :=
      mul_le_mul_of_nonneg_left hCurv (mul_nonneg hD (sq_nonneg _))
    _ ≤ D*4*(Q*‖z‖^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW₂ hD) (mul_nonneg hQ (sq_nonneg _))
    _ = _ := by unfold HSprice D Q q₀ a; ring

/-- The genuine fixed-observation position reference at the affine
retained read, with the manuscript smoothing radius. -/
def sidePotential (U : X→ℝ) (a : ℝ) (dref : Fin m→ℝ) (v : F) (x : X) : ℝ :=
  pathPotential U a dref (x+(lift dref).adjoint v)

theorem side_potential {U : X→ℝ} {a κ : ℝ} (hκ : 1≤κ) (ha : 0<a)
    (dref : Fin m→ℝ) (hdref : (∑ i,(dref i)^2)<1)
    (hU : ContDiff ℝ 1 U) (hSC : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hMode : ∀ x,U x₀≤U x) (v : F) :
    ContDiff ℝ 2 (sidePotential U a dref v) ∧
      ∀ x z, 0≤fderiv ℝ (fderiv ℝ (sidePotential U a dref v)) x z z ∧
        fderiv ℝ (fderiv ℝ (sidePotential U a dref v)) x z z≤a*‖z‖^2 := by
  have h := path_potential_regular hκ ha hdref hU hSC hLip x₀ hMode
  refine ⟨h.1.comp (contDiff_id.add contDiff_const),?_⟩
  intro x z
  unfold sidePotential
  rw [shifted_hessian]
  exact h.2.1 _ _

#print axioms precision_upper
#print axioms side_potential
#print axioms fixed_hs

end
end ColdStartV13.VisitNativeF2ActualWindow
