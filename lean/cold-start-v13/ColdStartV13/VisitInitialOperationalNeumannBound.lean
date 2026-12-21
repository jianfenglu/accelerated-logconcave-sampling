import ColdStartV13.VisitInitialSignedNeumann
import ColdStartV13.VisitInitialPhysicalCotangent
import ColdStartV13.VisitScaledInitialStack

namespace ColdStartV13.VisitInitialOperationalNeumannBound
open MeasureTheory Set ContinuousLinearMap
open ColdStartV13.VisitInitialSignedNeumann ColdStartV13.VisitInitialPhysicalCotangent
open ColdStartV13.VisitInitialOutputMarkedEnergy ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitScaledInitialStack ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.GibbsCurvature ColdStartV13.GainActualForwardClock ColdStartV13.Precision
open scoped ContDiff BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Op" => (X→L[ℝ]X)

theorem scheduled_displacement_cap {A K s : ℕ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K) :
    2*14680064*(q A K)⁻¹^5*a A K ≤ (1/256:ℝ) := by
  let x := q A K
  obtain ⟨_,hx,hx2,_⟩ := scheduled_row_inputs hA hK hdy hCut
  have h5 : 5≤A := by omega
  have hpow : x⁻¹^5*a A K = x^(A-5) := by
    have hs : x^A=x^(A-5)*x^5 := by rw [←pow_add]; congr 1; omega
    change x⁻¹^5*x^A=x^(A-5)
    rw [hs,inv_pow,mul_left_comm,inv_mul_cancel₀ (pow_ne_zero 5 hx.ne'),mul_one]
  change 2*14680064*x⁻¹^5*a A K≤_
  rw [mul_assoc (2*14680064),hpow]
  calc
    _ ≤ 2*14680064*(1/2:ℝ)^(A-5) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hx2 _) (by norm_num)
    _ ≤ 2*14680064*(1/2:ℝ)^85 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 85≤A-5)) (by norm_num)
    _ ≤ _ := by norm_num

/-- Actual initial DXB and DZB−I are slices of the original rewritten
root displacement, without passing through a local chart or a
different angular measure. -/
theorem actual_blocks_small {A K s : ℕ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : X→ℝ} {κ : ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀x,U x₀≤U x) (t : ℝ) (ht : t∈Icc (0:ℝ) (1/2)) (x z : X) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    ‖fderiv ℝ (B F t x) z-1‖≤(1/256:ℝ) ∧
      ‖fderiv ℝ (fun y=>B F t y z) x‖≤(1/256:ℝ) := by
  intro F
  let m := s*A
  let hm := (scheduled_row_inputs hA hK hdy hCut).1
  let Δ := fun y : X×X=>-(∑ j,primitiveWeight m hm (2*t) j • F.force (rootRadius m j)
      (F.rootSolve y.1 y.2 j))
  have hT : 2*t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hΔ : ContDiff ℝ ω Δ ∧ ‖fderiv ℝ Δ (x,z)‖≤_ :=
    initial_displacement_price hA hK hdy hCut hk hU hSC hLip x₀ hmode (2*t) hT (x,z)
  have hΔ₁ : DifferentiableAt ℝ Δ (x,z) := hΔ.1.differentiable (by simp) _
  have hCap : ‖fderiv ℝ Δ (x,z)‖≤(1/256:ℝ) :=
    hΔ.2.trans (scheduled_displacement_cap hA hK hdy hCut)
  have hB (y : X×X) : B F t y.1 y.2 = y.2+Δ y := by
    rw [←initial_is_b F hm t y.1 y.2]
    change y.2-(∑ j,primitiveWeight m hm (2*t) j • F.force (rootRadius m j)
      (F.rootSolve y.1 y.2 j))=y.2+Δ y
    exact sub_eq_add_neg _ _
  have hZ := (hΔ₁.hasFDerivAt.comp z (hasFDerivAt_prodMk_right (𝕜:=ℝ) x z))
  have hX := (hΔ₁.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜:=ℝ) x z))
  have hInL : ‖inl ℝ X X‖≤1 := by
    apply opNorm_le_bound _ zero_le_one
    intro v
    change ‖(v,(0:X))‖≤1*‖v‖
    simp [Prod.norm_def]
  have hInR : ‖inr ℝ X X‖≤1 := by
    apply opNorm_le_bound _ zero_le_one
    intro v
    change ‖((0:X),v)‖≤1*‖v‖
    simp [Prod.norm_def]
  have hz : ‖(fderiv ℝ Δ (x,z)).comp (inr ℝ X X)‖≤(1/256:ℝ) := by
    refine (opNorm_comp_le _ _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) hInR).trans hCap
  have hx : ‖(fderiv ℝ Δ (x,z)).comp (inl ℝ X X)‖≤(1/256:ℝ) := by
    refine (opNorm_comp_le _ _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) hInL).trans hCap
  constructor
  · rw [show (B F t x)=(fun z=>z+Δ (x,z)) from funext (fun z=>hB (x,z))]
    have h := ((hasFDerivAt_id (𝕜:=ℝ) z).add hZ).fderiv
    change fderiv ℝ (fun z=>z+Δ (x,z)) z=(1:Op)+(fderiv ℝ Δ (x,z)).comp (inr ℝ X X) at h
    rw [h]
    convert hz using 2
    abel
  · rw [show (fun y=>B F t y z)=(fun y=>z+Δ (y,z)) from funext (fun y=>hB (y,z))]
    have h := ((hasFDerivAt_const z x).add hX).fderiv
    change fderiv ℝ (fun y=>z+Δ (y,z)) x=0+(fderiv ℝ Δ (x,z)).comp (inl ℝ X X) at h
    rw [h,zero_add]
    exact hx

/-- Exact operator remainder after the strictly annihilated finite prefix.
The only inverse premise is the genuine fibre inverse identity already
available from the original diffeomorphism. -/
theorem tail (Jinv S D : Op) (N : ℕ) (hN : 0<N)
    (hInv : Jinv*(1+S)=1) (hJ : ‖Jinv‖≤2)
    (hS : ‖S‖≤(1/256:ℝ)) (hD : ‖D‖≤1) :
    ‖Jinv*D-neumannPrefix S D N‖≤2*(1/256:ℝ)^N := by
  rw [prefix_remainder S D Jinv N hInv]
  calc
    _ ≤ ‖Jinv‖*‖(-S)^N*D‖ := norm_mul_le _ _
    _ ≤ ‖Jinv‖*(‖(-S)^N‖*‖D‖) :=
      mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ 2*(((1/256:ℝ)^N)*1) := by
      apply mul_le_mul hJ _ (by positivity) (by norm_num)
      refine mul_le_mul ((norm_pow_le' _ hN).trans ?_) hD (norm_nonneg _) (by positivity)
      rw [norm_neg]
      exact pow_le_pow_left₀ (norm_nonneg _) hS _
    _ = _ := by rw [mul_one]


/-- A two-sided native inverse has inverse norm at most two under the
actual upstream cap. Only the right inverse identity is needed here. -/
theorem inverse_cap (Jinv S : Op) (hRight : (1+S)*Jinv=1) (hS : ‖S‖≤(1/2:ℝ)) :
    ‖Jinv‖≤2 := by
  apply opNorm_le_bound Jinv (by norm_num)
  intro v
  have hf := DFunLike.congr_fun hRight v
  change Jinv v+S (Jinv v)=v at hf
  have he : Jinv v=v + -(S (Jinv v)) := by
    calc
      _ = (Jinv v+S (Jinv v)) + -(S (Jinv v)) := by abel
      _ = _ := by rw [hf]
  have hA : ‖Jinv v‖≤‖v‖+‖S (Jinv v)‖ := by
    calc
      _ = ‖v + -(S (Jinv v))‖ := congrArg norm he
      _ ≤ _ := by simpa only [norm_neg] using norm_add_le v (-(S (Jinv v)))
  have hs' := (S.le_opNorm (Jinv v)).trans
    (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
  linarith

theorem full_tail (Jinv S D : Op) (N : ℕ) (hN : 0<N) (hInv : Jinv*(1+S)=1) (hRight : (1+S)*Jinv=1)
    (hS : ‖S‖≤(1/256:ℝ)) (hD : ‖D‖≤1) :
    ‖Jinv*D-neumannPrefix S D N‖≤2*(1/256:ℝ)^N :=
  tail Jinv S D N hN hInv (inverse_cap Jinv S hRight (hS.trans (by norm_num))) hS hD

#print axioms full_tail
#print axioms scheduled_displacement_cap
#print axioms actual_blocks_small
#print axioms tail
end
end ColdStartV13.VisitInitialOperationalNeumannBound
