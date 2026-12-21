import ColdStartV13.VisitContinuousReadoutGrowth
import ColdStartV13.GainActualForwardClock

/-! Eliminating the observed momentum from the very same collocation equations
gives an explicit inverse: the implicit table uses the rank-one update A+s⊗w. -/
namespace ColdStartV13.VisitRootMomentumInverse
open Set MeasureTheory
open ColdStartV13.ImplicitRowMap ColdStartV13.QuadratureFit ColdStartV13.Quadrature
open ColdStartV13.InitialRow ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.QuadratureError ColdStartV13.QuadratureFitTransfer
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitArrayConditioning
open ColdStartV13.GibbsCurvature ColdStartV13.Precision
open scoped NNReal BigOperators
noncomputable section
set_option maxHeartbeats 450000
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def weightRead (w : I → ℝ) (f : I → E → E) (Y : I → E) := ∑ i, w i • f i (Y i)
def adjusted (A : I → I → ℝ) (s w : I → ℝ) (i j : I) := A i j + s i*w j

omit [CompleteSpace E] in
theorem residual_adjusted (A : I → I → ℝ) (s w : I → ℝ) (f : I → E → E) (Y : I → E) (i : I) :
    residual (adjusted A s w) f Y i =
      residual A f Y i - s i • weightRead w f Y := by
  simp only [ImplicitRowMap.residual,Pi.sub_apply,feedback,adjusted,add_smul,Finset.sum_add_distrib,
    weightRead,Finset.smul_sum,mul_smul]
  abel

def right (s : I → ℝ) (x z : E) (i : I) := x + s i • z

/-- The actual forward and inverse observation at fixed entering x; both
use the *same* nodal forces and both compose to the identity. -/
def momentumEquiv (A : I → I → ℝ) (s w : I → ℝ) (f : I → E → E) {a L : NNReal}
    (hf : ∀ j, LipschitzWith a (f j))
    (hA : ∀ i, ∑ j, |A i j| ≤ (L:ℝ))
    (hB : ∀ i, ∑ j, |adjusted A s w i j| ≤ (L:ℝ)) (hc : a*L<1) (x : E) : E ≃ E where
  toFun z := z - weightRead w f (solve A f hf hA hc (right s x z))
  invFun b := b + weightRead w f (solve (adjusted A s w) f hf hB hc (right s x b))
  left_inv z := by
    let Y := solve A f hf hA hc (right s x z)
    have h : residual A f Y = right s x z := residual_solve _ _ _ _ _ _
    have h' : residual (adjusted A s w) f Y = right s x (z-weightRead w f Y) := by
      funext i
      rw [residual_adjusted,congrFun h i]
      simp [right,smul_sub]
      abel
    change z-weightRead w f Y + weightRead w f (solve _ f hf hB hc (right s x (z-weightRead w f Y))) = z
    rw [← h',solve_residual]
    exact sub_add_cancel _ _
  right_inv b := by
    let Y := solve (adjusted A s w) f hf hB hc (right s x b)
    have h := residual_solve (adjusted A s w) f hf hB hc (right s x b)
    change residual (adjusted A s w) f Y = right s x b at h
    have h' : residual A f Y = right s x (b+weightRead w f Y) := by
      funext i
      have hi := congrFun h i
      rw [residual_adjusted] at hi
      simp only [right,smul_add]
      rw [sub_eq_iff_eq_add.mp hi]
      simp [right,add_assoc]
    change b+weightRead w f Y - weightRead w f (solve A f hf hA hc (right s x (b+weightRead w f Y))) = b
    rw [← h',solve_residual]
    exact add_sub_cancel_right _ _

omit [CompleteSpace E] in
theorem weightRead_contDiff {f : I → E → E} (hf : ∀ j, ContDiff ℝ 2 (f j)) (w : I → ℝ) :
    ContDiff ℝ 2 (weightRead w f) := by
  exact ContDiff.sum fun i _ =>
    ((hf i).comp (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I => E) i).contDiff).const_smul _

theorem momentumEquiv_joint_jets (A : I → I → ℝ) (s w : I → ℝ) (f : I → E → E) {a L : NNReal}
    (hf : ∀ j, LipschitzWith a (f j)) (hsf : ∀ j, ContDiff ℝ 2 (f j))
    (hA : ∀ i, ∑ j, |A i j| ≤ (L:ℝ))
    (hB : ∀ i, ∑ j, |adjusted A s w i j| ≤ (L:ℝ)) (hc : a*L<1) :
    let eqv := momentumEquiv A s w f hf hA hB hc
    ContDiff ℝ 2 (fun y : E×E => eqv y.1 y.2) ∧
    ContDiff ℝ 2 (fun y : E×E => (eqv y.1).symm y.2) := by
  intro eqv
  have hR : ContDiff ℝ 2 (fun y : E×E => right s y.1 y.2) :=
    contDiff_pi.mpr (fun i => contDiff_fst.add (contDiff_snd.const_smul (s i)))
  have hA' := solve_contDiff A f hf hsf (by norm_num) hA hc
  have hB' := solve_contDiff _ f hf hsf (by norm_num) hB hc
  have hw := weightRead_contDiff hsf w
  exact ⟨contDiff_snd.sub (hw.comp (hA'.comp hR)),contDiff_snd.add (hw.comp (hB'.comp hR))⟩

def primitiveWeight (p : ℕ) (hp : 1 ≤ p) (v : ℝ) (j : Clock p) : ℝ :=
  let i : Grid (gridN p) := ⟨j.val, by rw [order_gridN p hp]; exact j.isLt⟩
  (1/2:ℝ) * ∫ x in (0:ℝ)..v, (weightedFit (gridN p) (2^p) (Pi.single i 1)).eval x

theorem rootCoeff_eq_primitive (p : ℕ) (hp : 1 ≤ p) (v : ℝ) (j : Clock p) :
    rootCoeff p v j = -(v/2)*primitiveWeight p hp v j := by
  rw [rootCoeff_exact hp]
  unfold coeff primitiveWeight
  ring

open private sampleEnergy_le from ColdStartV13.QuadratureFitTransfer in
theorem primitiveWeight_bound (p : ℕ) (hp : 1 ≤ p) (v : ℝ)
    (hv : v ∈ Icc (0:ℝ) 1) (j : Clock p) : |primitiveWeight p hp v j| ≤ 1/2 := by
  classical
  let i : Grid (gridN p) := ⟨j.val, by rw [order_gridN p hp]; exact j.isLt⟩
  let e : Grid (gridN p) → ℝ := Pi.single i (1:ℝ)
  have hE : sampleEnergy (gridN p) e ≤ (1:ℝ)^2 :=
    sampleEnergy_le e (by norm_num) (fun k => by by_cases h : k=i <;> simp [e,h])
  have hM : 2 ≤ 2^p := by simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<2) hp
  have hI := weightedFit_primitive_stability e hM (order_gridN p hp) hv.1 hv.2
  have h := hI.trans (Real.sqrt_le_iff.mpr ⟨by norm_num,hE⟩)
  exact (abs_mul _ _).le.trans (by
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    simpa using mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 1/2))

def clockTime (p : ℕ) (i : Clock p) := node ((2^p)^2) i / 2

theorem root_adjusted_row {p : ℕ} (hp : 1 ≤ p) {q : ℝ} (hq : 0<q) (hQ : q≤1)
    (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) (i : Clock p) :
    ∑ j, |adjusted (rootMatrix p) (clockTime p) (primitiveWeight p hp v) i j| ≤ rowBound p q := by
  have hcard : Fintype.card (Clock p) ≤ Fintype.card (Cube p) := by
    simp only [Clock,Cube,Axis,Fintype.card_prod,Fintype.card_fin]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hq' : 2 ≤ 112/q^4 := (le_div_iff₀ (by positivity)).mpr (by
    linarith [pow_le_one₀ (n:=4) hq.le hQ])
  have ht : |clockTime p i| ≤ 1 := by
    have hn := node_mem_unitInterval ((2^p)^2) i
    rw [clockTime,abs_of_nonneg (by linarith [hn.1])]
    linarith [hn.2]
  calc
    _ ≤ ∑ _ : Clock p, (2:ℝ) := by
      refine Finset.sum_le_sum fun j _ => (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have hm := mul_le_mul ht (primitiveWeight_bound p hp v hv j) (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
      linarith [rootMatrix_entry_bound hp i j]
    _ = (Fintype.card (Clock p):ℝ)*2 := by simp
    _ ≤ (Fintype.card (Cube p):ℝ)*2 := by gcongr
    _ ≤ rowBound p q := mul_le_mul_of_nonneg_left hq' (by positivity)

open ColdStartV13.VisitContinuousReadoutGrowth ColdStartV13.VisitFiniteRayEnvelope
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonMomentStep
open ColdStartV13.ComparisonTableTree.Frame ColdStartV13.GainActualForwardClock
open ColdStartV13.ForceMixing

/-- Literal initial momentum chart B_t at every admissible continuous time,
including zero. Its effective inverse is constructed without assuming the
map or its Jacobian to be invertible. -/
theorem actual_initial_momentum_diffeomorphism {d depth A K s : ℕ} {κ : ℝ}
    (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K = 2^s) (hCut : A^2 ≤ K)
    {U : Space d → ℝ} (hk : 1 ≤ κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x, U x₀ ≤ U x) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
    let p := s*A
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    ∃ e : Space d → Space d ≃ Space d,
       (∀ x z, e x z = z - ∑ j, primitiveWeight p hp v j • F.force (rootRadius p j) (F.rootSolve x z j)) ∧
       (∀ g₁ g₂ (z : Input p (depth+1) d), rootReadout F g₁ g₂ v z =
         z.1.1 + (v/2) • (e z.1.1 (comparisonZ g₁ g₂ z))) ∧
       ContDiff ℝ 2 (fun y : Space d×Space d => e y.1 y.2) ∧
       ContDiff ℝ 2 (fun y : Space d×Space d => (e y.1).symm y.2) := by
  intro p F hp
  let f := fun i : Clock p => F.force (rootRadius p i)
  let w := primitiveWeight p hp v
  have hb : (F.rootBound:ℝ) = rowBound p (Precision.q A K) := by
    unfold F posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hA hK hdy hCut = u
    rcases u with ⟨_,_,_,_,_,_,_⟩
    rfl
  have hrow (i : Clock p) : ∑ j, |adjusted (rootMatrix p) (clockTime p) w i j| ≤ (F.rootBound:ℝ) := by
    rw [hb]
    exact root_adjusted_row hp F.q_pos (by nlinarith [F.q_ceil, sq_nonneg (Precision.q A K - 1)]) v hv i
  let e := momentumEquiv (rootMatrix p) (clockTime p) w f F.root_force_lip F.root_row hrow F.root_contract
  have hfor (x z : Space d) : e x z = z - ∑ j, w j • f j (F.rootSolve x z j) := rfl
  have hD (r : ℝ) (hr : 0<r) : ContDiff ℝ 2 (F.force r) := by
    let V := scaledPotential U (a A K)
    let ff := meanForce (gibbs V) V
    have hC : ContDiffOn ℝ 2 (Function.uncurry ff) (Ioi (0:ℝ) ×ˢ (univ : Set (Space d))) :=
      actual_meanForce_joint_smooth hk (a_pos (A:=A) (K:=K) (by omega : 1 ≤ K)) hU hSC hLip x₀ hmode 2
    have he : F.force = ff := by
      unfold F posteriorFrame scheduledFrame
      generalize scheduled_row_inputs hA hK hdy hCut = c
      rcases c with ⟨_,_,_,_,_,_,_⟩
      rfl
    rw [he,← contDiffOn_univ]
    let g : Space d → ℝ × Space d := fun y => (r,y)
    have hg : ContDiff ℝ 2 g := contDiff_const.prodMk contDiff_id
    have hmaps : MapsTo g univ (Ioi (0:ℝ) ×ˢ (univ : Set (Space d))) := fun _ _ => ⟨hr,mem_univ _⟩
    change ContDiffOn ℝ 2 ((Function.uncurry ff) ∘ g) univ
    exact hC.comp hg.contDiffOn hmaps
  refine ⟨e,hfor,?_,momentumEquiv_joint_jets _ _ _ _ F.root_force_lip
    (fun i => hD _ (rootRadius_bounds p i).1) F.root_row hrow F.root_contract⟩
  intro g₁ g₂ z
  rw [hfor]
  unfold rootReadout
  simp only [rootCoeff_eq_primitive (s*A) hp,neg_mul,neg_smul,mul_smul,Finset.sum_neg_distrib,
    ← Finset.smul_sum,smul_sub]
  have hR (i : Clock p) : forceRay F g₁ g₂ (rootRayIndex i) z =
      f i (F.rootSolve z.1.1 (comparisonZ g₁ g₂ z) i) := by
    simp [forceRay,rootRayIndex,Frame.physicalForce,Frame.physicalCenter,radius,f,p]
  simp only [hR,w,p]
  abel

end
end ColdStartV13.VisitRootMomentumInverse
#print axioms ColdStartV13.VisitRootMomentumInverse.actual_initial_momentum_diffeomorphism
#print axioms ColdStartV13.VisitRootMomentumInverse.momentumEquiv_joint_jets
#print axioms ColdStartV13.VisitRootMomentumInverse.primitiveWeight_bound
