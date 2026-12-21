import ColdStartV13.VisitStackInitialBankMatch
import ColdStartV13.VisitStackTestedPullback

namespace ColdStartV13.VisitStackPureInitialRowPrice
open Set Finset MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGramGeometry ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing
open ColdStartV13.VisitInitialMarkedClock ColdStartV13.VisitInitialSupportedPhysicalMarks
open ColdStartV13.VisitInitialFejerSupport ColdStartV13.VisitFreshPhysicalSplit
open ColdStartV13.VisitStackInitialWeighted ColdStartV13.VisitStackTestedPullback
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.VisitScheduledInverseScore
open scoped ContDiff
noncomputable section
variable {d p : ℕ} {q L : ℝ}
local notation "E" => V (Fin d)
local notation "J" => V (Bool×Fin d)
local notation "S" => E×E

def initialGram (F : Frame p q L E) (μ : Measure E) (x : S) :
    E→L[ℝ]E→L[ℝ]ℝ :=
  ∑ j ∈ activeRoots p,
    fderiv ℝ (fderiv ℝ (smoothedPotential μ (rootRadius p j))) (F.rootSolve x.1 x.2 j)

theorem initialGram_read (F : Frame p q L E) (μ : Measure E) (x : S) (z : E) :
    initialGram F μ x z z=
      ∑ j ∈ activeRoots p,smoothHessian μ (rootRadius p j) (F.rootSolve x.1 x.2 j) z z := by
  unfold initialGram smoothHessian
  simp only [_root_.sum_apply]

theorem initialBlockGram (H : E→L[ℝ]E→L[ℝ]ℝ) (c : ℝ×ℝ) (z : E) :
    blockReference (fun v=>H (WithLp.toLp 2 v) (WithLp.toLp 2 v))
      (twoBlock (c.1 • z,c.2 • z))=(c.1^2+c.2^2)*H z z := by
  classical
  unfold blockReference
  simp only [Fintype.sum_bool]
  have h (b : Bool) : WithLp.toLp 2 (fun i=>twoBlock (c.1 • z,c.2 • z) (b,i)) =
      projectBlock b (twoBlock (c.1 • z,c.2 • z)) := by
    apply PiLp.ext
    intro i
    change (twoBlock (c.1 • z,c.2 • z) : J) (b,i) = (projectBlock b (twoBlock (c.1 • z,c.2 • z)) : E) i
    exact (projectBlock_apply b (twoBlock (ι:=Fin d) (c.1 • z,c.2 • z)) i).symm
  rw [h,h,twoBlock_fst,twoBlock_snd]
  simp only [map_smul,smul_apply,smul_eq_mul]
  ring

/-- Exact original initial fitted primitive price, after padding the
physical position/Gaussian read. One scalar coefficient column is
tested at the same spatial z in both slots, at the original v/2. -/
theorem initial_prices {B K s : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : E→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x)
    {v : ℝ} (hv : v∈Icc (0:ℝ) 1)
    {X I : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [CompleteSpace X] [Fintype I]
    (e : OrthonormalBasis I ℝ X) (α : X→S) (x : X) (hα : DifferentiableAt ℝ α x)
    (c : ℝ×ℝ) (z : E) :
    let a := Precision.a B K
    let q := Precision.q B K
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let H := initialGram F μ (α x)
    let w := (c.1 • z,c.2 • z)
    let φ := fun y : S=>includeBlock true (VisitInitialPhysicalMarks.read F (v/2) false (twoBlock y))
    (‖fderiv ℝ φ (α x) w‖^2≤(priceC q)^2*a*(c.1^2+c.2^2)*H z z) ∧
      hsSq e (fderiv ℝ (fun y=>fderiv ℝ φ (α y) w) x)≤
      4*(priceC q)^2*a*‖fderiv ℝ α x‖^2*(c.1^2+c.2^2)*H z z := by
  intro a q F μ H w φ
  let P := twoBlock (ι:=Fin d)
  let g : J→J := includeBlock true ∘ VisitInitialPhysicalMarks.read F (v/2) false
  have hEq : φ=g∘P := rfl
  have ha : 0<a := Precision.a_pos (by omega)
  have ht : v/2∈Icc (0:ℝ) (1/2) := ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hGc := ((actual_initial_supported_jets hB hK hdy hCut hk hU hsc hLip x₀ hmode ht (P (α x))
    true (n:=1) (by decide) (by decide)).1 false).of_le (show (2:WithTop ℕ∞)≤⊤ by simp)
  have hg : ContDiff ℝ 2 g := (includeBlock (ι:=Fin d) true).contDiff.comp hGc
  let G := fun j : Fin d→ℝ=>H (WithLp.toLp 2 j) (WithLp.toLp 2 j)
  let G₁ := fun j : Fin d→ℝ=>∑ i ∈ activeRoots (s*B),smoothHessian μ (rootRadius (s*B) i)
    (F.rootSolve (α x).1 (α x).2 i) (WithLp.toLp 2 j) (WithLp.toLp 2 j)
  have eG : G₁=G := funext fun j=>(initialGram_read F μ (α x) (WithLp.toLp 2 j)).symm
  let Wt := fun j : J=>Real.sqrt (blockReference (fun k=>G k/a) j)
  have h := physical_initial_weighted hB hK hdy hCut hk hU hsc hLip x₀ hmode ht (P (α x))
  have hR : 0≤blockReference (fun j=>G j/a) (P w) := by
    apply blockReference_nonneg
    intro j
    apply div_nonneg _ ha.le
    rw [←eG]
    unfold G₁
    apply Finset.sum_nonneg
    intro i _
    have hr := rootRadius_bounds (s*B) i
    have hκ : 0<κ := by linarith
    have hh := (v13_normalized_posterior_curvature hk ha hr.1 hr.2 hsc
      (hU.differentiable one_ne_zero) hLip x₀ hmode).2.1 (F.rootSolve (α x).1 (α x).2 i) (WithLp.toLp 2 j)
    exact (show 0≤a/(κ+a)*‖WithLp.toLp 2 j‖^2 by positivity).trans hh.1
  have hWt : (Wt (P w))^2=(c.1^2+c.2^2)*H z z/a := by
    unfold Wt
    rw [Real.sq_sqrt hR]
    unfold blockReference
    rw [←Finset.sum_div]
    exact congrArg (fun t=>t/a) (initialBlockGram H c z)
  have hℓ := h.1 (P w)
  have hX : projectBlock false (P (α x))=(α x).1 := twoBlock_fst _
  have hZ : projectBlock true (P (α x))=(α x).2 := twoBlock_snd _
  simp only [hX,hZ] at hℓ
  change ‖fderiv ℝ g (P (α x)) (P w)‖^2≤(priceC q*a)^2*
    (Real.sqrt (blockReference (fun j=>G₁ j/a) (P w)))^2 at hℓ
  rw [eG] at hℓ
  change ‖fderiv ℝ g (P (α x)) (P w)‖^2≤(priceC q*a)^2*(Wt (P w))^2 at hℓ
  refine ⟨?_,?_⟩
  · rw [hEq]
    have hD := (((hg.differentiable (by norm_num)) (P (α x))).hasFDerivAt.comp (α x)
      P.hasFDerivAt).fderiv
    refine (show ‖fderiv ℝ (g∘P) (α x) w‖^2≤_ by simpa only [hD,comp_apply] using hℓ).trans_eq ?_
    rw [hWt]
    field_simp [ha.ne']
  · rw [hEq,pointwise_probe P g hg w α hα]
    let C := P.comp (fderiv ℝ α x)
    have h' := h.2 e C (P w)
    simp only [hX,hZ] at h'
    change hsSq e (((ContinuousLinearMap.apply ℝ J (P w)).comp
      (fderiv ℝ (fderiv ℝ g) (P (α x)))).comp C)≤‖C‖^2*(priceC q*a)^2*
      (Real.sqrt (blockReference (fun j=>G₁ j/a) (P w)))^2 at h'
    rw [eG] at h'
    change hsSq e (((ContinuousLinearMap.apply ℝ J (P w)).comp
      (fderiv ℝ (fderiv ℝ g) (P (α x)))).comp C)≤‖C‖^2*(priceC q*a)^2*(Wt (P w))^2 at h'
    have hC : ‖C‖≤2*‖fderiv ℝ α x‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right twoBlock_norm (norm_nonneg _))
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hC 2) (sq_nonneg (priceC q*a))) (sq_nonneg (Wt (P w)))
    rw [comp_assoc]
    refine h'.trans (hm.trans_eq ?_)
    rw [hWt]
    field_simp [ha.ne']; ring

#print axioms initial_prices
end
end ColdStartV13.VisitStackPureInitialRowPrice
