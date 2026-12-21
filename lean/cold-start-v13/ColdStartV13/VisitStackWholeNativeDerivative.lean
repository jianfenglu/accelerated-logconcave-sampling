import ColdStartV13.VisitStackWholeNativeW
import ColdStartV13.VisitStackPureGlobalSecond
import ColdStartV13.VisitStackDiscreteCurvatureUnique
import ColdStartV13.VisitStackRoughGlobalSecond
import ColdStartV13.VisitStackPhysicalJetField

namespace ColdStartV13.VisitStackWholeNativeDerivative
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGramGeometry ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramLinearRoutes
open ColdStartV13.VisitStackProgramRegularity ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackArrayScale
open ColdStartV13.VisitStackNativeLeaves ColdStartV13.VisitStackMixedScale
open ColdStartV13.VisitStackMixedCorrection ColdStartV13.VisitStackRawObservedEquation
open ColdStartV13.VisitStackWholeNativeW ColdStartV13.VisitStackPhysicalJetField
open ColdStartV13.VisitStackPureGlobalFirst ColdStartV13.VisitStackPureGlobalSecond
open ColdStartV13.VisitStackDiscreteCurvatureUnique ColdStartV13.VisitStackRoughGlobalSecond
open ColdStartV13.VisitStackScalarRouting ColdStartV13.VisitStackScalarColumn
open ColdStartV13.VisitStackRootReadPart ColdStartV13.VisitStackRoutedSmall
open ColdStartV13.VisitStackFlatRows ColdStartV13.VisitScheduledInverseScore
open scoped ContDiff NNReal
noncomputable section

def firstC (q a : ℝ) (n : ℕ) : ℝ :=
  24*(2*(n:ℝ)+1)*(priceC q)^2*a*(2+2*(n:ℝ))^2

def secondC (q a : ℝ) (n card : ℕ) : ℝ :=
  8*(2*(n:ℝ)+1)*
    (54*(priceC q)^2*a*(2+2*(n:ℝ))^2+
      162*(priceC q*a)^2*(card:ℝ)*(n:ℝ)*(2+2*(n:ℝ))^2*firstC q a n)

/-- The lifted chronological derivative on the real complete array
is tested on the same true read curve and lifted Gaussian column.
Pure and feedback tests are separated only inside the linear
differentiation. The feedback reads no initial block and its cost
is paid by the true whole first-W estimate, not a new premise. -/
theorem full_tested {d B K s n : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (R : Radii n) (P : Program (V (Fin d)) n) (hs : smooth 2 P)
    (hP : Realized (posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode)
      (scheduled_row_inputs hB hK hdy hCut).1 R P)
    {T : NNReal} (hR : unitRadii R) (hw : weightsOk (scaled R P))
    (hb : mixedBlocks T R P) (cap : (T:ℝ)*(2+2*(n:ℝ))≤1/4) :
    let E := V (Fin d)
    let A := Array E n
    let q₀ := Precision.q B K
    let a := Precision.a B K
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    ∃ H : Reads E n→E→ℝ,DiscreteH F μ R H ∧
      ∀ {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ E)
        (α : E→A) (x : E) (_hα : DifferentiableAt ℝ α x) (v : Array ℝ n) (z : E),
        let S := forward R
        let ρ := fun y=>nativeRead R P (y,α y)
        let W := fun y=>liftField P (colArray v z) (y,α y)
        hsSq e ((flatten (d:=d)).comp (S.comp (fderiv ℝ W x))) ≤
          secondC q₀ a n (Fintype.card (Cube (s*B)))*‖fderiv ℝ ρ x‖^2*‖v‖^2*H (ρ x) z := by
  intro E A q₀ a F μ
  have hs₁ : smooth 1 P := smooth_mono (by norm_num) P hs
  obtain ⟨H,hH,hFirst⟩ := all_rows hB hK hdy hCut hk hU hsc hLip x₀ hmode R P hs₁ hP hR hw hb cap
  obtain ⟨H₂,hH₂,hPos,hSecond⟩ := native_second hB hK hdy hCut hk hU hsc hLip x₀ hmode R P hs hP
  have eH : H₂=H := discreteH_unique F μ hH₂ hH
  subst H₂
  refine ⟨H,hH,?_⟩
  intro I iI e α x hα v z S ρ W
  let p := scaled R P
  let c := scalarRead R P v
  let Z₀ := (La p+Lb p) (S (colArray v z))
  let Z₁ := Lb p (S (W x))
  let D := fun y=>fderiv ℝ (primitive R P) (ρ y)
  let Bfield := fun w : Reads E n=>((flatten (d:=d)).comp (S.comp
    ((ContinuousLinearMap.apply ℝ A w).comp (fderiv ℝ D x))))
  have hBase := selected_probe_scaled_jet e R P hs hR hw hb cap α x hα (colArray v z)
  change hsSq e ((flatten (d:=d)).comp (S.comp (fderiv ℝ W x)))≤
    4*(2*(n:ℝ)+1)*hsSq e (Bfield (Z₀+Z₁)) at hBase
  have hρθ : DifferentiableAt ℝ (fun y : E=>(y,α y)) x := differentiableAt_id.prodMk hα
  have hρ : DifferentiableAt ℝ ρ x := by
    change DifferentiableAt ℝ (nativeRead R P ∘ (fun y : E=>(y,α y))) x
    exact ((nativeRead_reg R P hs₁).differentiable one_ne_zero (x,α x)).comp x hρθ
  have hD₀ : ContDiff ℝ 1 (fderiv ℝ (primitive R P)) :=
    (primitive_reg R P hs).fderiv_right (by norm_num)
  have hD : DifferentiableAt ℝ D x := (hD₀.differentiable one_ne_zero (ρ x)).comp x hρ
  have eB (w : Reads E n) : fderiv ℝ (fun y=>D y w) x =
      (ContinuousLinearMap.apply ℝ A w).comp (fderiv ℝ D x) :=
    ((ContinuousLinearMap.apply ℝ A w).hasFDerivAt.comp x hD.hasFDerivAt).fderiv
  have ePure : Z₀=colReads c z := pure_route_column R P v z
  let M := ‖fderiv ℝ ρ x‖^2
  let v₂ := ‖v‖^2
  let hZ := H (ρ x) z
  have hZ₀ : 0≤hZ := hPos _ _
  have ha : 0<a := Precision.a_pos (by omega)
  have hC := pow_le_pow_left₀ (norm_nonneg c) (scalarRead_bound R P hR hw v) 2
  rw [mul_pow] at hC
  have hPure : hsSq e (Bfield Z₀)≤54*(priceC q₀)^2*a*(2+2*(n:ℝ))^2*M*v₂*hZ := by
    have hB := hSecond e ρ x hρ z c
    change hsSq e ((flatten (d:=d)).comp (S.comp (fderiv ℝ (fun y=>D y (colReads c z)) x)))≤
      54*(priceC q₀)^2*a*M*‖c‖^2*hZ at hB
    rw [eB,←ePure] at hB
    exact hB.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hC (by positivity)) hZ₀).trans_eq (by dsimp [v₂]; ring))
  have hW : ‖flatten (d:=d) (W x)‖^2≤firstC q₀ a n*v₂*hZ := by
    have h := hFirst x (α x) z v
    change ‖flatten (d:=d) (W x)‖^2≤
      24*(2*(n:ℝ)+1)*(priceC q₀)^2*a*(2+2*(n:ℝ))^2*v₂*hZ at h
    exact h
  have hLs : ‖(Lb p).comp S‖≤2+2*(n:ℝ) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (ColdStartV13.VisitStackRoutedSmall.routes_norm p hw).1 (forward_norm_le R hR)
        (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
  have hZZ : ‖Z₁‖^2≤(2+2*(n:ℝ))^2*firstC q₀ a n*v₂*hZ := by
    have hZ' : ‖Z₁‖≤(2+2*(n:ℝ))*‖flatten (d:=d) (W x)‖ :=
      (((Lb p).comp S).le_opNorm (W x)).trans
        (mul_le_mul hLs (flatten_norm_bounds (d:=d) (W x)).1 (norm_nonneg _) (by positivity))
    exact (((pow_le_pow_left₀ (norm_nonneg _) hZ' 2).trans_eq (mul_pow _ _ 2)).trans
      (mul_le_mul_of_nonneg_left hW (sq_nonneg _))).trans_eq (by ring)
  have hFix : rootRead Z₁=0 := Lb_root_zero p (S (W x))
  have hFeedback : hsSq e (Bfield Z₁)≤
      162*(priceC q₀*a)^2*(Fintype.card (Cube (s*B)):ℝ)*(n:ℝ)*(2+2*(n:ℝ))^2*firstC q₀ a n*M*v₂*hZ := by
    have h := rough_all hB hK hdy hCut hk hU hsc hLip x₀ hmode R P hs hP e ρ x hρ Z₁ hFix
    change hsSq e ((flatten (d:=d)).comp (S.comp (fderiv ℝ (fun y=>D y Z₁) x)))≤_ at h
    rw [eB] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hZZ (by positivity)).trans_eq (by ring))
  have eSum : Bfield (Z₀+Z₁)=Bfield Z₀+Bfield Z₁ := by
    ext w i
    change (flatten (d:=d) (S ((fderiv ℝ D x) w (Z₀+Z₁)))) i =
      (flatten (d:=d) (S ((fderiv ℝ D x) w Z₀))) i +
        (flatten (d:=d) (S ((fderiv ℝ D x) w Z₁))) i
    simp only [map_add,PiLp.add_apply]
  rw [eSum] at hBase
  have hSum := (hs_add_le e (Bfield Z₀) (Bfield Z₁)).trans
    (mul_le_mul_of_nonneg_left (add_le_add hPure hFeedback) (by norm_num))
  exact (hBase.trans (mul_le_mul_of_nonneg_left hSum (by positivity))).trans_eq
    (by unfold secondC; dsimp [M,v₂,hZ]; ring)

#print axioms full_tested
end
end ColdStartV13.VisitStackWholeNativeDerivative
