import ColdStartV13.VisitStackNativeLeaves
import ColdStartV13.VisitStackNativeLeafRough
import ColdStartV13.VisitStackProbeNorm
import ColdStartV13.VisitStackBlockEnergySplit
import ColdStartV13.VisitStackRootReadPart

namespace ColdStartV13.VisitStackRoughGlobalSecond
open Set Finset MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature
open ColdStartV13.VisitGramGeometry ColdStartV13.VisitFreshLocalRows
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackArrayScale ColdStartV13.VisitStackMixedCorrection
open ColdStartV13.VisitStackNativeLeaves ColdStartV13.VisitStackMixedBlockJet
open ColdStartV13.VisitStackBlockEnergySplit ColdStartV13.VisitStackProbeNorm
open ColdStartV13.VisitStackRootReadPart ColdStartV13.VisitStackNativeLeafRough
open ColdStartV13.VisitStackLocalBankMatch ColdStartV13.VisitStackFlatRows
open ColdStartV13.VisitScheduledInverseScore
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

/-- Rough test of the propagated correction through the physical
radius-weighted Hessian. The root read of an observed-ancestor
correction is exactly zero. All other rows use the actual local
quadratic parameter, with no ambient-direction count. -/
theorem rough_all {B K s n : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : E→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : E) (hmode : ∀ x,U x₀≤U x)
    (R : Radii n) (P : Program E n) (hs : smooth 2 P)
    (hP : Realized (posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode)
      (scheduled_row_inputs hB hK hdy hCut).1 R P) :
    let q₀ := Precision.q B K
    let a := Precision.a B K
    ∀ {X I : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
      [FiniteDimensional ℝ X] [CompleteSpace X] [Fintype I]
      (e : OrthonormalBasis I ℝ X) (ψ : X→Reads E n) (x : X)
      (_hψ : DifferentiableAt ℝ ψ x) (w : Reads E n) (_hw : rootRead w=0),
      let D := fderiv ℝ (fun y=>fderiv ℝ (primitive R P) (ψ y) w) x
      hsSq e ((flatten (d:=d)).comp ((forward R).comp D))≤
        162*(priceC q₀*a)^2*(Fintype.card (Cube (s*B)):ℝ)*(n:ℝ)*‖fderiv ℝ ψ x‖^2*‖w‖^2 := by
  intro q₀ a
  let C := (priceC q₀*a)^2*(Fintype.card (Cube (s*B)):ℝ)
  have hC : 0≤C := by dsimp [C]; positivity
  induction hP with
  | root v hv f hf =>
    intro X I _ _ _ _ _ e ψ x hψ w hw D
    change w=0 at hw
    have hEq : (fun y=>fderiv ℝ (primitive Radii.root (.root (v/2) f)) (ψ y) w) =
        fun _ : X=>0 := by
      funext y
      rw [hw,map_zero]
    have hD : D=0 := by
      change fderiv ℝ (fun y=>fderiv ℝ (primitive Radii.root (.root (v/2) f)) (ψ y) w) x=0
      rw [hEq]
      simp
    simp [hD,hsSq]
  | @append n R P hP r hr hr1 u b₀ b₁ f hf ih =>
    intro X I _ _ _ _ _ e ψ x hψ w hw D
    let ψ₀ : X→Reads E n := fun y=> (ψ y).1
    let ψ₁ : X→E×(E×E) := fun y=> (ψ y).2
    have hψ₀ : DifferentiableAt ℝ ψ₀ x := hψ.fst
    have hψ₁ : DifferentiableAt ℝ ψ₁ x := hψ.snd
    have hRoot : rootRead w.1=0 := hw
    let D₀ : X→L[ℝ]Array E n := fderiv ℝ (fun y=>fderiv ℝ (primitive R P) (ψ₀ y) w.1) x
    let D₁ : X→L[ℝ](E×E) := fderiv ℝ (fun y=>fderiv ℝ (leaf r f) (ψ₁ y) w.2) x
    have hSplit : hsSq e ((flatten (d:=d)).comp ((forward (R.append r hr)).comp D)) =
      hsSq e ((flatten (d:=d)).comp ((forward R).comp D₀))+
        hsSq e (r • ((onePair (d:=d) false).comp D₁))+hsSq e (r • ((onePair (d:=d) true).comp D₁)) :=
      derivative_energy (d:=d) R P (a:=b₀) (b:=b₁) hr hs.1 hs.2 e ψ x hψ w
    rw [hSplit]
    have hM₀ := pow_le_pow_left₀ (norm_nonneg (fderiv ℝ ψ₀ x)) (probe_fst_norm ψ x hψ) 2
    have hM₁ := pow_le_pow_left₀ (norm_nonneg (fderiv ℝ ψ₁ x)) (probe_snd_norm ψ x hψ) 2
    have hw₀ := pow_le_pow_left₀ (norm_nonneg w.1) (norm_fst_le w) 2
    have hw₁ := pow_le_pow_left₀ (norm_nonneg w.2) (norm_snd_le w) 2
    have hp := ih hs.1 e ψ₀ x hψ₀ w.1 hRoot
    have hp₀ : hsSq e ((flatten (d:=d)).comp ((forward R).comp D₀))≤
        162*C*(n:ℝ)*‖fderiv ℝ ψ₀ x‖^2*‖w.1‖^2 := by simpa only [C,mul_assoc] using hp
    have hA : hsSq e ((flatten (d:=d)).comp ((forward R).comp D₀))≤
        162*C*(n:ℝ)*‖fderiv ℝ ψ x‖^2*‖w‖^2 :=
      hp₀.trans (mul_le_mul (mul_le_mul_of_nonneg_left hM₀ (by positivity))
        hw₀ (sq_nonneg _) (by positivity))
    have hB' (b : Bool) : hsSq e (r • ((onePair (d:=d) b).comp D₁))≤
        81*C*‖fderiv ℝ ψ x‖^2*‖w‖^2 := by
      have h := leaf_rough hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode u b f hs.2 hf e ψ₁ x hψ₁ w.2
      have h' : hsSq e (r • ((onePair (d:=d) b).comp D₁))≤
        81*C*‖fderiv ℝ ψ₁ x‖^2*‖w.2‖^2 := by simpa only [C,mul_assoc] using h
      exact h'.trans (mul_le_mul (mul_le_mul_of_nonneg_left hM₁ (by positivity))
        hw₁ (sq_nonneg _) (by positivity))
    exact (add_le_add (add_le_add hA (hB' false)) (hB' true)).trans_eq (by push_cast; dsimp [C]; ring)

#print axioms rough_all
end
end ColdStartV13.VisitStackRoughGlobalSecond
