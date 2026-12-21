import ConvexAnalysis.MoreauEnvelope
import ColdStartV13.MoreauCurvature
/-!
# Unit-parameter Moreau regularization for v13's large-κ fallback

This bridge uses the scoped Apache-2.0 convex-analysis source port.
It covers existence of an exact proximal minimizer, gradient formula,
smoothness and strong convexity. It does not formalize rounding, proximal
approximation by cuts, or the outer LMC/TV/query-complexity proof.
-/
namespace ColdStartV13.MoreauFallback

open Set ConvexAnalysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem unit_gradient (f : E → EReal) (hf : ConvexFun f) (hl : LowerSemicontinuous f)
    (hp : IsProper f) (x : E) :
    HasGradientAt (fun y ↦ (moreauEnvelope 1 f y).toReal) (x - prox f x) x := by
  simpa using hf.hasGradientAt_moreauEnvelope hl hp (by norm_num : (0 : ℝ) < 1) x

theorem unit_gradient_lipschitz (f : E → EReal) (hf : ConvexFun f)
    (hl : LowerSemicontinuous f) (hp : IsProper f) :
    LipschitzWith 1 (gradient fun y ↦ (moreauEnvelope 1 f y).toReal) := by
  have h1 : (0 : ℝ) < 1 := by norm_num
  refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
  have hh := (hf.lipschitzWith_gradient_moreauEnvelope hl hp h1).dist_le_mul x y
  change _ ≤ (1 : ℝ)⁻¹ * dist x y at hh
  simpa using hh

theorem unit_moreau_finite (V : E → ℝ) (hV : ConvexOn ℝ univ V)
    (hc : Continuous V) (x : E) :
    HasGradientAt (fun y ↦ (moreauEnvelope 1 (fun z ↦ (V z : EReal)) y).toReal)
      (x - prox (fun z ↦ (V z : EReal)) x) x := by
  have hl : LowerSemicontinuous (fun z : E ↦ (V z : EReal)) :=
    (continuous_coe_real_ereal.comp hc).lowerSemicontinuous
  have hp : IsProper (fun z : E ↦ (V z : EReal)) :=
    ⟨fun z ↦ EReal.bot_lt_coe _, ⟨0, EReal.coe_lt_top _⟩⟩
  exact unit_gradient _ (convexFun_coe_iff.mpr hV) hl hp x

/-- The extended-real upstream existence theorem supplies the exact real
proximal minimizers required by the independent curvature lemma. -/
theorem unit_prox_minimizes (V : E → ℝ) (hV : ConvexOn ℝ univ V)
    (hc : Continuous V) (x z : E) :
    V (prox (fun y ↦ (V y : EReal)) x) + ‖prox (fun y ↦ (V y : EReal)) x - x‖ ^ 2 / 2 ≤
      V z + ‖z - x‖ ^ 2 / 2 := by
  have hl : LowerSemicontinuous (fun z : E ↦ (V z : EReal)) :=
    (continuous_coe_real_ereal.comp hc).lowerSemicontinuous
  have hm := (convexFun_coe_iff.mpr hV).isProxAt_prox hl x z
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hm
  exact hm

/-- With s from v13's regularizer, the exact modulus is 1/χₛ, χₛ = 1+1/s. -/
theorem unit_moreau_fallback_curvature (V : E → ℝ) {s : ℝ} (hV : StrongConvexOn univ s V)
    (hcont : Continuous V) (hs : 0 < s) :
    StrongConvexOn univ (1 / (1 + 1 / s))
      (fun y ↦ (moreauEnvelope 1 (fun z ↦ (V z : EReal)) y).toReal) := by
  let f : E → EReal := fun z ↦ (V z : EReal)
  have hV' : ConvexOn ℝ univ V := strongConvexOn_zero.mp (hV.mono hs.le)
  have hf : ConvexFun f := convexFun_coe_iff.mpr hV'
  have hl : LowerSemicontinuous f := (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
  have hp : IsProper f := ⟨fun z ↦ EReal.bot_lt_coe _, ⟨0, EReal.coe_lt_top _⟩⟩
  have hx : (fun y ↦ (moreauEnvelope 1 f y).toReal) =
      ColdStartV13.MoreauCurvature.envelope V (prox f) := by
    funext y
    simpa [f, ColdStartV13.MoreauCurvature.envelope, ColdStartV13.MoreauCurvature.objective] using
      hf.toReal_moreauEnvelope hl hp (by norm_num : (0 : ℝ) < 1) y
  change StrongConvexOn univ (1 / (1 + 1 / s)) (fun y ↦ (moreauEnvelope 1 f y).toReal)
  rw [hx, ← ColdStartV13.MoreauCurvature.curvature_eq hs]
  exact ColdStartV13.MoreauCurvature.strongConvexOn_envelope hs.le hV
    (unit_prox_minimizes V hV' hcont)


end ColdStartV13.MoreauFallback
