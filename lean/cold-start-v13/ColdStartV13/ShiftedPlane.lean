import ColdStartV13.ShiftedPlaneAlgebra
import ColdStartV13.ShiftedPosteriorEntropy

/-! # Exact shifted supporting plane: analytic boundary

All densities and conditional laws here are the actual Gaussian ones.
The single analytic input is the entropy subgradient on the common
Gaussian carrier, not a premise involving the desired plane or any gap.
-/
namespace ColdStartV13.ShiftedPlane

open MeasureTheory ProbabilityTheory InformationTheory Set InnerProductSpace
open ColdStartV13.ShiftedPosteriorEntropy ColdStartV13.ShiftedPlaneAlgebra
open ColdStartV13.ScoreAlgebra ColdStartV13.GibbsCurvature
open ColdStartV13.HeatPosteriorUpper ColdStartV13.HeatEquation
open scoped RealInnerProductSpace

noncomputable section

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]

def subgradientCost (U : E → ℝ) (v : ℝ) (x e : E) : ℝ :=
  -inner ℝ (gradient U x) e + ‖e‖^2/(2*v)

def conclusionIntegrand (U V : E → ℝ) (ξ v : ℝ) (x g w : E) : ℝ :=
  gibbsLogRatio U V x + inner ℝ g w - forceGap V x (gradient V x) g ξ -
    v*‖gradient V x-gradient U x‖^2

theorem shifted_plane_of_entropy_subgradient {μ : Measure Ω} [IsProbabilityMeasure μ]
    (U V : E → ℝ) (hU : Continuous U) (hV : Continuous V)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    {v ξ : ℝ} (hv : 0 < v) (hξ : 0 < ξ) (hwindow : 2*ξ*v ≤ 1)
    (z w : E) {X Y G : Ω → E} (hX : Measurable X) (hY : Measurable Y)
    (hpostL : μ.map X = posterior (gibbs U) v z)
    (hpostR : μ.map Y = posterior (gibbs V) v (z+w))
    (hUI : Integrable (fun ω => U (X ω)) μ)
    (hVI : Integrable (fun ω => V (Y ω)) μ)
    (hdom : ∀ᵐ ω ∂μ, finiteConjugate V (G ω))
    (hi : Integrable (fun ω => conclusionIntegrand U V ξ v (X ω) (G ω) w) μ)
    (hj : Integrable (fun ω => subgradientCost U v (X ω) (Y ω-w-X ω)) μ)
    (hsubgradient :
      (∫ ω, subgradientCost U v (X ω) (Y ω-w-X ω) ∂μ) ≤
        (klDiv (gibbs (shiftedPosterior V v z w)) (gibbs (quadratic v z))).toReal -
        (klDiv (gibbs (basePosterior U v z)) (gibbs (quadratic v z))).toReal) :
    (∫ ω, conclusionIntegrand U V ξ v (X ω) (G ω) w ∂μ) ≤
      Real.log (density (gibbs U) v z / density (gibbs V) v (z+w)) := by
  have hL := hpostL.trans (actual_base_posterior hIU hv z)
  have hR : μ.map (fun ω => Y ω-w) = gibbs (shiftedPosterior V v z w) := by
    change μ.map ((fun y : E => y-w) ∘ Y) = _
    have hm : Measurable (fun y : E => y-w) := measurable_id.sub_const w
    rw [← Measure.map_map hm hY,hpostR,
      actual_shifted_posterior hIV hv z w]
  have hnorm := shifted_entropy_identity U V hU hV hIU hIV hv z w X Y hX hY hL hR hUI hVI
  let C := Real.log (partition V)-Real.log (partition U)
  let f := fun ω => -U (X ω)+C
  have hI₀ : Integrable (fun ω => -U (X ω)+V (Y ω)) μ := hUI.neg.add hVI
  have hI : Integrable (fun ω => -U (X ω)+V (Y ω)+C) μ :=
    hI₀.add (integrable_const C)
  have hJ : Integrable (fun ω => (-U (X ω)+V (Y ω)+C) +
      subgradientCost U v (X ω) (Y ω-w-X ω)) μ := hI.add hj
  have hEq : (fun ω => f ω+V (Y ω)-inner ℝ (gradient U (X ω)) (Y ω-w-X ω) +
      ‖Y ω-w-X ω‖^2/(2*v)) =
    fun ω => (-U (X ω)+V (Y ω)+C) + subgradientCost U v (X ω) (Y ω-w-X ω) := by
    funext ω
    unfold f subgradientCost
    ring
  have hBound : (∫ ω, f ω+V (Y ω)-inner ℝ (gradient U (X ω)) (Y ω-w-X ω) +
      ‖Y ω-w-X ω‖^2/(2*v) ∂μ) ≤
      Real.log (density (gibbs U) v z / density (gibbs V) v (z+w)) := by
    rw [hEq,integral_add hI hj,integral_add hI₀ (integrable_const C),
      integral_const,probReal_univ,one_smul,hnorm]
    change (∫ ω, -U (X ω)+V (Y ω) ∂μ)+C+_ ≤
      _ + _ - _ + C
    linarith only [hsubgradient]
  have hh : (fun ω => f ω+V (X ω)+inner ℝ (G ω) w -
      forceGap V (X ω) (gradient V (X ω)) (G ω) ξ -
      v*‖gradient V (X ω)-gradient U (X ω)‖^2) =
    fun ω => conclusionIntegrand U V ξ v (X ω) (G ω) w := by
    funext ω
    unfold f C conclusionIntegrand gibbsLogRatio
    ring
  rw [← hh]
  apply integrate_shifted_plane hξ hv hwindow hdom
  · rwa [hh]
  · rw [hEq]
    exact hJ
  · exact hBound

end
end ColdStartV13.ShiftedPlane
