import ColdStartV13.ClockWeightedSkew
import ColdStartV13.WarmClockFibre
import Mathlib.LinearAlgebra.Basis.Prod

/-! The off-diagonal skew of a local clock has exactly the same G-velocity
after the retained-score tilt. This proves the p_W=0 cancellation used
in the manuscript's 'Local clocks' paragraph, without Gaussian IBP
against the incorrect (fresh) law. -/
namespace ColdStartV13.WarmOffDiagonalSkew
open ColdStartV13.ClockWeightedSkew ColdStartV13.WarmClockFibre ColdStartV13.LocalZeroGainLag

noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- For an off-diagonal K, replacing the fresh input by the genuine warm
potential cannot change the second component of its skew adjoint. -/
theorem warm_skew_G_eq_fresh (b : Module.Basis ι ℝ E)
    (K : (E×E)→(E×E)→L[ℝ](E×E))
    (hK : ∀ a w, (K a (0,w)).2=0)
    (ell : E→ℝ) (v₀ : E) (c : ℝ) (a : E×E)
    (hell : DifferentiableAt ℝ ell (gainRead v₀ c a)) :
    (skewVelocity (b.prod b) (warmPotential ell v₀ c) K a).2 =
      (skewVelocity (b.prod b) referencePotential K a).2 := by
  let P := LinearMap.snd ℝ E E
  change P (skewVelocity (b.prod b) (warmPotential ell v₀ c) K a) =
    P (skewVelocity (b.prod b) referencePotential K a)
  simp only [skewVelocity,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases i with
  | inl i =>
      have hi : b.prod b (Sum.inl i)=(b i,0) :=
        Prod.ext (b.prod_apply_inl_fst b i) (b.prod_apply_inl_snd b i)
      have hdiff : fderiv ℝ (warmPotential ell v₀ c) a (b i,0) =
          fderiv ℝ referencePotential a (b i,0) := by
        rw [(warmPotential_hasFDerivAt ell v₀ c a hell).fderiv, (refPotential_derivative a).fderiv]
        simp [relativeScore]
      rw [hi,hdiff]
  | inr i =>
      have hi : b.prod b (Sum.inr i)=(0,b i) :=
        Prod.ext (b.prod_apply_inr_fst b i) (b.prod_apply_inr_snd b i)
      rw [hi]
      simp only [P,map_sub,map_smul,LinearMap.snd_apply,hK a (b i),smul_zero]

end
end ColdStartV13.WarmOffDiagonalSkew
