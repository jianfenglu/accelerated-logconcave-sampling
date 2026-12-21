import ColdStartV13.VisitGaussianProjectionRatio
import ColdStartV13.PrefixLaws

/-! Exact finite-coordinate marginal densities preserve the regularity
used for the v13 transported observations. -/
namespace ColdStartV13.VisitFiniteGaussianProjection

open MeasureTheory
open ColdStartV13.PrefixCoordinates ColdStartV13.PrefixLaws
open ColdStartV13.ConditionalDensity ColdStartV13.VisitGaussianProjectionRatio

noncomputable section

def TameRatio {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (p : S → ℝ) (k : ℕ) : Prop :=
  ContDiff ℝ 1 p ∧ ∃ C L c b D : ℝ, 0 < C ∧ 0 < L ∧ 0 < c ∧ 0 < b ∧ 0 ≤ D ∧
    (∀ z, p z ≤ C*Real.exp (-c*‖z‖^2)) ∧
    (∀ z, L*Real.exp (-b*‖z‖^2) ≤ p z) ∧
    (∀ z, ‖fderiv ℝ p z‖ ≤ D*(1+‖z‖)^k*p z)

theorem tame_of_prefix {n k : ℕ} {p : Vec (n+1) → ℝ} (h : TameRatio p k) :
    TameRatio (prefixDensity p) k := by
  obtain ⟨hp,C,L,c,b,D,hC,hL,hc,hb,hD,hup,hlo,hR⟩ := h
  let J := (splitLast n).symm
  have hJ (z : Vec n × ℝ) : ‖J z‖ = ‖z‖ := J.norm_map z
  have hp' : ContDiff ℝ 1 (splitDensity p) := hp.comp J.toContinuousLinearEquiv.contDiff
  have hup' (z : Vec n × ℝ) : splitDensity p z ≤ C*Real.exp (-c*‖z‖^2) := by
    change p (J z) ≤ _
    simpa only [hJ] using hup (J z)
  have hlo' (z : Vec n × ℝ) : L*Real.exp (-b*‖z‖^2) ≤ splitDensity p z := by
    change _ ≤ p (J z)
    simpa only [hJ] using hlo (J z)
  have hR' (z : Vec n × ℝ) : ‖fderiv ℝ (splitDensity p) z‖ ≤
      D*(1+‖z‖)^k*splitDensity p z := by
    change ‖fderiv ℝ (fun x => p (J x)) z‖ ≤ D*(1+‖z‖)^k*p (J z)
    have h := ((hp.differentiable_one (J z)).hasFDerivAt.comp z J.hasFDerivAt).fderiv
    change fderiv ℝ (fun x => p (J x)) z = _ at h
    rw [h,← hJ z]
    have hJ' : ‖(J : (Vec n × ℝ) →L[ℝ] Vec (n+1))‖ ≤ 1 :=
      J.toLinearIsometry.norm_toContinuousLinearMap_le
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hJ')).trans (hR (J z))
  obtain ⟨⟨hReg,hPos,C',c',hC',hc',hTop⟩,⟨L',hL',hLo⟩,D',hD',hRat⟩ :=
    prefix_jet_with_polynomial_ratio (splitDensity p) k hC hL hc hb hD hp' hup' hlo' hR'
  refine ⟨hReg,C',L',c',b,D',hC',hL',hc',hb,hD'.le,?_,hLo,hRat⟩
  intro z
  simpa only [prefixDensity,Real.norm_of_nonneg (hPos z).le] using
    (le_max_left _ _).trans (hTop z)

/-- Integrate precisely the last r scalar coordinates of the
manuscript's recursive product representation. -/
def dropLast (m : ℕ) : (r : ℕ) → (Vec (m+r) → ℝ) → Vec m → ℝ
  | 0, p => p
  | r+1, p => dropLast m r (prefixDensity p)

theorem tame_of_dropLast (m r k : ℕ) (p : Vec (m+r) → ℝ) (h : TameRatio p k) :
    TameRatio (dropLast m r p) k := by
  induction r with
  | zero => exact h
  | succ r ih => exact ih (prefixDensity p) (tame_of_prefix h)

#print axioms tame_of_prefix
#print axioms tame_of_dropLast
end
end ColdStartV13.VisitFiniteGaussianProjection
