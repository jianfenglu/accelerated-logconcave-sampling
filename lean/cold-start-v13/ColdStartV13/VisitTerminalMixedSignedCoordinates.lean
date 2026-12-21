import ColdStartV13.VisitTerminalLiteralMixedTrace
namespace ColdStartV13.VisitTerminalMixedSignedCoordinates
open Finset InnerProductSpace MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitPositionMixedScore (posScore momScore)
open ColdStartV13.VisitTerminalLiteralMixedTrace
open ColdStartV13.VisitGeneralSideFrame
open scoped BigOperators RealInnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 850000
variable {I:Type*}[Fintype I]
local notation "X" => V I
local notation "S" => X×X
local notation "b₀" => (std (I:=I))

/-- The derivative supplied by the conditional row transport, still in its
unnormalized physical current coordinates. This is a signed sum. -/
def unpaid (L:S→ℝ) (V₀:I→ℝ) (M D:I→I→ℝ) (z:S):ℝ:=
  ∑i:I,∑j:I,(
    ⟪b₀ i,b₀ j⟫_ℝ*⟪posScore L z,b₀ i⟫_ℝ*V₀ j+
    ⟪dO (momScore L) z (b₀ j),b₀ i⟫_ℝ*M i j+
    ⟪dO (posScore L) z (b₀ j),b₀ i⟫_ℝ*D i j)

private theorem diagonal (u f:X):
    (∑i:I,∑j:I,⟪b₀ i,b₀ j⟫_ℝ*⟪u,b₀ i⟫_ℝ*⟪f,b₀ j⟫_ℝ)=⟪u,f⟫_ℝ:=by
  rw [←(std (I:=I)).sum_inner_mul_inner u f]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [(std (I:=I)).inner_eq_one,one_mul,real_inner_comm (b₀ i) f]
  · intro j _ hji
    rw [(std (I:=I)).inner_eq_zero hji.symm,zero_mul,zero_mul]
  · intro hi
    exact False.elim (hi (Finset.mem_univ _))

/-- Cancel the actual positive gain exactly, and only after using the
unconditional same-law velocity, mixed covariance, and momentum derivative
identities. The direct term remains outside the mixed bracket of Lemma mult. -/
theorem normalize (L:S→ℝ)(f:S→X)(z:S){β:ℝ}(hβ:β≠0)
    (V₀:I→ℝ)(M D:I→I→ℝ)
    (hV:∀j,V₀ j=β*⟪f z,b₀ j⟫_ℝ)
    (hM:∀i j,M i j=β*⟪dx f z (b₀ i),b₀ j⟫_ℝ)
    (hD:∀i j,D i j=β*⟪dO f z (b₀ i),b₀ j⟫_ℝ):
    β⁻¹*unpaid L V₀ M D z=⟪posScore L z,f z⟫_ℝ+physical L f z:=by
  unfold unpaid
  simp_rw [hV,hM,hD]
  have pull: (∑ i:I,∑ j:I,(
      ⟪b₀ i,b₀ j⟫_ℝ*⟪posScore L z,b₀ i⟫_ℝ*(β*⟪f z,b₀ j⟫_ℝ)+
      ⟪dO (momScore L) z (b₀ j),b₀ i⟫_ℝ*(β*⟪dx f z (b₀ i),b₀ j⟫_ℝ)+
      ⟪dO (posScore L) z (b₀ j),b₀ i⟫_ℝ*(β*⟪dO f z (b₀ i),b₀ j⟫_ℝ)))=
      β*((∑i:I,∑j:I,⟪b₀ i,b₀ j⟫_ℝ*⟪posScore L z,b₀ i⟫_ℝ*⟪f z,b₀ j⟫_ℝ)+
        physical L f z):=by
    unfold physical
    rw [mul_add]
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [pull,←mul_assoc,inv_mul_cancel₀ hβ,one_mul,diagonal]

/-- Re-express precisely the original signed h-derivative. The two signed
mixed contractions are never bounded independently before integration. -/
theorem frame (d:Frame I I)(hid:d.N=fun _=>ContinuousLinearMap.id ℝ X)
    (v p:ℝ)(hd:ContDiff ℝ 2 (d.lo v p))(hf:Differentiable ℝ (d.φ p))
    (z:S){β:ℝ}(hβ:β≠0)(V₀:I→ℝ)(M D:I→I→ℝ)
    (hV:∀j,V₀ j=β*⟪d.φ p z,b₀ j⟫_ℝ)
    (hM:∀i j,M i j=β*⟪dx (d.φ p) z (b₀ i),b₀ j⟫_ℝ)
    (hD:∀i j,D i j=β*⟪dO (d.φ p) z (b₀ i),b₀ j⟫_ℝ):
    β⁻¹*unpaid (d.lo v p) V₀ M D z=⟪posScore (d.lo v p) z,d.φ p z⟫_ℝ+d.pay v p z:=by
  rw [normalize (d.lo v p) (d.φ p) z hβ V₀ M D hV hM hD,identity_pay d hid v p hd hf z]
end
end ColdStartV13.VisitTerminalMixedSignedCoordinates
#print axioms ColdStartV13.VisitTerminalMixedSignedCoordinates.frame
