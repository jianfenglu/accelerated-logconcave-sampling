import ColdStartV13.VisitStackMixedEnergy

namespace ColdStartV13.VisitStackMixedScaledJetEnergy
open ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGramGeometry ColdStartV13.VisitStackFlatRows
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramLinearRoutes
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackArrayScale ColdStartV13.VisitStackMixedScale
open ColdStartV13.VisitStackMixedCorrection ColdStartV13.VisitStackRoutedSmall
open ColdStartV13.VisitStackRawObservedEquation ColdStartV13.VisitStackRoutedEnergy
open scoped NNReal
noncomputable section
variable {d n : ℕ}
local notation "E" => V (Fin d)
local notation "A" => VisitStackProgramRoutes.Array E n
local notation "R" => Reads E n

/-- The primitive derivative coupling after scaling its actual
output array is still uniformly small. This uses the weighted
output once, not conjugation by the inverse of the smallest radius. -/
theorem scaled_coupling (scale : Radii n) (P : Program E n) {B : NNReal}
    (hR : unitRadii scale) (hw : weightsOk (scaled scale P)) (hb : mixedBlocks B scale P)
    (cap : (B:ℝ)*(2+2*(n:ℝ))≤1/4) (z : R) :
    ‖(forward scale).comp
      ((fderiv ℝ (primitive scale P) z).comp (Lb (scaled scale P)))‖≤1/4 := by
  have hD := norm_fderiv_le_of_lipschitz (𝕜:=ℝ) (x₀:=z) (primitive_lip scale P hb)
  have hlb := (routes_norm (scaled scale P) hw).1
  have hp := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hD hlb (norm_nonneg _) B.coe_nonneg).trans cap)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (forward_norm_le scale hR) hp (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))

/-- Native radius-weighted position derivative of the actual lift W.
The original chronological term involving D_W may use exactly the
scaled derivative being estimated. This is the tested, not bare
operator-norm, absorption needed by the array proof. -/
theorem physical_scaled_jet {X K : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype K] (e : OrthonormalBasis K ℝ X)
    (scale : Radii n) (P : Program E n) {B : NNReal}
    (hR : unitRadii scale) (hw : weightsOk (scaled scale P)) (hb : mixedBlocks B scale P)
    (cap : (B:ℝ)*(2+2*(n:ℝ))≤1/4)
    (r : X→R) (W : X→A) (v : A) {x : X}
    {D' : X→L[ℝ](R→L[ℝ]A)} {W' : X→L[ℝ]A}
    (hD : HasFDerivAt (fun y=>fderiv ℝ (primitive scale P) (r y)) D' x)
    (hW : HasFDerivAt W W' x)
    (hEq : ∀ y,W y=fderiv ℝ (primitive scale P) (r y)
      (((La (scaled scale P)+Lb (scaled scale P)).comp (forward scale)) v+
        Lb (scaled scale P) ((forward scale) (W y)))) :
    let p := scaled scale P
    let S := forward scale
    let Z := (La p+Lb p) (S v)+Lb p (S (W x))
    hsSq e ((flatten (d:=d)).comp (S.comp W'))≤4*(2*(n:ℝ)+1)*
      hsSq e ((flatten (d:=d)).comp (S.comp ((ContinuousLinearMap.apply ℝ A Z).comp D'))) := by
  intro p S Z
  let D := fderiv ℝ (primitive scale P) (r x)
  let L₀ := (La p).comp S
  let L₁ := (Lb p).comp S
  let T := S.comp (D.comp (Lb p))
  have hT : ‖T‖≤1/4 := scaled_coupling scale P hR hw hb cap (r x)
  have heq : ∀ y,W y=fderiv ℝ (primitive scale P) (r y) ((L₀+L₁) v+L₁ (W y)) := hEq
  unfold hsSq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [comp_apply,apply_apply]
  have raw := derivative_equation L₀ L₁ _ W v hD hW heq (e i)
  have h : S (W' (e i)) = S (D' (e i) Z)+T (S (W' (e i))) := by
    have hraw := congrArg (fun w : A=>S w) raw
    simpa only [map_add,comp_apply,add_apply,L₀,L₁,T,Z,D] using hraw
  exact absorb_flat_energy T hT _ _ h

#print axioms scaled_coupling
#print axioms physical_scaled_jet
end
end ColdStartV13.VisitStackMixedScaledJetEnergy
