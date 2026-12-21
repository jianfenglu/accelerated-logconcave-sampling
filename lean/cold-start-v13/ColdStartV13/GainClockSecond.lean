import ColdStartV13.GainClockJets

/-! The second exact skew-clock jet is a constant plus a quadratic form in
the spare Gaussian row. No coordinatewise derivative approximation is used. -/

namespace ColdStartV13.GainClockSecond

open ColdStartV13.GainClockJets
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The manuscript's skew velocity has an affine split between the two rows. -/
def skewVelocity (δ : ℝ) (M : E→E→L[ℝ]E) (B : E→E) (p : E×E) : E×E :=
  δ • (M p.1 p.2, B p.1)

/-- Genuine second-clock expression, separating the quadratic spare-row
mark from the deterministic drift conditional on the first row. -/
def skewAcceleration (δ : ℝ) (M : E→E→L[ℝ]E) (B Q : E→E) (p : E×E) : E :=
  δ^2 • ((fderiv ℝ (fderiv ℝ Q) p.1 (M p.1 p.2)) (M p.1 p.2) +
    fderiv ℝ Q p.1 (fderiv ℝ M p.1 (M p.1 p.2) p.2 + M p.1 (B p.1)))

theorem skew_first_clockJet (δ : ℝ) (M : E→E→L[ℝ]E) (B Q : E→E)
    (hQ : Differentiable ℝ Q) (p : E×E) :
    clockJet (skewVelocity δ M B) (fun z => Q z.1) 1 p =
      δ • fderiv ℝ Q p.1 (M p.1 p.2) := by
  let π := ContinuousLinearMap.fst ℝ E E
  have hd := (hQ p.1).hasFDerivAt.comp p π.hasFDerivAt
  change fderiv ℝ (Q ∘ Prod.fst) p (δ • (M p.1 p.2,B p.1)) = _
  rw [hd.fderiv,ContinuousLinearMap.comp_apply,map_smul,map_smul]
  rfl

theorem skew_second_clockJet (δ : ℝ) (M : E→E→L[ℝ]E) (B Q : E→E)
    (hM : ContDiff ℝ 1 M) (hQ : ContDiff ℝ 2 Q) (p : E×E) :
    clockJet (skewVelocity δ M B) (fun z => Q z.1) 2 p = skewAcceleration δ M B Q p := by
  let π₁ := ContinuousLinearMap.fst ℝ E E
  let π₂ := ContinuousLinearMap.snd ℝ E E
  let V := skewVelocity δ M B
  have hFirst : clockJet V (fun z => Q z.1) 1 =
      fun z : E×E => δ • fderiv ℝ Q z.1 (M z.1 z.2) :=
    funext (skew_first_clockJet δ M B Q (hQ.differentiable (by norm_num)))
  have hD : Differentiable ℝ (fderiv ℝ Q) :=
    (hQ.fderiv_right (m:=1) (by norm_num)).differentiable one_ne_zero
  have hP := ((hD p.1).hasFDerivAt.comp p π₁.hasFDerivAt)
  have hR := ((hM.differentiable one_ne_zero p.1).hasFDerivAt.comp p π₁.hasFDerivAt)
  have hK := hR.clm_apply π₂.hasFDerivAt
  have hF := (hP.clm_apply hK).const_smul δ
  change fderiv ℝ (clockJet V (fun z => Q z.1) 1) p (V p) = _
  rw [hFirst]
  change fderiv ℝ (δ • (fun z : E×E => (fderiv ℝ Q ∘ Prod.fst) z ((M ∘ Prod.fst) z (π₂ z)))) p (V p) = _
  rw [hF.fderiv]
  simp only [V,skewVelocity,skewAcceleration,smul_apply,add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    Function.comp_apply,π₁,π₂,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',
    map_smul,smul_add,smul_smul,pow_two]
  abel

end
end ColdStartV13.GainClockSecond
