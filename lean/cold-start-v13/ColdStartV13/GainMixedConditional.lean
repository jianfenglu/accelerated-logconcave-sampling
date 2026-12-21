import ColdStartV13.GainMixedGain
import ColdStartV13.GainAngularL2

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology NNReal
open ColdStartV13.GainMixedGain ColdStartV13.GainAngleRead ColdStartV13.GainAngleFlow
open ColdStartV13.GainAngularL2 (stdGaussian_inner_square)
open ColdStartV13.GainActualForwardClock ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing

namespace ColdStartV13.GainMixedConditional

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : NormedAddCommGroup ((ℝ×E)→L[ℝ]E) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ ((ℝ×E)→L[ℝ]E) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E→L[ℝ]E) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E→L[ℝ]E) := ContinuousLinearMap.toNormedSpace

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
def gainSlopeLin (A : ℝ→ℝ→E→E→E) (f : ℝ→E→E) (r t : ℝ) (x w : E) : E→L[ℝ]E :=
  let ρ := r*Real.sqrt (1-t^2)
  let y := x+(r*t) • A t 0 x w
  let dρ := -r*t/Real.sqrt (1-t^2)
  let dy := r • A t 0 x w+(r*t) • (-r • f ρ y)
  let J := fderiv ℝ (fun x' => A t 0 x' w) x
  let B := ContinuousLinearMap.id ℝ E+(r*t) • J
  let dB := r • J+(r*t) • (-r • (fderiv ℝ (f ρ) y).comp B)
  let F := Function.uncurry f
  let I := ContinuousLinearMap.inr ℝ ℝ E
  r • ((fderiv ℝ (fderiv ℝ F) (ρ,y) (dρ,dy)).comp (I.comp B) +
    (fderiv ℝ F (ρ,y)).comp (I.comp dB))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem gainSlopeLin_eq (A : ℝ→ℝ→E→E→E) (f : ℝ→E→E) (r t : ℝ) (x w g : E) :
    gainSlopeLin A f r t x w g = gainSlopeJet A f r t x w g := rfl

/-- Exact conditional tested second moment of a nonzero-gain mixed jet,
given the horizontal Gaussian row. No dimension factor is introduced
by integrating the fresh vertical Gaussian source. -/
theorem conditional_mixed_gain_square
    (A : ℝ→ℝ→E→E→E) (f : ℝ→E→E)
    {r s b : ℝ} (hr : 0 < r) (hs : 0 < s) (hs1 : s < 1) (hb : s < b)
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set E)))
    (hA : ContDiffOn ℝ 1 (fun p : AngleState E => A p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Ioo (-b) b ×ˢ (univ : Set (ℝ×(E×E)))))
    (hA₀ : ∀ θ x w, A 0 θ x w = w)
    (he : ∀ t ∈ Icc 0 s, ∀ θ x w, A t (-θ) x w = A t θ x w)
    (a : ℝ≥0) (hF : ∀ t ∈ Icc 0 s, LipschitzWith a (f (r*Real.sqrt (1-t^2))))
    (hODE : ∀ t ∈ Icc 0 s, ∀ x w, HasDerivWithinAt (fun u => A u 0 x w)
      (-r • f (r*Real.sqrt (1-t^2)) (x+(r*t) • A t 0 x w)) (Icc 0 s) t)
    (x w v : E) (t : ℝ) (ht : t ∈ Icc 0 s) :
    let D := fun g : E => derivWithin (fun u => deriv (orderedForce A f r x w g u) 0) (Icc 0 s) t
    (∫ g, (inner ℝ v (D g))^2 ∂stdGaussian E) =
      ‖ContinuousLinearMap.adjoint (gainSlopeLin A f r t x w) v‖^2 := by
  intro D
  let L := gainSlopeLin A f r t x w
  have hD (g : E) : D g = L g := by
    have h := ordered_force_mixedGain A f hr hs hs1 hb hf hA hA₀ he a hF hODE x w g t ht
    exact (h.derivWithin (uniqueDiffOn_Icc hs _ ht)).trans (gainSlopeLin_eq A f r t x w g).symm
  have hE (g : E) : inner ℝ v (D g) = inner ℝ (ContinuousLinearMap.adjoint L v) g := by
    rw [hD]
    exact (real_inner_comm (L g) v).trans
      ((L.adjoint_inner_right g v).symm.trans (real_inner_comm _ g))
  simp_rw [hE]
  exact stdGaussian_inner_square (ContinuousLinearMap.adjoint L v)

set_option maxHeartbeats 1000000 in
/-- Conditional tested Gaussian formula for the actual normalized source.
The witness is the same even-angle physical ODE used to read the local clock. -/
theorem v13_actual_conditional_mixedGain_square {U : E→ℝ} {κ a r s : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (hs : 0 < s) (hs1 : s < 1) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F
    ∃ e b : ℝ, 0 < e ∧ s < b ∧
      ∃ A : ℝ→ℝ→E→E→E,
        (∀ θ x w, A 0 θ x w = w) ∧
        (∀ t ∈ Ioo (-b) b, ∀ θ, |θ| ≤ e → ∀ x w,
          HasDerivAt (fun v => A v θ x w)
            (-r • f (r*Real.sqrt (1-t^2-θ^2)) (x+(r*t) • A t θ x w)) t) ∧
        ∀ x w v : E, ∀ t ∈ Icc 0 s,
          let D := fun g : E => derivWithin (fun u => deriv (orderedForce A f r x w g u) 0) (Icc 0 s) t
          (∫ g, (inner ℝ v (D g))^2 ∂stdGaussian E) =
            ‖ContinuousLinearMap.adjoint (gainSlopeLin A f r t x w) v‖^2 := by
  intro F f
  let K : ℝ≥0 := ⟨a,ha.le⟩
  have hf : ContDiffOn ℝ 2 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set E)) :=
    actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 2
  have hf₁ := hf.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  have hK (q : ℝ) (hq : 0 < q) (hqr : q ≤ r) : LipschitzWith K (f q) :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode q hq (hqr.trans hr1)
  obtain ⟨e,b,hE,hb,A,hA,hA₀,he,hPos,hO⟩ := smooth_even_angle_flow hr hs hs1 f hf₁ K hK
  have ht' (t : ℝ) (ht : t ∈ Icc 0 s) : t ∈ Ioo (-b) b :=
    ⟨by linarith [ht.1],ht.2.trans_lt hb⟩
  have hz : |(0:ℝ)| ≤ e := by simpa using hE.le
  have hLipA (t : ℝ) (ht : t ∈ Icc 0 s) : LipschitzWith K (f (r*Real.sqrt (1-t^2))) := by
    have h := hPos t (ht' t ht) 0 hz
    simp only [zero_pow (by decide : 2 ≠ 0),sub_zero] at h
    exact hK _ (mul_pos hr (Real.sqrt_pos.mpr h))
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr (by nlinarith : 1-t^2 ≤ 1)) hr.le).trans_eq (mul_one _))
  have hODE (t : ℝ) (ht : t ∈ Icc 0 s) (x w : E) : HasDerivWithinAt (fun u => A u 0 x w)
      (-r • f (r*Real.sqrt (1-t^2)) (x+(r*t) • A t 0 x w)) (Icc 0 s) t := by
    simpa using (hO t (ht' t ht) 0 hz x w).hasDerivWithinAt (s:=Icc 0 s)
  refine ⟨e,b,hE,hb,A,hA₀,hO,fun x w v t ht => ?_⟩
  exact conditional_mixed_gain_square A f hr hs hs1 hb hf hA hA₀ he K hLipA hODE x w v t ht

end
end ColdStartV13.GainMixedConditional
