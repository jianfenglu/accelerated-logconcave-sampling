import ColdStartV13.HeatMomentJoint
import ColdStartV13.GainCenterField

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open ColdStartV13.HeatMomentJoint ColdStartV13.GaussianConvolution
open scoped NNReal Topology

namespace ColdStartV13.GainLiftedSmooth

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

open ColdStartV13.GainPath ColdStartV13.GainFlow ColdStartV13.GainCenterField
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing

/-- The manuscript's actual augmented gain field is jointly smooth
inside the gain disk, even though its input potential is only C¹.
The smoothing radius is positive throughout the stated domain. -/
theorem lifted_gain_velocity_joint_contDiffOn {F : E→ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a => Real.exp (-F a)) (volume : Measure E))
    {r : ℝ} (hr : 0 < r) (G : ℝ→Gain)
    (n : ℕ) (hG : ContDiff ℝ ((n:WithTop ℕ∞)+1) G) :
    ContDiffOn ℝ (n:WithTop ℕ∞) (Function.uncurry (liftedVelocity (gibbs F) F r G))
      ({t | G t ∈ disk} ×ˢ Set.univ) := by
  let μ := gibbs F
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let S : Set (ℝ×State E) := {t | G t ∈ disk} ×ˢ Set.univ
  let s := fun q : ℝ×State E => r*radius (G q.1)
  let y := fun q : ℝ×State E => liftedCenter r (G q.1) q.2
  let D := fun q : ℝ×State E => deriv G q.1
  have ht (q : ℝ×State E) (hq : q ∈ S) : 0 < 1 - ((G q.1).1^2+(G q.1).2^2) :=
    sub_pos.mpr (show (G q.1).1^2+(G q.1).2^2 < 1 from hq.1)
  have hspos (q : ℝ×State E) (hq : q ∈ S) : 0 < s q :=
    mul_pos hr (Real.sqrt_pos.2 (ht q hq))
  have hG' : ContDiff ℝ (n:WithTop ℕ∞) G := hG.of_le (by simp)
  have hGrad : ContDiff ℝ (n:WithTop ℕ∞) D := hG.deriv'.comp contDiff_fst
  have hs : ContDiffOn ℝ (n:WithTop ℕ∞) s S := by
    let j := fun q : ℝ×State E => 1 - ((G q.1).1^2+(G q.1).2^2)
    have hGj : ContDiff ℝ (n:WithTop ℕ∞) j := by unfold j; fun_prop
    exact contDiffOn_const.mul (hGj.contDiffOn.sqrt (fun q hq => (ht q hq).ne'))
  have hy : ContDiff ℝ (n:WithTop ℕ∞) y := by
    simp only [y,liftedCenter_apply]
    fun_prop
  have hN := (smoothed_center_deriv_joint_contDiffOn μ n).comp
    (hs.prodMk hy.contDiffOn) (fun q hq => hspos q hq)
  let Q := fun q : ℝ×State E => gradient (smoothedPotential μ (s q)) (y q)
  have hQ : ContDiffOn ℝ (n:WithTop ℕ∞) Q S :=
    (toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn hN
  let V := fun q : ℝ×State E => ((0:E),((D q).1 • (-r • Q q),(D q).2 • (-r • Q q)))
  have hV : ContDiffOn ℝ (n:WithTop ℕ∞) V S :=
    contDiffOn_const.prodMk
      ((hGrad.fst.contDiffOn.smul (contDiffOn_const.smul hQ)).prodMk
      (hGrad.snd.contDiffOn.smul (contDiffOn_const.smul hQ)))
  refine hV.congr (fun q hq => ?_)
  have h := meanForce_eq_gradient_smoothed hF hL hZ (hspos q hq) (y q)
  change liftedVelocity (gibbs F) F r G q.1 q.2 = V q
  dsimp only [V,D,Q]
  rw [← h]
  simp [liftedVelocity,actualVelocity,pairForce,s,y,liftedCenter_apply]

end
end ColdStartV13.GainLiftedSmooth
