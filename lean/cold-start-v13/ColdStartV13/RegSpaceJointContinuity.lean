import ColdStartV13.RegSpaceForceIdentity
import ColdStartV13.HeatMomentJoint

/-!
# Positive-width continuity of every actual spatial force jet
-/

namespace ColdStartV13.RegSpaceJointContinuity

open Filter Set MeasureTheory InnerProductSpace
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature
open ColdStartV13.HeatMomentJoint ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.ImplicitRowTaylor
open scoped ContDiff Topology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- All spatial restrictions of the actual joint Fréchet 
derivatives on the positive-width domain. -/
theorem iteratedFDeriv_fiber (G : ℝ×E→F) (n : ℕ)
    (hG : ContDiffOn ℝ n G (positiveVariance E)) (q : ℝ×E) (hq : q∈positiveVariance E) :
    iteratedFDeriv ℝ n (fun y=>G (q.1,y)) q.2 =
      (iteratedFDerivWithin ℝ n G (positiveVariance E) q).compContinuousLinearMap
        (fun _=>ContinuousLinearMap.inr ℝ ℝ E) := by
  let S := positiveVariance E
  let p := (q.1,(0:E))
  let U := (fun u : ℝ×E=>p+u) ⁻¹' S
  let L := ContinuousLinearMap.inr ℝ ℝ E
  let G₁ := fun u : ℝ×E=>G (p+u)
  have hS : IsOpen S := isOpen_lt continuous_const continuous_fst
  have hU : IsOpen U := hS.preimage (continuous_const.add continuous_id)
  have hg₁ : ContDiffOn ℝ n G₁ U := hG.comp
    ((contDiff_const.add contDiff_id).contDiffOn) (fun _ h=>h)
  have hx : L q.2∈U := by simpa [U,L,p] using hq
  have hP : L ⁻¹' U=Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    change 0<q.1+(L z).1
    simpa [L] using (show 0<q.1 from hq)
  have hh := L.iteratedFDerivWithin_comp_right hg₁ hU.uniqueDiffOn (hU.preimage L.continuous).uniqueDiffOn hx (i:=n) (by simp : (n:ℕ∞ω)≤n)
  have hqeq : p+L q.2=q := by ext <;> simp [p,L]
  have hg₁a : ContDiffAt ℝ n G₁ (L q.2) := (hg₁ _ hx).contDiffAt (hU.mem_nhds hx)
  have hgₐ : ContDiffAt ℝ n G q := (hG q hq).contDiffAt (hS.mem_nhds hq)
  rw [hP,iteratedFDerivWithin_univ,
    iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn hg₁a hx] at hh
  rw [show iteratedFDeriv ℝ n G₁ (L q.2) = iteratedFDeriv ℝ n G (p+L q.2) from
    iteratedFDeriv_comp_add_left n p (L q.2),hqeq,
    ← iteratedFDerivWithin_eq_iteratedFDeriv hS.uniqueDiffOn hgₐ hq] at hh
  have hmap : G₁ ∘ L = fun y=>G (q.1,y) := by
    funext y
    simp [G₁,L,p]
  rw [hmap] at hh
  exact hh

/-- Continuity of spatial jets as both the positive radius and the
center vary, in full operator norm. -/
theorem jet_fiber_continuousOn (G : ℝ×E→F) (n : ℕ)
    (hG : ContDiffOn ℝ n G (positiveVariance E)) :
    ContinuousOn (fun q : ℝ×E=>jet (fun y=>G (q.1,y)) q.2 n) (positiveVariance E) := by
  let S := positiveVariance E
  let C := ContinuousMultilinearMap.compContinuousLinearMapL (F:=F)
    (fun _ : Fin n=>ContinuousLinearMap.inr ℝ ℝ E)
  have hS : IsOpen S := isOpen_lt continuous_const continuous_fst
  have hd := hG.continuousOn_iteratedFDerivWithin (by simp : (n:ℕ∞ω)≤n) hS.uniqueDiffOn
  have hB := (C.continuous.comp_continuousOn hd).const_smul ((n.factorial:ℝ)⁻¹)
  refine hB.congr (fun q hq=>?_ )
  simp only [jet,iteratedFDeriv_fiber G n hG q hq,C]
  rfl

variable {ι : Type*} [Fintype ι]

/-- The actual positive-width Gibbs posterior force is jointly
smooth to every finite order, not merely fiberwise analytic. -/
theorem posteriorForce_joint_contDiffOn (U : V ι→ℝ)
    (hZ : Integrable (fun z=>Real.exp (-U z)) volume) (n : ℕ) :
    ContDiffOn ℝ n (fun q : ℝ×V ι=>posteriorForce U q.1 q.2) (positiveVariance (V ι)) := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hZ
  exact (toDual ℝ (V ι)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (smoothed_center_deriv_joint_contDiffOn (gibbs U) n)

set_option maxHeartbeats 500000 in
/-- Specialization of simultaneous radius/center continuity to
the normalized true Fréchet coefficients of the actual force. -/
theorem posteriorForce_jet_joint_continuousOn (U : V ι→ℝ)
    (hZ : Integrable (fun z=>Real.exp (-U z)) volume) (n : ℕ) :
    ContinuousOn (fun q : ℝ×V ι=>jet (posteriorForce U q.1) q.2 n)
      (positiveVariance (V ι)) :=
  jet_fiber_continuousOn (fun q : ℝ×V ι=>posteriorForce U q.1 q.2) n
    (posteriorForce_joint_contDiffOn U hZ n)

end
end ColdStartV13.RegSpaceJointContinuity
