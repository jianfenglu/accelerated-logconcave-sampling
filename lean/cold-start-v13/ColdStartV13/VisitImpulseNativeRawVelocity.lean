import ColdStartV13.VisitImpulseNativeRawRate

namespace ColdStartV13.VisitImpulseNativeRawVelocity
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitCoefficientPhysicalChart
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitImpulseFullArrayPair
open ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitImpulseNativeNonzeroAdjoint ColdStartV13.VisitImpulseNativeFullLog
open ColdStartV13.VisitImpulseNativeRawRate ColdStartV13.VisitImpulseCompactLagMeas
open ColdStartV13.VisitImpulseJointLagContinuity ColdStartV13.VisitImpulsePhi0Frozen
open ColdStartV13.LocalZeroGainBlock
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "Op" => B→L[ℝ]B

/-- Regularity of the original ordinary clock velocity on the full
raw tape. The inverse is analytic only on the actual open-unit
operator set, not assigned smoothness on all linear maps. -/
theorem smooth (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) (t : Icc (0:ℝ) 1)
    (x : X) (i : Clock C.p) (l : List (Clock C.p)) (j : Fin (size C.p C.H)) :
    ContDiff ℝ 1 (v C hr hr₁ t x i l j) := by
  let Φ := phi0 C.frame hr hr₁ t
  let R := fun y : Tape C=>(center C.frame x i l y,pair j y)
  let J := fun a : X×B=>(fderiv ℝ Φ a).comp (ContinuousLinearMap.inr ℝ X B)
  let D := fun a : X×B=>W C hr hr₁ t a.1 a.2
  have hF (s : ℝ) (hs : 0<s) (_ : s≤1) : ContDiff ℝ 2 (C.frame.force s) :=
    scheduled_force_two C s hs
  have hΦ : ContDiff ℝ 2 Φ :=
    contDiff_snd.sub (correction_contDiff C.frame hr hr₁ t hF (by norm_num))
  have hR : ContDiff ℝ 1 R :=
    ((center_smooth C x i l).of_le (by simp)).prodMk
      ((readBlock (noise j).castSucc).contDiff.prodMk (readBlock (active j).castSucc).contDiff)
  have hJ : ContDiff ℝ 1 J :=
    (hΦ.fderiv_right (show (1:ℕ∞ω)+1≤2 by norm_num)).clm_comp contDiff_const
  have hJac (a : X×B) : J a=fderiv ℝ (fun z=>Φ (a.1,z)) a.2 :=
    (VisitImpulseJointLagContinuity.fderiv_right Φ (hΦ.differentiable (by norm_num)) a.1 a.2).symm
  obtain ⟨k,hk,hLip⟩ := scheduled_correction C hr hr₁ t
  have hInv : ContDiff ℝ 1 (fun a=>Ring.inverse (J a)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro a
    obtain ⟨_,A,hA,_,_⟩ := VisitImpulseFibreInverse.native_local C.frame hr hr₁ t
      hLip hk hF a.1 a.2
    have hu : IsUnit (J a) := by rw [hJac,←hA]; exact unit_fibre A
    obtain ⟨E,hE⟩ := hu
    have hI := contDiffAt_ringInverse (R:=Op) (n:=1) ℝ E
    rw [hE] at hI
    exact hI.comp a hJ.contDiffAt
  have hh : ∀ (s : ℝ),0<s→s≤1→ContDiff ℝ 1 (C.frame.force s) :=
    fun s hs hs' => (hF s hs hs').of_le (by norm_num)
  have hD : ContDiff ℝ 1 D := by
    unfold D W
    apply ContDiff.sum
    intro b _
    rcases b with ⟨b,k⟩
    have hf := actualForce_contDiff C.frame hr hr₁ hh one_ne_zero k
    cases b
    · exact (hf.prodMk contDiff_const).const_smul _
    · exact (contDiff_const.prodMk hf).const_smul _
  have he : v C hr hr₁ t x i l j=(fun a=>Ring.inverse (J a) (D a)) ∘ R := by
    funext y
    change Ring.inverse (fderiv ℝ (fun z=>Φ ((R y).1,z)) (R y).2) (D (R y))=
      Ring.inverse (J (R y)) (D (R y))
    rw [hJac]
  exact he.symm ▸ ((hInv.clm_apply hD).comp hR)

end
end ColdStartV13.VisitImpulseNativeRawVelocity
#print axioms ColdStartV13.VisitImpulseNativeRawVelocity.smooth
