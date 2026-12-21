import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808ClosedNativeProduct

/-! Joint continuous geometric factors of the original native clock.
Only the unphysical time parameter is clipped; on the closed true
clock these are exactly the inverse Jacobian and the fixed-reference
part of the pulled score covector. -/
namespace ColdStartV13.V0808ClosedClockGeometry
open Set ContinuousLinearMap MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0808ClosedNativeChart (slice)
open ColdStartV13.V0808ClosedNativeProduct (joint)
open ColdStartV13.V0808ClosedNativeReference (logRef)
open ColdStartV13.V0808ClosedClockCovector (preLog pre_smooth jac_smooth)
open ColdStartV13.VisitTimeChartJacobi (jac jac_slice)
open ColdStartV13.VisitChartDivergence (pointwise_inverse)
open ColdStartV13.VisitChartContinuity (det_inverse)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "S" => X×ArraySpace (n+1) d

def cut (t : ℝ) : ℝ := max 0 (min (1/2) t)
theorem cut_mem (t : ℝ) : cut t∈Icc (0:ℝ) (1/2) :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem cut_on {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) : cut t=t := by
  unfold cut
  rw [min_eq_right ht.2,max_eq_right ht.1]

def shape (C : Data d) (z : ℝ×S) : S→L[ℝ]S :=
  Ring.inverse (jac (joint (n:=n) C) (cut z.1) z.2)

def shift (C : Data d) (P : Measure X) (z : ℝ×S) : (ℝ×S)→L[ℝ]ℝ :=
  fderiv ℝ (preLog (joint (n:=n) C) (fun _=>1) (logRef P)) (cut z.1,z.2)

theorem regular_jac (C : Data d) (z : ℝ×S) (hz : z.1∈Icc (0:ℝ) (1/2)) :
    IsUnit (jac (joint (n:=n) C) z.1 z.2) ∧ (jac (joint (n:=n) C) z.1 z.2).det≠0 := by
  let T := joint (n:=n) C
  let J := fun p : ℝ×S=>jac T p.1 p.2
  have hT : ContDiff ℝ 3 T := V0808ClosedNativeMotion.actual C
  obtain ⟨e,hE⟩ := V0808ClosedNativeChart.smooth (n:=n) C
  obtain ⟨he,hs,hi⟩ := hE z.1 hz
  have h₁ := hs.differentiable (by norm_num)
  have h₂ := hi.differentiable (by norm_num)
  have hEq : fderiv ℝ (e z.1) z.2=J z := by
    rw [show (e z.1 : S→S)=(fun y=>T (z.1,y)) from funext he]
    exact jac_slice (hT.differentiable (by norm_num)) z.1 z.2
  obtain ⟨hL,hR⟩ := pointwise_inverse (e z.1) h₁ h₂ z.2
  rw [hEq] at hL hR
  let U : (S→L[ℝ]S)ˣ := ⟨J z,fderiv ℝ (e z.1).symm (e z.1 z.2),hL,hR⟩
  have hDet := (det_inverse h₁ h₂ z.2).1
  rw [hEq] at hDet
  exact ⟨⟨U,rfl⟩,hDet⟩

theorem actual (C : Data d) (P : Measure X) [IsProbabilityMeasure P] :
    Continuous (shape (n:=n) C) ∧ Continuous (shift (n:=n) C P) := by
  let T := joint (n:=n) C
  let J := fun p : ℝ×S=>jac T p.1 p.2
  let W := Icc (0:ℝ) (1/2) ×ˢ (univ : Set S)
  let Q := fun p : ℝ×S=>(cut p.1,p.2)
  have hQ : Continuous Q := ((continuous_const.max
    (continuous_const.min continuous_id)).comp continuous_fst).prodMk continuous_snd
  have hQm : MapsTo Q univ W := fun p _=>⟨cut_mem p.1,mem_univ _⟩
  have hT : ContDiff ℝ 3 T := V0808ClosedNativeMotion.actual C
  have hJC := (jac_smooth T hT).continuous
  have hI : ContinuousOn (fun z=>Ring.inverse (J z)) W := by
    intro z hz
    obtain ⟨u,hu⟩ := (regular_jac C z hz.1).1
    have hInv : ContinuousAt (Ring.inverse : (S→L[ℝ]S)→(S→L[ℝ]S)) (J z) := by
      change (u : S→L[ℝ]S) = J z at hu
      rw [← hu]
      exact NormedRing.inverse_continuousAt u
    exact (hInv.comp' hJC.continuousAt).continuousWithinAt
  have hR : ContinuousOn (fderiv ℝ (preLog T (fun _=>1) (logRef P))) W := by
    intro z hz
    have h := pre_smooth T hT (fun _=>1) contDiff_const (fun _=>zero_lt_one)
      (logRef P) z (regular_jac C z hz.1).2 (V0808ClosedNativeReference.actual P z.1 hz.1 (T z))
    exact ((h.fderiv_right (m:=1) (by norm_num)).continuousAt).continuousWithinAt
  exact ⟨continuousOn_univ.mp (hI.comp hQ.continuousOn hQm),
    continuousOn_univ.mp (hR.comp hQ.continuousOn hQm)⟩

theorem combine (C : Data d) (P : Measure X) [IsProbabilityMeasure P]
    (f : S→ℝ) (hf : ContDiff ℝ 2 f) (hfP : ∀y,0<f y)
    (u : S) (z : ℝ×S) (hz : z.1∈Icc (0:ℝ) (1/2)) :
    V0808ClosedClockCovector.covector (joint C) f (logRef P) u z =
      (shift C P z) (0,(shape C z) u)+
        fderiv ℝ (Real.log ∘ f) z.2 ((shape C z) u) := by
  let T := joint (n:=n) C
  let L := preLog T (fun _=>1) (logRef P)
  have hT : ContDiff ℝ 3 T := V0808ClosedNativeMotion.actual C
  have hL := (pre_smooth T hT (fun _=>1) contDiff_const (fun _=>zero_lt_one)
    (logRef P) z (regular_jac C z hz).2 (V0808ClosedNativeReference.actual P z.1 hz (T z))).differentiableAt
      (by norm_num)
  have hf' := ((hf.log (fun y=>(hfP y).ne')).differentiable (by norm_num) z.2).hasFDerivAt.comp
    z (snd ℝ ℝ S).hasFDerivAt
  have hEq : preLog T f (logRef P)=(fun r : ℝ×S=>L r+Real.log (f r.2)) := by
    funext r
    unfold L preLog
    rw [Real.log_one]
    ring
  unfold V0808ClosedClockCovector.covector shape shift
  simp only [cut_on hz]
  change fderiv ℝ (preLog T f (logRef P)) z (0,(Ring.inverse (jac T z.1 z.2)) u)=_
  rw [hEq]
  change (fderiv ℝ ((preLog T (fun _=>1) (logRef P)) + ((fun x : S=>Real.log (f x)) ∘ Prod.snd)) z) (0,(Ring.inverse (jac T z.1 z.2)) u)=_
  rw [(hL.hasFDerivAt.add hf').fderiv]
  rfl

end
end ColdStartV13.V0808ClosedClockGeometry

#assert_standard_axioms ColdStartV13.V0808ClosedClockGeometry.actual
#print axioms ColdStartV13.V0808ClosedClockGeometry.actual
#assert_standard_axioms ColdStartV13.V0808ClosedClockGeometry.regular_jac
#print axioms ColdStartV13.V0808ClosedClockGeometry.regular_jac
#assert_standard_axioms ColdStartV13.V0808ClosedClockGeometry.combine
#print axioms ColdStartV13.V0808ClosedClockGeometry.combine
