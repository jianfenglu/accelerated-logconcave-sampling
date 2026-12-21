import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitActualNativeMomentumEnergy
import ColdStartV13.VisitStackAuxiliaryFixedLengthColumn
import ColdStartV13.VisitPositionMixedScore

/-! At the upper endpoint the canonical retained window is its own
zero-time observation. Its momentum score is the same originally
projected old score on the same filled side and chart, multiplied by
the literal completed spare. The high log's absolute kernel gain g
is kept distinct from the raw likelihood normalization precisionGain p. -/
namespace ColdStartV13.V0808GainUpperNativeMark
open Set MeasureTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (atom)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitAmbientGainPDE (mid)
open ColdStartV13.VisitActualNativeMomentumEnergy (rawRead observedMark)
open ColdStartV13.VisitActualPhaseMomentumL2 (score)
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select select_spare)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained mass retained_mass)
open scoped RealInnerProductSpace Gradient BigOperators
noncomputable section
variable {d n h grid : ℕ}
local notation "X" => Space d

/-- Definitional original VisitGainNativeSpare.momentum, without
importing the global score/flux path calculus. -/
def rawMark (k : Joint X→ℝ) (b : Fin n→ℝ) (z : State d n) : X :=
  gradient (fun o=>mid k (z.1,o)) ((lift b).adjoint z.2)

theorem normalized (k : Joint X→ℝ) (b : Fin n→ℝ) (E : State d n≃State d n)
    (p : ℝ) (hβ : precisionGain p≠0) (y : State d n) :
    rawMark k b (E.symm y)=precisionGain p • observedMark k p b E y := by
  let z := rawRead b (E.symm y)
  let F := fderiv ℝ (fun o : X=>mid k (z.1,o)) z.2
  let β := precisionGain p
  let Q := (toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
  change Q F=β • Q (β⁻¹ • F)
  rw [←map_smul,smul_smul,mul_inv_cancel₀ hβ,one_smul]

/-- The canonical high log uses one retained prior and position
offset: in applications L g is relativeJointLog for that same prior
and offset, and hTop is the exact-side donor at p=v. -/
theorem high (L : ℝ→(X×X)→ℝ) (g : ℝ) (E : State d n≃State d n)
    (a : ArraySpace n d) (j : Fin n) (k : Joint X→ℝ) (b : Fin n→ℝ)
    (p : ℝ) (hβ : precisionGain p≠0)
    (hTop : ∀ q : X×X, momScore (L (Real.exp (-(Real.log g-Real.log g))*g)) q=
      b j • rawMark k b (E.symm ((q.1,a)+atom j q.2))) :
    ∀ q : X×X, momScore (L g) q=
      (precisionGain p*b j) • observedMark k p b E ((q.1,a)+atom j q.2) := by
  intro q
  have hg : Real.exp (-(Real.log g-Real.log g))*g=g := by
    rw [sub_self,neg_zero,Real.exp_zero,one_mul]
  have hq := hTop q
  rw [hg,normalized k b E p hβ,smul_smul,mul_comm (b j) (precisionGain p)] at hq
  exact hq

/-- The original compact observed column binds the scalar to the real
full-column spare, including its actual radius normalization. -/
theorem selected (hg : 1≤grid) (ζ : Reduction grid (h+1))
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (L : ℝ→(X×X)→ℝ) (g : ℝ) (E : State d (M grid h)≃State d (M grid h))
    (a : ArraySpace (M grid h) d) (k : Joint X→ℝ) :
    let j : Fin (M grid h) := Fin.last (physicalCount grid h+size grid h)
    let b := column ζ s p
    let r := full (precisionGain p) (retained grid (h+1) ζ s) (Fin.last _)
    (∀ q : X×X, momScore (L (Real.exp (-(Real.log g-Real.log g))*g)) q=
      b j • rawMark k b (E.symm ((q.1,a)+atom j q.2))) →
    (∀ q : X×X, momScore (L g) q=r • observedMark k p b E ((q.1,a)+atom j q.2)) ∧
    ∀ q : X×X, r⁻¹ • momScore (L g) q=observedMark k p b E ((q.1,a)+atom j q.2) := by
  intro j b r hTop
  have hβp : 0<precisionGain p := by
    unfold precisionGain
    exact Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
  have hC := (VisitStackAuxiliaryFixedLengthColumn.actual (d:=d) hg ζ hs hp).1
  have hSp : precisionGain p*b j=r := by
    have hRead := (congrFun hC j).symm
    change precisionGain p*b j =
      full (precisionGain p) (retained grid (h+1) ζ s) (select j) at hRead
    simpa only [j,select_spare,r] using hRead
  have hUpper (q : X×X) : momScore (L g) q=
      r • observedMark k p b E ((q.1,a)+atom j q.2) := by
    rw [←hSp]
    exact high L g E a j k b p hβp.ne' hTop q
  have hMass : mass (retained grid (h+1) ζ s)≤1/128 :=
    (retained_mass hg ζ s).trans
      (by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2),hs.1,hs.2])
  have hβ₂ : (1:ℝ)/2≤(precisionGain p)^2 := by
    unfold precisionGain
    rw [Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]
    exact (le_div_iff₀ (by linarith : 0<1+p)).2 (by linarith)
  have hr : 0<r := by
    have he : 0 < (precisionGain p)^2-mass (retained grid (h+1) ζ s) := by linarith
    simpa only [r,full,Fin.lastCases_last] using (Real.sqrt_pos.mpr he)
  refine ⟨hUpper,?_⟩
  intro q
  rw [hUpper q,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]

end
end ColdStartV13.V0808GainUpperNativeMark
#assert_standard_axioms ColdStartV13.V0808GainUpperNativeMark.normalized
#assert_standard_axioms ColdStartV13.V0808GainUpperNativeMark.high
#assert_standard_axioms ColdStartV13.V0808GainUpperNativeMark.selected
#print axioms ColdStartV13.V0808GainUpperNativeMark.selected
