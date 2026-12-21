import ColdStartV13.VisitGainTimeSideLogRead

/-! Conditional log jets on the literal Haar fibre. A position-side
normalization constant is not differentiated. -/
namespace ColdStartV13.VisitGainTimeSideLogSpatialOrder
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeBracketNormalization (fibreMap)
open ColdStartV13.VisitNativeSideLogScore (sidePotential conditionalLog)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos)
open ColdStartV13.VisitNativeTraceRead (atom)
open ColdStartV13.FisherHeatPointwise (logDensity logDensity_contDiff)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => State d n

theorem actual (m : ℕ) (P : Measure X) [IsProbabilityMeasure P] {r : ℝ}
    (hr : 0<r) (D : A→L[ℝ]X) (j : Fin n) (a : A)
    (f : S→ℝ) (hF : ContDiff ℝ (m:WithTop ℕ∞) f) (hPos : ∀z,0<f z)
    {M : ℝ} (hM : 0<M) :
    ContDiff ℝ (m:WithTop ℕ∞) (conditionalLog P r D j a f M) := by
  let J := sidePotential P r D a
  have hJ : ContDiff ℝ (m:WithTop ℕ∞) J :=
    ((logDensity_contDiff P hr m).comp (contDiff_id.add contDiff_const)).neg
  have hA : ContDiff ℝ (m:WithTop ℕ∞) (fibreMap j a) :=
    (contDiff_fst.prodMk contDiff_const).add ((atom j).contDiff.comp contDiff_snd)
  have hV : ContDiff ℝ (m:WithTop ℕ∞) (stdDensity (E:=X)) := by
    unfold stdDensity
    have H : ContDiff ℝ (m:WithTop ℕ∞) (fun y : X=>‖y‖^2) := by
      simp_rw [←real_inner_self_eq_norm_sq]
      exact ContDiff.inner ℝ contDiff_id contDiff_id
    exact contDiff_const.mul ((H.neg.div_const 2).exp)
  have hd : ContDiff ℝ (m:WithTop ℕ∞) (fun q : X×X=>Real.exp (-J q.1)*stdDensity q.2) :=
    ((hJ.comp contDiff_fst).neg.exp).mul (hV.comp contDiff_snd)
  have hD (q : X×X) : 0<Real.exp (-J q.1)*stdDensity q.2 :=
    mul_pos (Real.exp_pos _) (stdDensity_pos _)
  have hn : ContDiff ℝ (m:WithTop ℕ∞) (fun q : X×X=>f (fibreMap j a q)/M) :=
    (hF.comp hA).div_const _
  exact (hn.div hd (fun q=>(hD q).ne')).log (fun q=>(div_pos (div_pos (hPos _) hM) (hD q)).ne')

#print axioms actual
end
end ColdStartV13.VisitGainTimeSideLogSpatialOrder
