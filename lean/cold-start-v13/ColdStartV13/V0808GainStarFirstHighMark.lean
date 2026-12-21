import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarPaidDisplacement
import ColdStartV13.VisitStackAuxiliaryBPTransverseColumn

/-! Sharp qualitative independent first-mark high square price. Both
terms are the established same-chart physical costs: plain W and the
inverse physical radius on the array part of the lag. -/
namespace ColdStartV13.V0808GainStarFirstHighMark
open ContinuousLinearMap MeasureTheory ProbabilityTheory Set
open VisitArrayConditioning VisitNativeAncestralDensity
open VisitPhysicalDiagonalMark (scale weighted_read)
open VisitStackAuxiliaryBPTransverseColumn (lift_norm_one)
open VisitStackWholeTreePhysicalRadius (physicalRadius bounds)
open V0808GainNormalizedAngularMarks (physical hMatrix wMatrix)
open VisitNativeArrayBilinear (G)
open VisitActualAngularMixed (Z correction)
open VisitNativeTranslatedReference (ref)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (raw)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitSparePhysical (precisionGain)
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs physical_mass)
open VisitCoefficientPhysicalPath (mass retained retained_mass tangent)
open V0808GainNativeTangents (compactPath db)
open V0808UniformGainColumn (scaledReduction uniformRetained uniformDirection)
open V0808GainUniformPhysicalTangent (test test_mass)
open VisitJointPhaseWhite (Joint)
open scoped ContDiff ENNReal BigOperators
noncomputable section

/-- Algebraic receiver on exactly the weighted diagonal. Both vectors
are priced on the same lower or high observation; this test inequalities
uses no curvature or entropy estimate. -/
theorem square {n d : ℕ} (η v ρ : Fin (n+1)→ℝ) (hρ : ∀i,ρ i≠0)
    (hρ₁ : ∀i,|ρ i|≤1) (hη : ∑i,(η i)^2≤1) (hv : ∑i,(v i)^2≤1)
    (W H : ArraySpace (n+1) d) :
    let R := scale (d:=d) ρ hρ
    ‖(lift η).adjoint W+(lift v).adjoint H‖^2≤2*(‖W‖^2+‖R.symm H‖^2) := by
  intro R
  have hWeighted : ∑i,(ρ i*v i)^2≤1 := by
    refine le_trans (Finset.sum_le_sum fun i _=>?_ ) hv
    rw [mul_pow]
    have hs : (ρ i)^2≤1 := by
      rw [←sq_abs (ρ i)]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hρ₁ i) 2).trans_eq (by norm_num)
    exact mul_le_of_le_one_left (sq_nonneg _) hs
  have hW : ‖(lift η).adjoint W‖≤‖W‖ := by
    exact ((lift η).adjoint.le_opNorm W).trans
      (by rw [ContinuousLinearMap.adjoint.norm_map];exact mul_le_of_le_one_left (norm_nonneg _) (lift_norm_one η hη))
  have hRead : (lift v).adjoint H=(lift (fun i=>ρ i*v i)).adjoint (R.symm H) := by
    have hh := weighted_read ρ hρ v (R.symm H)
    change (lift v).adjoint (R (R.symm H))=_ at hh
    rw [R.apply_symm_apply] at hh
    exact hh
  have hH : ‖(lift v).adjoint H‖≤‖R.symm H‖ := by
    rw [hRead]
    exact ((lift (fun i=>ρ i*v i)).adjoint.le_opNorm (R.symm H)).trans
      (by rw [ContinuousLinearMap.adjoint.norm_map];exact mul_le_of_le_one_left (norm_nonneg _) (lift_norm_one _ hWeighted))
  have hSum := (norm_add_le ((lift η).adjoint W) ((lift v).adjoint H)).trans (add_le_add hW hH)
  exact (pow_le_pow_left₀ (norm_nonneg _) hSum 2).trans
    (by nlinarith only [sq_nonneg (‖W‖-‖R.symm H‖)])

variable {d h : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) h)
local notation "A" C:max => ArraySpace (M (Data.p C) h) d

/-- Upper and shifted-tail first mark bound at the very same compact
auxiliary-gain point. The comparison terms are exactly those in the
verified StarAv and original full-tree W bounds. -/
theorem actual (C : Data d) (ζ : Reduction C.p (h+1))
    (E : S C≃S C) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hX : ∀y,(E y).1=y.1) (μ : Measure X) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0<r)
    (D : A C→L[ℝ]X)
    (hD : ∀z,D (VisitNativeTraceRead.atom (Fin.last (physicalCount C.p h+size C.p h)) z).2=0)
    (hRead : ∀y,VisitNativeTraceRead.peek (Fin.last (physicalCount C.p h+size C.p h)) (E y)=
      VisitNativeTraceRead.peek (Fin.last (physicalCount C.p h+size C.p h)) y)
    (hShift : ∀y z,E (y+VisitNativeTraceRead.atom (Fin.last (physicalCount C.p h+size C.p h)) z)=
      E y+VisitNativeTraceRead.atom (Fin.last (physicalCount C.p h+size C.p h)) z)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hK : ∀u,0<k u)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (θ : Icc (0:ℝ) 1) (y : S C) :
    let β := precisionGain p
    let b := compactPath (h:=h) p (uniformRetained ζ s) θ
    let t := db p (tangent β (uniformRetained ζ s θ) (uniformDirection ζ s))
    let H := G (fun y=>Real.log (obs E (raw k b) y/ref μ r D y)) y-lift b (Z k b E y)
    let W := correction k b t E y
    let R := scale (d:=d) (physicalRadius C.q (p:=C.p) (h:=h)) (fun i=>(bounds C.frame i).1.ne')
    ‖β • ((lift b).adjoint W+(lift t).adjoint H)‖^2≤2*(‖W‖^2+‖R.symm H‖^2) := by
  intro β b t H W R
  let j := Fin.last (physicalCount C.p h+size C.p h)
  let η := physical j β b
  let v := physical j β t
  let z := observedMark k p b E y
  let B := VisitNativeArrayAffineScore.offset μ r D E y
  have hβ : β≠0 := (Real.sqrt_pos.mpr (div_pos (by linarith : 0<p) (by linarith : 0<1+p))).ne'
  obtain ⟨hH,hW,h₁,_⟩ :=
    V0808GainNormalizedAngularMarks.actual μ hr D (0 : A C→L[ℝ] A C)
      E hE hI hX j hD hRead hShift k hk hK b t p hβ y
  change H=hMatrix E η y z+B at hH
  change W=wMatrix E v y z at hW
  change β • ((lift b).adjoint W+(lift t).adjoint H)=
    ((lift η).adjoint.comp (wMatrix E v y)+(lift v).adjoint.comp (hMatrix E η y)) z+(lift v).adjoint B at h₁
  have he : β • ((lift b).adjoint W+(lift t).adjoint H)=(lift η).adjoint W+(lift v).adjoint H := by
    rw [h₁,hH,hW,map_add]
    simp only [add_apply,comp_apply,add_assoc]
  have hb : b=column (scaledReduction ζ θ) s p := (V0808GainNativeTangents.auxiliary C.p1 ζ hs hp θ).2.1
  have hη : ∑i,(η i)^2≤1 := by
    change ∑i,(physical j β b i)^2≤1
    rw [hb,V0808GainFixedPhysicalColumns.compact _ _ hp,Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc,Fin.snoc_last,zero_pow (by decide : (2:ℕ)≠0),add_zero]
    change mass (physicalCoeffs (scaledReduction ζ θ) s)≤1
    rw [physical_mass]
    exact (retained_mass C.p1 _ s).trans
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.1 hs.2 2) (by norm_num : 0≤(2:ℝ))).trans (by norm_num))
  have hv : ∑i,(v i)^2≤1 := by
    have htest := V0808GainFixedPhysicalColumns.actual (uniformRetained ζ s θ) (uniformDirection ζ s) hp
    change physical j β t=Fin.snoc
      (fun i=>uniformDirection ζ s (VisitStackAuxiliaryTreeRestriction.body (p:=C.p) (h:=h) i)) 0 at htest
    have hv₀ : v=test ζ s := by
      change physical j β t=_
      rw [htest]
      unfold test
      congr 1
    rw [hv₀]
    exact (test_mass C.p1 ζ s).trans ((pow_le_pow_left₀ hs.1 hs.2 2).trans (by norm_num))
  rw [he]
  exact square η v (physicalRadius C.q) (fun i=>(bounds C.frame i).1.ne')
    (fun i=>by rw [abs_of_pos (bounds C.frame i).1];exact (bounds C.frame i).2) hη hv W H

end
end ColdStartV13.V0808GainStarFirstHighMark
#assert_standard_axioms ColdStartV13.V0808GainStarFirstHighMark.square
#assert_standard_axioms ColdStartV13.V0808GainStarFirstHighMark.actual
#print axioms ColdStartV13.V0808GainStarFirstHighMark.actual
