import ColdStartV13.V0808GainChronologicalCurvatureField
import ColdStartV13.V0808GainChronologicalLengthRate
import ColdStartV13.V0808GainChronologicalUniformRate
import ColdStartV13.V0808GainChronologicalDirectRateRead
import ColdStartV13.V0808GainChronologicalDirectObserved
import ColdStartV13.V0808GainChronologicalMixedWindowRead
import ColdStartV13.V0808AuxUniformNativeGeometry
import ColdStartV13.StandardAxiomAudit

/-! Literal decomposition of the original chronological length and
auxiliary sign-preserving angular rates, before integration. For both
rates the coefficient is exactly the selected row's overlap; LeadAll
identifies it as τ+δ and s·δ. The signed Hessian and two actual mixed
terms have the same sign and normalization as their separate bills. -/
namespace ColdStartV13.V0808GainChronologicalFullRateSplit
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitNativeTraceRead (peek atom)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitNativePairAdjoints (dir)
open ColdStartV13.VisitFiniteSparePair (Sdir)
open ColdStartV13.VisitActualAngularMixed (Z correction)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw full)
open ColdStartV13.VisitChartDivergence (push)
open ColdStartV13.VisitTranslatedReferenceHessian (center hess)
open ColdStartV13.V0808PaidGainHessian (prior root root_geometry)
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open scoped RealInnerProductSpace ContDiff BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "A" n:max => ArraySpace n d
local notation "S" n:max => State d n
local notation "N" C:max => physicalCount (Data.p C) h+size (Data.p C) h


open ClockScheduledRetainedColumn (Reduction Total bare)
open VisitCoefficientPhysicalPath (retained tangent)
open V0808UniformGainColumn (uniformRetained uniformDirection scaledReduction)
open V0808GainChronologicalMixedMarks (direction)
open V0808GainNativeTangents (compactPath normalization db)
open V0808GainChronologicalSideFrames (testedVector)
open V0808GainChronologicalMixedWindowRead (payOne payTwo)
open V0808GainChronologicalDirectObserved (native)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement)
open VisitFiniteSparePair (Xdir)
open VisitStackAuxiliaryTreeRestriction (select)
open VisitJointPairAdjoint (bil)
open private perpendicular from ColdStartV13.V0808GainChronologicalLengthRate
local notation "J" C:max => Fin.last (N C)
set_option maxHeartbeats 1800000

theorem bind (C : Data d) (ζ : Reduction C.p (h+1)) (u : Fin (Total C.p (h+1))→ℝ)
    {s v ρ : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hv : 10≤v) (hρ : 0<ρ) (hρ₁ : ρ≤1)
    (E : S (M C.p h)≃S (M C.p h)) (c : Fin (M C.p h)→ℝ)
    (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm) (hX : ∀y,(E y).1=y.1)
    (hSp : ∀y,peek (J C) (E y)=peek (J C) y)
    (hShift : ∀y z,E (y+atom (J C) z)=E y+atom (J C) z)
    (hD : ∀z,(lift (d:=d) c).adjoint (atom (J C) z).2=0)
    (R I : A (M C.p h)→L[ℝ]A (M C.p h)) (hR : R.adjoint.comp I=ContinuousLinearMap.id ℝ _)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y)
    (y : S (M C.p h)) :
    let b := column ζ s v
    let w := direction ζ u s v
    let D := (lift (d:=d) c).adjoint
    let P := prior C
    let α := (precisionGain v*b (J C))⁻¹
    let L := fun y=>Real.log (obs E (raw k b) y/ref P (ρ^2) D y)
    let W := push E (full k b w)
    let κ := ∑i,c i*(precisionGain v*w i)
    ((∑i : Fin (M C.p h), b i*w i)=0) →
    (∑i : Fin d,(dir L (α • Sdir (N C) i) y*hess P (ρ^2) (center D y) (basisDir i) (D (W y).2)+
      bil L W (Xdir (N C) i) (α • Sdir (N C) i) y+
      bil L W (α • Sdir (N C) i) (Xdir (N C) i) y))=
    κ*curvature C hρ D E k b v y+
      native C D E ρ hρ 1 (testedVector C u) b k v y+
      (payOne P (ρ^2) D E (J C) k b w v y+payTwo P (ρ^2) D E R I (J C) k b w v y) := by
  intro b w D P α L W κ hPerp
  let : IsProbabilityMeasure P := V0808PaidGainHessian.prior_probability C
  have hβ : precisionGain v≠0 := (Real.sqrt_pos.mpr
    (div_pos (by linarith : 0<v) (by linarith : 0<1+v))).ne'
  have hspos : 0<precisionGain v*b (J C) := (V0808GainChronologicalMixedWindowRead.spare C ζ hs hv).1
  have hNorm : α*b (J C)=(precisionGain v)⁻¹ := by
    have hj : b (J C)≠0 := fun hj=>hspos.ne' (by rw [hj,mul_zero])
    dsimp only [α]
    field_simp [hβ,hj]
  have hPure := V0808GainChronologicalDirectRateRead.actual C hρ hρ₁ hv c b w E hE hI hSp hShift
    hD k hk hkP α hNorm y
  have hDisp := V0808GainChronologicalDirectRateRead.displacement_read C ζ u s hv (sq_pos_of_pos hρ) D E
    hE hI hX hSp hShift hD k hk hkP y
  change correction k b w E y=
    displacement E (testedVector C u) (E.symm y) (observedMark k v b E y) at hDisp
  have hPure' :
      (∑i : Fin d,dir L (α • Sdir (N C) i) y*hess P (ρ^2) (center D y) (basisDir i) (D (W y).2))=
        κ*curvature C hρ D E k b v y+native C D E ρ hρ 1 (testedVector C u) b k v y := by
    simpa only [curvature,native,hDisp,one_smul] using hPure
  have hMixed := V0808GainChronologicalMixedWindowRead.raw P (sq_pos_of_pos hρ) D E hE hI hX R I hR
    (J C) k hk hkP b w hPerp hv y
  have hStd (i : Fin d) :
      Xdir (N C) i=((std i,0):S (M C.p h)) ∧ Sdir (N C) i=atom (J C) (std i) := by
    rw [VisitActualMatrixAdjoint.std_eq]
    exact ⟨rfl,rfl⟩
  have hMix :
      (∑i : Fin d,(bil L W (Xdir (N C) i) (α • Sdir (N C) i) y+
      bil L W (α • Sdir (N C) i) (Xdir (N C) i) y))=
      payOne P (ρ^2) D E (J C) k b w v y+
        payTwo P (ρ^2) D E R I (J C) k b w v y := by
    refine Eq.trans (Finset.sum_congr rfl (fun i _=>?_)) hMixed
    rw [(hStd i).1,(hStd i).2]
  calc
    _ = (∑i : Fin d,dir L (α • Sdir (N C) i) y*hess P (ρ^2) (center D y) (basisDir i) (D (W y).2))+
      (∑i : Fin d,(bil L W (Xdir (N C) i) (α • Sdir (N C) i) y+
        bil L W (α • Sdir (N C) i) (Xdir (N C) i) y)) := by
      rw [←Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _=>?_ )
      ring
    _ = _ := by rw [hPure',hMix]

theorem clock (C : Data d) {ρ : ℝ} (hρ : 0<ρ) (D : A (M C.p h)→L[ℝ]X)
    (E : S (M C.p h)≃S (M C.p h)) (τ : ℝ)
    (δ b : Fin (M C.p h)→ℝ) (k : Joint X→ℝ) (p : ℝ) (y : S (M C.p h)) :
    τ*native C D E ρ hρ 1 δ b k p y=native C D E ρ hρ τ δ b k p y := by
  simp only [native,one_smul,map_smul,real_inner_smul_left]

/-- Insert the original compact column and matching tangent, with
the two paid rates all grouped as their signed values. -/
def payment (C : Data d) (ζ : Reduction C.p (h+1)) (u : Fin (Total C.p (h+1))→ℝ)
    (s v ρ : ℝ) (hρ : 0<ρ) (E : S (M C.p h)≃S (M C.p h)) (c : Fin (M C.p h)→ℝ)
    (R I : A (M C.p h)→L[ℝ]A (M C.p h)) (k : Joint X→ℝ) (y : S (M C.p h)) : ℝ :=
  let b := column ζ s v
  let w := direction ζ u s v
  let D := (lift (d:=d) c).adjoint
  let κ := ∑i,c i*(precisionGain v*w i)
  κ*curvature C hρ D E k b v y+native C D E ρ hρ 1 (testedVector C u) b k v y+
    (payOne (prior C) (ρ^2) D E (J C) k b w v y+
      payTwo (prior C) (ρ^2) D E R I (J C) k b w v y)

private theorem normalize_at (C : Data d) (ζ : Reduction C.p (h+1)) {s v t : ℝ}
    (hv : 10≤v) (a : ℝ→Fin (Total C.p (h+1))→ℝ)
    (hc : compactPath (h:=h) v a t=column ζ s v) :
    normalization (h:=h) v a t=(precisionGain v*column ζ s v (J C))⁻¹ := by
  have hβ : precisionGain v≠0 := (Real.sqrt_pos.mpr
    (div_pos (by linarith : 0<v) (by linarith : 0<1+v))).ne'
  rw [←hc]
  unfold normalization compactPath
  rw [mul_div_cancel₀ _ hβ]

theorem length (C : Data d) (ζ : Reduction C.p (h+1))
    {s v ρ : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hv : 10≤v) (hρ : 0<ρ) (hρ₁ : ρ≤1)
    (E : S (M C.p h)≃S (M C.p h)) (c : Fin (M C.p h)→ℝ)
    (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm) (hX : ∀y,(E y).1=y.1)
    (hSp : ∀y,peek (J C) (E y)=peek (J C) y)
    (hShift : ∀y z,E (y+atom (J C) z)=E y+atom (J C) z)
    (hD : ∀z,(lift (d:=d) c).adjoint (atom (J C) z).2=0)
    (R I : A (M C.p h)→L[ℝ]A (M C.p h)) (hR : R.adjoint.comp I=ContinuousLinearMap.id ℝ _)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y)
    (y : S (M C.p h)) :
    V0808GainChronologicalLengthRate.fullRate ζ v s E k (prior C) (ρ^2) (lift c).adjoint y=
      payment C ζ (bare C.p (h+1) ζ) s v ρ hρ E c R I k y := by
  have hCol : compactPath (h:=h) v (retained C.p (h+1) ζ) s=column ζ s v :=
    (V0808GainNativeTangents.physical C.p1 ζ hs hv).2.1
  have hα := normalize_at C ζ hv (retained C.p (h+1) ζ) hCol
  have hp := perpendicular C.p1 ζ hs hv
  change (∑i,compactPath (h:=h) v (retained C.p (h+1) ζ) s i*
    direction ζ (bare C.p (h+1) ζ) s v i)=0 at hp
  rw [hCol] at hp
  unfold V0808GainChronologicalLengthRate.fullRate
  dsimp only
  rw [hCol,hα]
  exact bind C ζ (bare C.p (h+1) ζ) hs hv hρ hρ₁ E c hE hI hX hSp hShift hD R I hR k hk hkP y hp

theorem uniform (C : Data d) (ζ : Reduction C.p (h+1))
    {s v θ ρ : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hv : 10≤v)
    (hθ : θ∈Icc (0:ℝ) 1) (hρ : 0<ρ) (hρ₁ : ρ≤1)
    (E : S (M C.p h)≃S (M C.p h)) (c : Fin (M C.p h)→ℝ)
    (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm) (hX : ∀y,(E y).1=y.1)
    (hSp : ∀y,peek (J C) (E y)=peek (J C) y)
    (hShift : ∀y z,E (y+atom (J C) z)=E y+atom (J C) z)
    (hD : ∀z,(lift (d:=d) c).adjoint (atom (J C) z).2=0)
    (R I : A (M C.p h)→L[ℝ]A (M C.p h)) (hR : R.adjoint.comp I=ContinuousLinearMap.id ℝ _)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y)
    (y : S (M C.p h)) :
    V0808GainChronologicalUniformRate.fullRate ζ s v θ E k (prior C) (ρ^2) (lift c).adjoint y=
      payment C (scaledReduction ζ (⟨θ,hθ⟩ : Icc (0:ℝ) 1)) (uniformDirection ζ s)
        s v ρ hρ E c R I k y := by
  let θ₀ : Icc (0:ℝ) 1 := ⟨θ,hθ⟩
  let ζ₀ := scaledReduction ζ θ₀
  have hCol : compactPath (h:=h) v (uniformRetained ζ s) θ=column ζ₀ s v :=
    (V0808GainNativeTangents.auxiliary C.p1 ζ hs hv θ₀).2.1
  have hα := normalize_at C ζ₀ hv (uniformRetained ζ s) hCol
  have hU : uniformRetained ζ s θ=retained C.p (h+1) ζ₀ s := V0808UniformGainColumn.literal ζ s θ₀
  have hp := V0808AuxUniformNativeGeometry.perpendicular (h:=h) C.p1 ζ hs hv θ₀
  change (∑i,compactPath (h:=h) v (uniformRetained ζ s) θ i*
    db v (tangent (precisionGain v) (uniformRetained ζ s θ) (uniformDirection ζ s)) i)=0 at hp
  rw [hCol,hU] at hp
  unfold V0808GainChronologicalUniformRate.fullRate
  dsimp only
  rw [hCol,hα,hU]
  exact bind C ζ₀ (uniformDirection ζ s) hs hv hρ hρ₁ E c hE hI hX hSp hShift hD R I hR k hk hkP y hp

end
end ColdStartV13.V0808GainChronologicalFullRateSplit
#assert_standard_axioms ColdStartV13.V0808GainChronologicalFullRateSplit.bind
#assert_standard_axioms ColdStartV13.V0808GainChronologicalFullRateSplit.clock

#assert_standard_axioms ColdStartV13.V0808GainChronologicalFullRateSplit.length
#assert_standard_axioms ColdStartV13.V0808GainChronologicalFullRateSplit.uniform
