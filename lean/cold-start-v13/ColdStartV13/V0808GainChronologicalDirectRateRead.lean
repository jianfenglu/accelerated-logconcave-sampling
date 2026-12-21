import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalLengthRate
import ColdStartV13.V0808GainChronologicalUniformRate
import ColdStartV13.V0808GainChronologicalHighMarkCharge

/-! The actual pure (non-adjoint) derivative separates into the literal
clock curvature and the same original chart-displacement charge.
This is before any observed-law/precision/length integration. -/
namespace ColdStartV13.V0808GainChronologicalDirectRateRead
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
variable {d h n : ℕ}
local notation "X" => Space d
local notation "A" n:max => ArraySpace n d
local notation "S" n:max => State d n
local notation "N" C:max => physicalCount (Data.p C) h+size (Data.p C) h

private theorem lift_pair (c v : Fin n→ℝ) (x : X) :
    (lift c).adjoint (lift v x)=(∑i,c i*v i) • x := by
  ext j
  rw [adjoint_apply_coord]
  simp only [lift_apply,PiLp.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]

theorem actual (C : Data d) {ρ p : ℝ} (hρ : 0<ρ) (hρ₁ : ρ≤1) (hp : 10≤p)
    (c b t : Fin (M C.p h)→ℝ) (E : S (M C.p h)≃S (M C.p h))
    (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hS : ∀y,peek (Fin.last (N C)) (E y)=peek (Fin.last (N C)) y)
    (hShift : ∀y z,E (y+atom (Fin.last (N C)) z)=E y+atom (Fin.last (N C)) z)
    (hD : ∀z,(lift (d:=d) c).adjoint (atom (Fin.last (N C)) z).2=0)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀z,0<k z)
    (α : ℝ) (hNorm : α*b (Fin.last (N C))=(precisionGain p)⁻¹)
    (y : S (M C.p h)) :
    let D := (lift (d:=d) c).adjoint
    let P := prior C
    let L := fun x=>Real.log (obs E (raw k b) x/ref P (ρ^2) D x)
    let Mx := push E (full k b t) y
    let z := observedMark k p b E y
    let W := correction k b t E y
    let B := root C ρ hρ (center D y)
    let σ := ∑i,c i*(precisionGain p*t i)
    (∑i : Fin d,dir L (α • Sdir (N C) i) y*
      hess P (ρ^2) (center D y) (basisDir i) (D Mx.2))=
      σ*‖B z‖^2+⟪B z,B (D W)⟫_ℝ := by
  intro D P L Mx z W B σ
  let β := precisionGain p
  have hβ : β≠0 := (Real.sqrt_pos.mpr
    (div_pos (by linarith : 0<p) (by linarith : 0<1+p))).ne'
  have hZ : Z k b E y=β • z := by
    change Z k b E y=β • observedMark k p b E y
    simp only [Z,Function.comp_apply,observedMark,VisitActualPhaseMomentumL2.score,
      VisitActualNativeMomentumEnergy.rawRead,VisitGainNativeSpare.momentum,gradient,map_smul,
      smul_smul,mul_inv_cancel₀ hβ,one_smul,β]
  have hZ' : β⁻¹ • Z k b E y=z := by
    rw [hZ,smul_smul,inv_mul_cancel₀ hβ,one_smul]
  have hDir := V0808StarCompactGainDerivative.spare_read P (sq_pos_of_pos hρ) D
    k hk hkP b E hE hI hD hS hShift α β hNorm y
  rw [hZ'] at hDir
  have hq (i : Fin d) : dir L (α • Sdir (N C) i) y=z i :=
    congrArg (fun x : X=>x i) hDir
  have hCorr : W=Mx.2-lift t (Z k b E y) := rfl
  have hCenter : D Mx.2=σ • z+D W := by
    rw [hCorr,map_sub]
    change (lift c).adjoint Mx.2=σ • z+
      ((lift c).adjoint Mx.2-(lift c).adjoint (lift t (Z k b E y)))
    rw [lift_pair,hZ,smul_smul]
    have hSig : (∑i,c i*t i)*β=σ := by
      unfold σ
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _=>by ring)
    rw [hSig]
    abel
  have hRep : ∑i : Fin d,z i • basisDir i=z := by
    have hz (i : Fin d) : ⟪std i,z⟫_ℝ=z i := by
      rw [real_inner_comm]
      simp only [std,EuclideanSpace.inner_basisFun_real]
    have hh := (std (I:=Fin d)).sum_repr' z
    simp only [hz] at hh
    simpa only [VisitActualMatrixAdjoint.std_eq] using hh
  have hH (i : Fin d) :
      hess P (ρ^2) (center D y) (basisDir i) (D Mx.2) =
        ⟪B (basisDir i),B (D Mx.2)⟫_ℝ :=
    ((root_geometry C hρ hρ₁).2.2 (center D y) (basisDir i) (D Mx.2)).symm
  have hReadSum :
      (∑i : Fin d,dir L (α • Sdir (N C) i) y*
        hess P (ρ^2) (center D y) (basisDir i) (D Mx.2)) =
      ∑i : Fin d,z i*⟪B (basisDir i),B (D Mx.2)⟫_ℝ := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hq i,hH i]
  have hSum : (∑i : Fin d,z i*⟪B (basisDir i),B (D Mx.2)⟫_ℝ)=
      ⟪B z,B (D Mx.2)⟫_ℝ := by
    calc
      _ = ∑i : Fin d,⟪B (z i • basisDir i),B (D Mx.2)⟫_ℝ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul,real_inner_smul_left]
      _ = ⟪∑i : Fin d,B (z i • basisDir i),B (D Mx.2)⟫_ℝ := by rw [sum_inner]
      _ = _ := by rw [←map_sum,hRep]
  rw [hReadSum,hSum,hCenter,map_add,map_smul,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]

open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.V0808GainChronologicalMixedMarks (direction)
open ColdStartV13.V0808GainChronologicalSideFrames (testedVector)
open ColdStartV13.V0808GainNormalizedAngularMarks (physical wMatrix)
open ColdStartV13.VisitCoefficientPhysicalPath (retained)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement)

/-- The true compact derivative correction is the exact previously
priced Book displacement, not a new vector with the same norm. -/
theorem displacement_read (C : Data d) (ζ : Reduction C.p (h+1))
    (u : Fin (Total C.p (h+1))→ℝ) (s : ℝ) {p r : ℝ} (hp : 10≤p) (hr : 0<r)
    (D : A (M C.p h)→L[ℝ]X) (E : S (M C.p h)≃S (M C.p h))
    (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm) (hX : ∀y,(E y).1=y.1)
    (hSp : ∀y,peek (Fin.last (N C)) (E y)=peek (Fin.last (N C)) y)
    (hShift : ∀y z,E (y+atom (Fin.last (N C)) z)=E y+atom (Fin.last (N C)) z)
    (hD : ∀z,D (atom (Fin.last (N C)) z).2=0)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀z,0<k z) (y : S (M C.p h)) :
    let _j := Fin.last (N C)
    let b := column ζ s p
    let t := direction ζ u s p
    let z := observedMark k p b E y
    correction k b t E y=displacement E (testedVector C u) (E.symm y) z := by
  intro j b t z
  have hβ : precisionGain p≠0 := (Real.sqrt_pos.mpr
    (div_pos (by linarith : 0<p) (by linarith : 0<1+p))).ne'
  have ht : physical j (precisionGain p) t=testedVector C u :=
    V0808GainFixedPhysicalColumns.actual (retained C.p (h+1) ζ s) u hp
  have hh := (V0808GainNormalizedAngularMarks.actual (prior C) hr D (0 : A (M C.p h)→L[ℝ]A (M C.p h))
    E hE hI hX j hD hSp hShift k hk hkP b t p hβ y).2.1
  change correction k b t E y=wMatrix E (physical j (precisionGain p) t) y z at hh
  rw [hh,ht]
  rfl

end
end ColdStartV13.V0808GainChronologicalDirectRateRead
#assert_standard_axioms ColdStartV13.V0808GainChronologicalDirectRateRead.actual

#assert_standard_axioms ColdStartV13.V0808GainChronologicalDirectRateRead.displacement_read
