import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalFieldBorel
import ColdStartV13.V0808GainNormalizedAngularMarks
import ColdStartV13.V0808PaidGainHessian
import ColdStartV13.VisitStackAuxiliaryFullLabels

/-! The literal leading curvature read and its jointly Borel family.
No paid, signed or mixed derivative is needed for this positive square. -/
namespace ColdStartV13.V0808GainChronologicalFullRateSplit
open MeasureTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open VisitStackAuxiliaryFullLabels (M)
open VisitJointPhaseWhite (Joint)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitTranslatedReferenceHessian (center)
open VisitSparePhysical (precisionGain)
open V0808PaidGainHessian (root root_geometry)
open private raw_normalized from ColdStartV13.V0808GainNormalizedAngularMarks
open scoped ContDiff
noncomputable section
variable {d h : ℕ} {T : Type*} [MeasurableSpace T]
local notation "X" => Space d
local notation "A" n:max => ArraySpace n d
local notation "S" n:max => State d n

def curvature (C : Data d) {ρ : ℝ} (hρ : 0<ρ) (D : A (M C.p h)→L[ℝ]X)
    (E : S (M C.p h)≃S (M C.p h)) (k : Joint X→ℝ)
    (b : Fin (M C.p h)→ℝ) (v : ℝ) (y : S (M C.p h)) : ℝ :=
  ‖root C ρ hρ (center D y) (observedMark k v b E y)‖^2

theorem curvature_measurable (C : Data d) {ρ : ℝ} (hρ : 0<ρ) (hρ₁ : ρ≤1)
    (D : A (M C.p h)→L[ℝ]X) (E : S (M C.p h)≃S (M C.p h))
    (hI : ContDiff ℝ 3 E.symm)
    (k : ℝ→Joint X→ℝ) (mk : Measurable k.uncurry)
    (hK : ∀v,10≤v→ContDiff ℝ 2 (k v) ∧ ∀x,0<k v x)
    (v : T→ℝ) (mv : Measurable v) (hv : ∀q,10≤v q)
    (b : T→Fin (M C.p h)→ℝ) (mb : ∀i,Measurable (fun q=>b q i)) :
    Measurable (fun q : T×S (M C.p h)=>curvature C hρ D E (k (v q.1)) (b q.1) (v q.1) q.2) := by
  let β (q : T) : ℝ := precisionGain (v q)
  have mβ : Measurable β := by unfold β precisionGain; fun_prop
  let Z (q : T×S (M C.p h)) : X := observedMark (k (v q.1)) (v q.1) (b q.1) E q.2
  let Z₀ (q : T×S (M C.p h)) : X :=
    (β q.1)⁻¹ • VisitActualAngularMixed.Z (k (v q.1)) (b q.1) E q.2
  have mZ₀ : Measurable Z₀ :=
    V0808GainChronologicalFieldBorel.momentum_meas E hI k mk hK v mv hv β mβ b mb
  have hMark (q : T×S (M C.p h)) : Z₀ q=Z q := by
    have hv₀ : 0<v q.1 := lt_of_lt_of_le (by norm_num) (hv q.1)
    have hβ : precisionGain (v q.1)≠0 :=
      (Real.sqrt_pos.mpr (div_pos hv₀ (by linarith only [hv₀]))).ne'
    change (precisionGain (v q.1))⁻¹ • VisitActualAngularMixed.Z (k (v q.1)) (b q.1) E q.2=
      observedMark (k (v q.1)) (v q.1) (b q.1) E q.2
    rw [raw_normalized (k (v q.1)) (b q.1) E q.2 (v q.1) hβ,
      smul_smul,inv_mul_cancel₀ hβ,one_smul]
  have mZ : Measurable Z := by
    rw [←funext hMark]
    exact mZ₀
  let : MeasurableSpace (X→L[ℝ]X) := borel _
  let : BorelSpace (X→L[ℝ]X) := ⟨rfl⟩
  let B (q : T×S (M C.p h)) : X→L[ℝ]X := root C ρ hρ (center D q.2)
  have mB : Measurable B :=
    ((root_geometry C hρ hρ₁).1.comp (center D).continuous).measurable.comp measurable_snd
  have mVec : Measurable (fun q : T×S (M C.p h)=>B q (Z q)) :=
    V0808GainChronologicalFieldBorel.applied (U:=X) (F:=X) B Z mB mZ
  exact mVec.norm.pow_const 2

end
end ColdStartV13.V0808GainChronologicalFullRateSplit
#assert_standard_axioms ColdStartV13.V0808GainChronologicalFullRateSplit.curvature_measurable
