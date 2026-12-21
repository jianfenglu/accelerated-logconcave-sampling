import ColdStartV13.VisitImpulseNativePhaseRateL1
import ColdStartV13.VisitImpulseClockEnvelopeTransport
import ColdStartV13.VisitImpulseClockFiniteMeanFTC

namespace ColdStartV13.VisitImpulseNativeConditionalKL
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitImpulsePhysicalFibreDefect ColdStartV13.VisitImpulseScheduledFibrePrice
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainRN ColdStartV13.LocalZeroGainCoordinates
open ColdStartV13.SignedReferenceDefect ColdStartV13.TauCetiPort
open scoped ContDiff ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X × X
local notation "Z" => X × B

/-- Disintegrate an original tape at its untouched inputs.  The actual
conditional pair need not be Gaussian or have uniform fibre entropy.
For each clock time the literal Φ⁰ log is the actual change of
conditional KL from its zero-clock value. -/
theorem actual {Ω : Type*} [MeasurableSpace Ω]
    (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1)
    (M : Measure (Ω × B)) [IsProbabilityMeasure M]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (hKL : klDiv M (ν.prod (reference X)) ≠ ⊤)
    (x : Ω → X) (hx : Measurable x) (h₂ : MemLp (fun z : Ω × B => (x z.1,z.2)) 2 M)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let J := fun z : Ω × B => defect C.frame hr hr₁ t (x z.1,z.2)
    let Θ := fun o b => phi0 C.frame hr hr₁ t (x o,b)
    ∀ᵐ o ∂M.fst,
      let P := M.condKernel o
      klDiv (P.map (Θ o)) (reference X) ≠ ⊤ ∧
      (klDiv (P.map (Θ o)) (reference X)).toReal -
          (klDiv (P.map (fun b => phi0 C.frame hr hr₁ 0 (x o,b))) (reference X)).toReal =
        ∫ b, J (o,b) ∂P := by
  intro J Θ
  let Q := reference X
  let : IsProbabilityMeasure Q :=
    inferInstanceAs (IsProbabilityMeasure ((stdGaussian X).prod (stdGaussian X)))
  let κ := M.condKernel
  let η := Kernel.const Ω Q
  have hEnt := klDiv_compProd_eq_add_lintegral (μ:=M.fst) (ν:=ν) (κ:=κ) (η:=η)
  have hDis : M.fst ⊗ₘ κ = M := M.disintegrate κ
  have hRef : ν ⊗ₘ η = ν.prod Q := Measure.compProd_const
  rw [hDis,hRef] at hEnt
  have hKL' : (∫⁻ o, klDiv (κ o) (η o) ∂M.fst) ≠ ⊤ := by
    intro h
    apply hKL
    change klDiv M (ν.prod Q) = ⊤
    rw [hEnt,h]
    simp
  have hF := ae_lt_top (Kernel.measurable_klDiv κ η) hKL'
  let R := fun z : Ω × B => (x z.1,z.2)
  let j₀ := fun z : ℝ × Z => defect C.frame hr hr₁ z.1 z.2
  let k₀ := fun z : ℝ × Z => deriv (fun v => j₀ (v,z.2)) z.1
  let j := fun z : ℝ × (Ω × B) => j₀ (z.1,R z.2)
  let k := fun z : ℝ × (Ω × B) => deriv (fun v => j (v,z.2)) z.1
  have hR : Measurable R := (hx.comp measurable_fst).prodMk measurable_snd
  obtain ⟨_,hd,N,hN,hBound⟩ := VisitImpulseNativePhaseRateL1.port C hr hr₁
  obtain ⟨hj,hk,hz,D,hD,hD₀,hB⟩ := VisitImpulseClockEnvelopeTransport.actual M R hR h₂ j₀ k₀
    (VisitImpulseNativeClockJointMeas.full C hr hr₁) hd
    (VisitImpulseNativePhaseRateL1.zero C hr hr₁) N hN hBound
  have hJ : Integrable J M :=
    (VisitImpulseClockFiniteMeanFTC.endpoint M j k hj hk D hD hD₀ hB hz ht).1
  have hI : Integrable J (M.fst ⊗ₘ κ) := hDis.symm ▸ hJ
  have hJI := ((Measure.integrable_compProd_iff hI.aestronglyMeasurable).mp hI).1
  have hReg (v : ℝ) (hv : 0<v) (_ : v≤1) : ContDiff ℝ 1 (C.frame.force v) :=
    (VisitImpulseCompactLagMeas.scheduled_force_two C v hv).of_le (by norm_num)
  have hA : 90≤C.A := by have := C.hA; omega
  have hSch := scheduled hA C.k16 rfl C.cut C.hk hr hr₁ C.hU C.hsc C.hlip C.x₀ C.hmode
  have hΦ : Differentiable ℝ (phi0 C.frame hr hr₁ t) :=
    (contDiff_snd.sub (correction_contDiff C.frame hr hr₁ t hReg one_ne_zero)).differentiable one_ne_zero
  filter_upwards [hF,hJI] with o hFo hJo
  let : IsProbabilityMeasure (κ o) := inferInstance
  have hFin : klDiv (κ o) Q ≠ ⊤ := hFo.ne
  have hAC : κ o ≪ Q := by
    by_contra hn
    exact hFin (klDiv_of_not_ac hn)
  let T := (fibreHomeomorph C.frame hr hr₁ t (hSch.2.2 t ht) hSch.1 (x o)).toMeasurableEquiv
  have hT : (T : B → B) = Θ o :=
    funext (fibreHomeomorph_apply C.frame hr hr₁ t (hSch.2.2 t ht) hSch.1 (x o))
  obtain ⟨hAbs,hRN⟩ := phi0_source_RN C.frame hr hr₁ t (hSch.2.2 t ht) hSch.1 hReg (x o)
  have hAbs' : Q.map T ≪ Q := by rw [hT]; exact hAbs
  have hRN' : (fun b => llr (Q.map T) Q (T b)) =ᵐ[Q] (fun b => J (o,b)) := by
    rw [hT]
    refine hRN.trans (ae_of_all _ fun b => ?_)
    change Real.log (referenceDensity b) -
      Real.log (referenceDensity (phi0 C.frame hr hr₁ t (x o,b))) -
        Real.log (fderiv ℝ (fun w => phi0 C.frame hr hr₁ t (x o,w)) b).det =
      Real.log (referenceDensity b) -
      Real.log (referenceDensity (phi0 C.frame hr hr₁ t (x o,b))) -
        Real.log (jac C.frame hr hr₁ t (x o,b)).det
    rw [jac_slice C.frame hr hr₁ t hΦ]
  have hL := VisitImpulseEntropyChain.llr_int_of_finite hFin
  obtain ⟨hOut,hEq⟩ := realized_ref_defect (κ o) Q Q T hAC hAbs' hL (hAC.ae_eq hRN') hJo
  rw [hT] at hOut hEq
  have hZero : (fun b : B => phi0 C.frame hr hr₁ 0 (x o,b)) = id :=
    funext (fun b => phi0_zero C.frame hr hr₁ (x o,b))
  refine ⟨hOut,?_⟩
  rw [hZero,Measure.map_id,hEq]
  ring

end
end ColdStartV13.VisitImpulseNativeConditionalKL
#print axioms ColdStartV13.VisitImpulseNativeConditionalKL.actual
