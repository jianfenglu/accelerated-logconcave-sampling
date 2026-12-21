import ColdStartV13.VisitImpulseNativeStaticPhaseLog
import ColdStartV13.VisitCoefficientZeroLaw
import ColdStartV13.VisitFullMomentumHeatScore
import ColdStartV13.StandardAxiomAudit

/-! Exact coefficient-zero analysis on the actual Gaussian seed tape.
The W/G splice resamples only the selected physical pair and preserves
the same full independent Gaussian; it does not change the defect law. -/
namespace ColdStartV13.V0903SeedGaussianTape
open Set MeasureTheory ProbabilityTheory
open VisitArrayConditioning ClockScheduledHstarPrice ClockScheduledTableAddresses
open VisitCoefficientRetainedRows VisitCoefficientPhysicalPath VisitCoefficientJointHessianPrice
open VisitCoefficientActiveBudget VisitCoefficientZeroLaw VisitRetainedArrayBayes
open VisitCoefficientBracketLaw VisitCoefficientSourceBochner ComparisonMomentStep
open ClockScheduledRetainedColumn VisitImpulseNativeTypedCovector
open VisitImpulseNativePhaseSource VisitImpulseNativeStaticPhaseLog
open RetainedWarmLikelihood ExponentialSquareMoment
open private standard_ell_zero from ColdStartV13.VisitFullMomentumHeatScore
open scoped ENNReal ProbabilityTheory
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "γ" => stdGaussian X

def ζ (C : Data d) : Reduction C.p C.H := fun _=>⟨1,by norm_num⟩

def β : ℝ := gain 10

def e (C : Data d) : Fin (Total C.p C.H+1)→ℝ :=
  full β (retained C.p C.H (ζ C) 0)

theorem local_e (C : Data d) (i : Root C.p) (a : Prefix C.p C.H) (t : ℝ) :
    full β (localRetained (ζ C) (nodeSlot C i a) 0 t) = e C := by
  unfold e
  congr 1
  funext k
  simp [localRetained,retained]

theorem gain_spec : 0<β ∧ β^2=10/(1+10) ∧ β^2<1 := physical_gain (by norm_num : (10:ℝ)≤10)

theorem seed_cond :
    ∀ᵐ x ∂((γ).prod γ).fst, ((γ).prod γ).condKernel x=γ := by
  let K := Kernel.const X γ
  have he : (γ).prod γ=((γ).prod γ).fst⊗ₘK := by rw [Measure.fst_prod,Measure.compProd_const]
  exact (eq_condKernel_of_measure_eq_compProd K he).mono (fun _ h=>h.symm)

theorem array_law (C : Data d) :
    (sourceRetainedJoint γ (axis β (e C)) β).fst=stdGaussian (Raw C) := by
  obtain ⟨hb,hb₂,hb₁⟩ := gain_spec
  have hh : 1/2≤β^2 := by rw [hb₂]; norm_num
  have he : (∑ k,e C k^2)=β^2 :=
    (initial_path C.p1 (ζ C) (show (0:ℝ)∈Icc 0 (1/16) by norm_num) hh).1
  rw [retained_density γ hb₁ _ (axis_unit hb (e C) he)]
  simp only [standard_ell_zero hb₁,Real.exp_zero,ENNReal.ofReal_one]
  exact withDensity_one

theorem phase_law (C : Data d) :
    phase ((γ).prod γ) β (e C)=(γ).prod (stdGaussian (Raw C)) := by
  let κ := kernel ((γ).prod γ).condKernel β (e C)
  have he : κ=ᵐ[((γ).prod γ).fst] Kernel.const X (stdGaussian (Raw C)) := by
    filter_upwards [seed_cond (d:=d)] with x hx
    change kernel ((γ).prod γ).condKernel β (e C) x=_
    rw [kernel_apply,hx,Kernel.const_apply]
    exact array_law C
  unfold phase
  rw [Measure.compProd_congr he,Measure.compProd_const,Measure.fst_prod]

theorem log_integrable (C : Data d) (i : Root C.p) (a : Prefix C.p C.H) :
    Integrable (logAt C i a 1) ((γ).prod (stdGaussian (Raw C))) := by
  have h := (VisitImpulseNativeStaticPhaseLog.actual C ((γ).prod γ)
    (prod_hasMoment std_hasMoment std_hasMoment) β (e C) i a (b:=1) (by norm_num)).1
  rwa [phase_law C] at h

theorem fresh (C : Data d) (i : Root C.p) (a : Prefix C.p C.H) :
    let ρ := stdGaussian (Raw C)
    let Q := LocalZeroGainRN.reference X
    let R := fun z : Raw C×(X×X) => double (nodeSlot C i a) z.2.1 z.2.2 z.1
    MeasurePreserving R (ρ.prod Q) ρ := by
  intro ρ Q R
  let : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure ((γ).prod γ))
  have hR : Measurable R := by
    unfold R double VisitCoefficientFreshRefresh.refresh VisitRankOneGaussian.replaceProjection
    fun_prop
  refine ⟨hR,?_⟩
  ext1 S hS
  let g : Raw C→ℝ≥0∞ := S.indicator 1
  have hg : Measurable g := measurable_const.indicator hS
  have hl := VisitCoefficientZeroLaw.local_zero C (γ) i a (ζ C) (s:=0) (p:=10)
    (by norm_num) le_rfl g hg
  let ν := (sourceRetainedJoint (γ)
    (axis β (full β (localRetained (ζ C) (nodeSlot C i a) 0 0))) β).fst
  change (∫⁻ y,g y ∂ν) = ∫⁻ y,∫⁻ w,∫⁻ z,g (double (nodeSlot C i a) w z y) ∂γ ∂γ ∂ν at hl
  have hArray : ν = ρ := by
    unfold ν
    rw [local_e C i a]
    exact array_law C
  rw [hArray] at hl
  have fMeas : Measurable (g ∘ R) := hg.comp hR
  rw [←lintegral_indicator_one hS,←lintegral_indicator_one hS]
  change (∫⁻ y,g y ∂((ρ.prod Q).map R)) = ∫⁻ y,g y ∂ρ
  rw [lintegral_map hg hR,hl]
  change (∫⁻ y,(g ∘ R) y ∂ρ.prod Q) = _
  rw [lintegral_prod (g ∘ R) fMeas.aemeasurable]
  apply lintegral_congr
  intro y
  change (∫⁻ v,g (R (y,v)) ∂((γ).prod γ)) =
    ∫⁻ w,∫⁻ z,g (double (nodeSlot C i a) w z y) ∂γ ∂γ
  have hgY : Measurable (fun v : X×X => g (R (y,v))) :=
    fMeas.comp (measurable_const.prodMk measurable_id)
  exact lintegral_prod _ hgY.aemeasurable

end
end ColdStartV13.V0903SeedGaussianTape

#assert_standard_axioms ColdStartV13.V0903SeedGaussianTape.local_e
#assert_standard_axioms ColdStartV13.V0903SeedGaussianTape.array_law
#assert_standard_axioms ColdStartV13.V0903SeedGaussianTape.log_integrable
#assert_standard_axioms ColdStartV13.V0903SeedGaussianTape.fresh
