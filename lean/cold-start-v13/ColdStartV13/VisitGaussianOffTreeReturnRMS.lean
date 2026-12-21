import ColdStartV13.VisitGaussianOffTreeHistoryState
import ColdStartV13.VisitGaussianOffTreeRandomResidual
import ColdStartV13.VisitRMS

namespace ColdStartV13.VisitGaussianOffTreeReturnRMS
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeCompareNode
open ColdStartV13.VisitGaussianOffTreeHistoryState ColdStartV13.VisitGaussianOffTreeEndG
open ColdStartV13.VisitGaussianOffTreeSolve ColdStartV13.VisitGaussianOffTreeOrbit
open ColdStartV13.VisitCoefficientPhysicalDyadic (base)
open ColdStartV13.VisitGaussianInitialMismatch (mem_linear linear_error)
open ColdStartV13.VisitRMS (rms)
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
noncomputable section
universe u
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "γ" => stdGaussian E

/-- A single deterministic actual off-tree clock bank, with tolerance
at every valid geometry and every random measurable entry center.
This chooses the same exact clock which supplied the strict mismatch
bound, rather than replacing the witness after starting recursion. -/
def Priced (C : Data d) (B : ClockBank d) (p : ℕ) : Prop :=
  ∀ {r R δ : ℝ} (h : Valid C r R δ) {H : Type u} [MeasurableSpace H]
    (μ : Measure H) [IsProbabilityMeasure μ] (x : H→E),Measurable x →
    (∫⁻ z,ENNReal.ofReal (‖δ⁻¹ •
      (fitG C h (x z.1) z.2-(B r R δ (x z.1) 1 z.2).2)‖^2) ∂μ.prod (Measure.prod γ γ))≤
      ENNReal.ofReal (((base C)⁻¹^p)^2)

theorem bank (p : ℕ) : ∃Amin:ℕ,∀ {d:ℕ}(C:Data d),Amin≤C.A→
    ∃ B : ClockBank d,GenuineBank C B ∧ Priced.{u} C B p := by
  classical
  obtain ⟨Amin,W⟩:=VisitGaussianOffTreeRandomResidual.actual.{u} p
  refine ⟨Amin,?_⟩
  intro d C hA
  have donor (r R δ : ℝ) (h : Valid C r R δ) :
      ∃ Ψ A φ,Genuine C r R δ A φ Ψ ∧
        ∀ {H : Type u} [MeasurableSpace H] (μ : Measure H) [IsProbabilityMeasure μ]
          (x : H→V (Fin d)),Measurable x →
          (∫⁻ z,ENNReal.ofReal (‖δ⁻¹ •
             (fitG C h (x z.1) z.2-(Ψ (x z.1) 1 z.2).2)‖^2) ∂μ.prod
               ((stdGaussian (V (Fin d))).prod (stdGaussian (V (Fin d)))))≤
            ENNReal.ofReal (((base C)⁻¹^p)^2) := by
    obtain ⟨A,φ,Ψ,HG,HW⟩:=W C hA h
    exact ⟨Ψ,A,φ,HG,HW⟩
  let B : ClockBank d := fun r R δ=>
    if h : Valid C r R δ then Classical.choose (donor r R δ h) else fun _ _ z=>z
  refine ⟨B,?_,?_⟩
  · intro r R δ h
    dsimp only [B]
    rw [dite_eq_left h]
    obtain ⟨A,φ,HG,_⟩:=Classical.choose_spec (donor r R δ h)
    exact ⟨A,φ,HG⟩
  · intro r R δ h H _ μ _ x hx
    dsimp only [B]
    simp only [dite_eq_left h]
    obtain ⟨A,φ,_,HW⟩:=Classical.choose_spec (donor r R δ h)
    exact HW μ x hx

private theorem rms_of_lintegral {H F : Type*} [MeasurableSpace H] [NormedAddCommGroup F]
    (μ : Measure H) (f : H→F) (hf : AEStronglyMeasurable f μ) {e : ℝ} (he : 0≤e)
    (h : (∫⁻ z,ENNReal.ofReal (‖f z‖^2) ∂μ)≤ENNReal.ofReal (e^2)) :
    MemLp f 2 μ ∧ rms μ f≤e := by
  have hnorm : eLpNorm f 2 μ=(∫⁻ z,ENNReal.ofReal (‖f z‖^2) ∂μ)^(1/2:ℝ) := by
    have hIntegrand (z : H) : ‖f z‖ₑ^(2:ℝ)=ENNReal.ofReal (‖f z‖^2) := by
      rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,Real.rpow_two]
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
    simp only [ENNReal.toReal_ofNat,hIntegrand]
  have hCap : eLpNorm f 2 μ≤ENNReal.ofReal e := by
    rw [hnorm]
    have hn := ENNReal.rpow_le_rpow h (by norm_num : (0:ℝ)≤1/2)
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg e) (by norm_num : (0:ℝ)≤1/2),
      ←Real.sqrt_eq_rpow,Real.sqrt_sq he] at hn
    exact hn
  have hMem : MemLp f 2 μ := lt_of_le_of_lt hCap ENNReal.ofReal_lt_top
  refine ⟨hMem,?_⟩
  change (eLpNorm f 2 μ).toReal≤e
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hCap).trans_eq (ENNReal.toReal_ofReal he)

/-- Native comparison-vs-executed off-tree return increment in L².
The local clock error is the sole signed non-child term; output
weights are positive, giving precisely the hReturns recurrence. -/
theorem increment {H : Type} [MeasurableSpace H] (μ : Measure H)
    (C : Data d) {r R δ : ℝ} (hv : Valid C r R δ)
    (B : ClockBank d) (x : H→E) (z : H→E×E)
    (exec cmp : Clock C.p→H→E) (hChild : ∀ i,MemLp (fun h=>exec i h-cmp i h) 2 μ)
    (e : ℝ) (he : 0≤e)
    (hMeas : AEStronglyMeasurable
      (fun h=>δ⁻¹ • ((B r R δ (x h) 1 (z h)).2-fitG C hv (x h) (z h))) μ)
    (hClock : (∫⁻ h,ENNReal.ofReal (‖δ⁻¹ •
        (fitG C hv (x h) (z h)-(B r R δ (x h) 1 (z h)).2)‖^2) ∂μ)≤ENNReal.ofReal (e^2)) :
    let err := fun h=>((∑ i,outputWeight C.p i • exec i h)-δ⁻¹ • (z h).2)-
      run C hv (B r R δ) (x h) (z h) (fun i=>cmp i h)
    MemLp err 2 μ ∧ rms μ err≤e+∑ i,outputWeight C.p i*rms μ (fun h=>exec i h-cmp i h) := by
  intro err
  let f := fun h=>δ⁻¹ • ((B r R δ (x h) 1 (z h)).2-fitG C hv (x h) (z h))
  have hm : MemLp f 2 μ ∧ rms μ f≤e :=
    rms_of_lintegral μ f hMeas he (by
      simpa only [f,norm_smul,norm_sub_rev] using hClock)
  have hw (i : Clock C.p) : 0≤outputWeight C.p i :=
    (Quadrature.clenshawCurtis_bounds (gridN C.p) i).1.le
  have heq h : err h=f h+∑i,outputWeight C.p i • (exec i h-cmp i h) := by
    simp only [err,run,f,smul_sub,sum_sub_distrib]
    abel
  have hErr := mem_linear μ (outputWeight C.p) _ f err hChild hm.1 heq
  refine ⟨hErr,(linear_error μ (outputWeight C.p) _ hChild f err hm.1 hErr heq).trans ?_⟩
  simp only [abs_of_nonneg (hw _)]
  exact add_le_add hm.2 le_rfl
end
end ColdStartV13.VisitGaussianOffTreeReturnRMS
#print axioms ColdStartV13.VisitGaussianOffTreeReturnRMS.bank
#print axioms ColdStartV13.VisitGaussianOffTreeReturnRMS.increment
