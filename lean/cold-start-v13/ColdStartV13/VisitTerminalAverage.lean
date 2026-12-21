import ColdStartV13.VisitTerminalFullRows
import ColdStartV13.VisitTerminalPath
/-! The unweighted p/p+1 and coefficient-time interchange in the tail paragraph.
No interchange of a terminal conditional fourth moment or a point evaluation
is used. Source integrability need hold only a.e. inside the windows. -/
namespace ColdStartV13.VisitTerminalAverage
open MeasureTheory ProbabilityTheory Filter Set Finset InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitTerminalFullRows
open scoped ENNReal NNReal
noncomputable section
variable {m d : ℕ} {M T : Type*} [Fintype M] [MeasurableSpace T]
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "γ" => stdGaussian X

theorem terminal_from_material (μ : Measure X) [IsProbabilityMeasure μ] (v : Fin m→ℝ)
    (hv : (∑i,v i^2)=1) {b a : ℝ} (hb : b^2≤1/128) (ha : 10≤a) (hKL : klDiv μ γ≠⊤)
    (B : M→Y→ℝ) (N : M→Y→Y) (hB : ∀i,Measurable (B i)) (hN : ∀i,ContDiff ℝ 2 (N i))
    (timeLaw : Measure T) [SFinite timeLaw] (C : ℝ→T→ℝ≥0∞) (hC : Measurable (Function.uncurry C))
    (c : ℝ≥0) (zero : ℝ≥0∞) (L : T→ℝ≥0∞) :
    let ν := volume.restrict (Icc a (a+1))
    (∀ᵐ p ∂ν, fullEnergy μ v b B N p ≤ 2*zero+c*(∫⁻ t,C p t ∂timeLaw)) →
    (∀ᵐ t ∂timeLaw, (∫⁻ p,C p t ∂ν) ≤ L t) →
    fullEnergy μ v b B N a ≤ 2*zero+c*(∫⁻ t,L t ∂timeLaw) := by
  intro ν hstep hcost
  have hV : ν univ=1 := by simp [ν,Real.volume_Icc]
  refine (full_point_to_window μ v hv hb ha hKL B N hB hN).trans ((lintegral_mono_ae hstep).trans ?_)
  rw [lintegral_add_left measurable_const,lintegral_const,hV,mul_one,lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    lintegral_lintegral_swap hC.aemeasurable]
  exact add_le_add le_rfl (mul_le_mul_right (lintegral_mono_ae hcost) _)

/-- Completes the p-window/t-integral step with primitive physical frames
at all times. The estimate is uniform in path, directions, conditional KL,
and output dimension. The per-precision material majorant for the native
residuals is supplied by the physical coefficient estimate; see summed_endpoint. -/
theorem terminal_from_frames
    {A F : Type*} [MeasurableSpace A] [Fintype F]
    (μ : Measure X) [IsProbabilityMeasure μ] (v : Fin m→ℝ) (hv : (∑i,v i^2)=1)
    {b a : ℝ} (hb : b^2≤1/128) (ha : 10≤a) (hKL : klDiv μ γ≠⊤)
    (B : M→Y→ℝ) (N : M→Y→Y) (hB : ∀i,Measurable (B i)) (hN : ∀i,ContDiff ℝ 2 (N i))
    (timeLaw : Measure T) [IsFiniteMeasure timeLaw] (C : ℝ→T→ℝ≥0∞) (hC : Measurable (Function.uncurry C))
    (c : ℝ≥0) (zero : ℝ≥0∞)
    (K : T→Kernel A X) [∀ t,IsMarkovKernel (K t)] (ρ : T→Measure A) [∀t,IsProbabilityMeasure (ρ t)]
    (κ : T→ℝ) (hk0 : ∀t,0≤κ t) (hk1 : ∀t,κ t≤1/128) (fc : ℝ) (hf : 0≤fc)
    (u : T→F→A→X) (hu : ∀t i,Measurable (u t i))
    (hFrame : ∀t x (V : X→L[ℝ]ℝ), (∑i,‖V (u t i x)‖^2)≤fc*‖V‖^2)
    (hEntropy : ∀t,(∫⁻ x,klDiv (K t x) γ ∂ρ t)≤klDiv μ γ)
    (D : ℝ≥0) :
    let η := volume.restrict (Icc a (a+1))
    let Z := fun t p=>∫⁻ x,∑i,ColdStartV13.VisitActualSpareHistoryInterval.directionalMarkPrice (K t) (κ t) (u t i) p x ∂ρ t
    let Q := fun t p=>∫⁻ x,∑i,ColdStartV13.VisitActualSpareHistoryInterval.directionalCurvaturePrice (K t) (κ t) (u t i) p x ∂ρ t
    (∀ᵐ p ∂η, fullEnergy μ v b B N p ≤ 2*zero+c*(∫⁻ t,C p t ∂timeLaw)) →
    (∀ᵐ t ∂timeLaw, ∀ᵐ p ∂η,C p t ≤ D*(Z t p+Q t p)) →
    fullEnergy μ v b B N a ≤ 2*zero+c*((D*(ENNReal.ofReal
      (5*fc*(a+2)+40*fc*(a+2)^3)*klDiv μ γ))*timeLaw univ) := by
  intro η Z Q hstep hcost
  let P := ENNReal.ofReal (5*fc*(a+2)+40*fc*(a+2)^3)*klDiv μ γ
  have hi (t : T) : (∫⁻ p,Z t p+Q t p ∂η)≤P :=
    ColdStartV13.VisitTerminalCurvature.frame_window (K t) (ρ t) _ hKL (hEntropy t)
      (hk0 t) (hk1 t) hf ha (u t) (hu t) (hFrame t)
  have hlim : ∀ᵐ t ∂timeLaw,(∫⁻ p,C p t ∂η)≤D*P := hcost.mono (fun t ht=>by
    refine (lintegral_mono_ae ht).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact mul_le_mul_right (hi t) _)
  have H := terminal_from_material μ v hv hb ha hKL B N hB hN timeLaw C hC c zero (fun _=>D*P) hstep hlim
  simpa only [lintegral_const] using H
end
end ColdStartV13.VisitTerminalAverage
#print axioms ColdStartV13.VisitTerminalAverage.terminal_from_frames
