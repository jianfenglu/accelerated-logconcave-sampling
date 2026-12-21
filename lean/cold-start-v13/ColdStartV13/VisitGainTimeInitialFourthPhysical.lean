import ColdStartV13.VisitGainTimeInitialFullChartPrice
import ColdStartV13.VisitPostChartGatedManuscript

/-! Actual polynomial fourth price on the shifted, continuously fitted
initial row. Its old phase is precisely rawLaw, not the neighbouring
allRaw phase. The initial chart is chosen before the precision. -/
namespace ColdStartV13.VisitGainTimeInitialFourthPhysical
open Set MeasureTheory ContinuousLinearMap
open scoped ENNReal Gradient
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitController (Edge)
open ColdStartV13.VisitSparePhysical (basis basis_unit)
open ColdStartV13.VisitLiteralTimeVelocity (chartT)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitPostChartFourthTransport (fourth)
open ColdStartV13.VisitPostChartTranslated (shift)
open ColdStartV13.Precision
noncomputable section
variable {d : ℕ}
local notation "Wn" => VisitTerminalAllLabels.size
local notation "X" => Space d

theorem actual : ∃ C₀ : ℕ, ∀ (C : Data d) (depth : ℕ) (history : ℕ→ℝ×ℝ)
    (jstep time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin (Wn C.p (C.H-1))→List (Edge C.p)) (_hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows C.p (C.H-1+1) (Wn C.p (C.H-1)) g₁ g₂).length→ℝ)
    (_hζ₀ : ∀i,0≤ζ i) (_hζ₁ : ∀i,ζ i≤1) {t : ℝ} (_ht : t∈Icc (0:ℝ) (1/2)),
    let n := (paddedRows C.p (C.H-1+1) (Wn C.p (C.H-1)) g₁ g₂).length+1
    let S := State d n
    let R := lift (d:=d) (basis (0:Fin n))
    ∃ e : S≃S, (∀z,e z=chartT C.frame C.p1 R (t,z)) ∧
      ∀ {p : ℝ}, 10≤p→
        let μ := rawLaw C.frame depth (ξ C.A C.k C.κ) history jstep (C.H-1+1) (Wn C.p (C.H-1))
          time g₁ g₂ paths ζ p
        ∃ f : S→ℝ, μ.map e=densityLaw (vol d n) f ∧ ContDiff ℝ 2 f ∧ (∀z,0<f z) ∧
          fourth (μ.map e) f≤ENNReal.ofReal ((2:ℝ)^(C.L*C₀)) ∧
          ∀ (b : ArraySpace n d→X) (hb : Measurable b) (J : ArraySpace n d→X→ℝ)
            (_hJ : ∀a,Differentiable ℝ (J a)) (c : ArraySpace n d→ℝ),
            let U := shift b hb
            let ν := (μ.map e).map U
            let f₀ := f ∘ U.symm
            let score := fun z : S =>
              gradient (fun y=>Real.log (f₀ (y,z.2))+J z.2 y+c z.2) z.1-gradient (J z.2) z.1
            ν=densityLaw (vol d n) f₀ ∧ Integrable (fun z=>‖score z‖^4) ν ∧
              (∫z,‖score z‖^4 ∂ν)≤(2:ℝ)^(C.L*C₀) := by
  obtain ⟨C₀,hBound⟩ := VisitGainTimeInitialFourthScale.scheduled (d:=d)
  refine ⟨C₀,?_⟩
  intro C depth history jstep time g₁ g₂ paths hpaths ζ hζ₀ hζ₁ t ht n S R
  have hξ : 0<ξ C.A C.k C.κ :=
    (VisitPostChartClockRank.parameters C.hA (zero_le_one.trans C.hk) C.hku).2.1
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X :=
    lift_isometry _ (basis_unit (0:Fin n))
  obtain ⟨e,he,hE,hI,hL,hH⟩ := VisitGainTimeInitialFullChartPrice.actual C ht R hR
  refine ⟨e,he,?_⟩
  intro p hp μ
  obtain ⟨f,hf,hF,hPos,h4⟩ := VisitGainTimeInitialNativeFourth.actual (h:=C.H-1) C depth
    hξ history jstep time g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp e hE hI 10 117440512 hL hH
  have hFour : fourth (μ.map e) f≤ENNReal.ofReal ((2:ℝ)^(C.L*C₀)) :=
    h4.trans (hBound C g₁ g₂)
  refine ⟨f,hf,hF,hPos,hFour,?_⟩
  intro b hb J hJ c
  exact VisitPostChartTranslated.actual hf hF hPos hFour (by positivity) b hb J hJ c

#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialFourthPhysical
