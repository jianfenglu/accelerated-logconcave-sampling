import ColdStartV13.VisitImpulseLocalClockNativePointPrice
import ColdStartV13.VisitImpulseLocalFixedClockAvg
import ColdStartV13.VisitImpulseLocalClockOmegaJoint
import ColdStartV13.VisitImpulseLocalClockEndControl
import ColdStartV13.VisitImpulseLocalClockOmegaSlices

/-! After the literal skew cancellation, the two conditional pairings
cost only the original prefix/output Hessians and the two paid native
endpoint energies. This is the uniform fixed-clock Ω price. -/
namespace ColdStartV13.VisitImpulseLocalClockFixedPrice
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.VisitCoefficientSourceAddresses ColdStartV13.VisitTerminalSourceTable
open ColdStartV13.VisitCoefficientLocalEndpoint ColdStartV13.VisitCoefficientLocalBarePoint
open ColdStartV13.VisitCoefficientPhysicalDyadic ColdStartV13.VisitCoefficientOmegaPrice
open ColdStartV13.VisitCoefficientOmegaResidual ColdStartV13.VisitTerminalNativeFubini
open ColdStartV13.VisitTerminalCharts ColdStartV13.VisitImpulseLocalClockNativeParameters
open ColdStartV13.VisitImpulseLocalClockOmegaJoint
open scoped ENNReal
noncomputable section
variable {d:ℕ}

def endBudget (C:Data d) (step:ℕ) (Λ:Measure ((V (Fin d))×(V (Fin d)))) [IsProbabilityMeasure Λ] (ν:Measure (V (Fin d)))
    (Ipos:ℝ≥0∞) : ℝ≥0∞ :=
  VisitImpulseLocalClockEndControl.budget C step Λ ν Ipos

def fixedBudget (C:Data d) (step:ℕ) (Λ:Measure ((V (Fin d))×(V (Fin d)))) [IsProbabilityMeasure Λ] (ν:Measure (V (Fin d)))
    (Ipos:ℝ≥0∞) : ℝ≥0∞ :=
  2*(ENNReal.ofReal C.a*bill C step Λ ν Ipos+endBudget C step Λ ν Ipos)

set_option maxHeartbeats 500000 in
theorem actual : ∃Amin:ℕ,∀{d:ℕ} (C:Data d) (_hA:Amin≤C.A)
    (Λ:Measure ((V (Fin d))×(V (Fin d)))) [IsProbabilityMeasure Λ] (ν:Measure (V (Fin d))) [IsProbabilityMeasure ν]
    (_hKL:klDiv Λ (ν.prod (stdGaussian (V (Fin d))))≠⊤) (step:ℕ) (Ipos:ℝ≥0∞)
    {t₀ t:ℝ} (_ht₀:t₀∈Icc (0:ℝ) (1/2)) (_ht:t∈Icc (0:ℝ) 1)
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H),
    (∫⁻h:((ℝ×V (Fin d))×ℝ),ENNReal.ofReal |signed C Λ i a ζ (clip (1/16) h.1.1) h.1.2 (max 10 h.2) t| ∂Ω C step Λ)
      ≤ fixedBudget C step Λ ν Ipos :=by
  obtain ⟨Amin,HA⟩:=VisitImpulseLocalClockEndControl.average
  refine ⟨Amin,?_⟩
  intro d C hA Λ _ ν _ hKL step Ipos t₀ t ht₀ ht i a ζ
  let B:=bill C step Λ ν Ipos
  let W:=endBudget C step Λ ν Ipos
  have ha:0<ENNReal.ofReal C.a:=ENNReal.ofReal_pos.mpr C.pars.1
  by_cases hB:B<⊤
  · by_cases hW:W<⊤
    · let u:C.ClockChoice:=fun _ _=>⟨t,ht⟩
      let ρ:=Ω C step Λ
      let R₀:=fun addr s x p=>rowCost C t₀ u (Λ.condKernel x) x ζ (clip (1/16) s) p addr
      let R:=fun addr (h:((ℝ×V (Fin d))×ℝ))=>R₀ addr h.1.1 h.1.2 (max 10 h.2)
      let D₀:=fun s x p=>deltaSq C Λ i a ζ (clip (1/16) s) x p t
      let S₀:=fun s x p=>residualSq C Λ i a ζ (clip (1/16) s) x p t
      let D:=fun h:((ℝ×V (Fin d))×ℝ)=>D₀ h.1.1 h.1.2 (max 10 h.2)
      let S:=fun h:((ℝ×V (Fin d))×ℝ)=>S₀ h.1.1 h.1.2 (max 10 h.2)
      let F:=fun h:((ℝ×V (Fin d))×ℝ)=>ENNReal.ofReal |signed C Λ i a ζ (clip (1/16) h.1.1) h.1.2 (max 10 h.2) t|
      have hR(addr):Measurable (R addr):=rendered_initial C ht₀ u Λ
        (fun h:((ℝ×V (Fin d))×ℝ)=>h.1.2) measurable_fst.snd ζ (fun h:((ℝ×V (Fin d))×ℝ)=>h.1.1) Prod.snd measurable_fst.fst measurable_snd addr
      have hm:=VisitImpulseLocalClockOmegaSlices.end_meas C Λ i a ζ t
      have hD:Measurable D:=hm.1
      have hS:Measurable S:=hm.2
      have hI:(∫⁻h,R (prefixAddr C i a) h ∂ρ)≤B:=
        VisitImpulseLocalClockOmegaSlices.row_budget C Λ ν hKL step Ipos ht₀ u ζ _
      have hO:(∫⁻h,R (output C i a) h ∂ρ)≤B:=
        VisitImpulseLocalClockOmegaSlices.row_budget C Λ ν hKL step Ipos ht₀ u ζ _
      have hDK:(∫⁻h,D h ∂ρ)≤W:=by
        rw [VisitImpulseLocalClockOmegaJoint.value C step Λ D₀ hD]
        exact HA C hA Λ ν hKL step Ipos ht₀ ht i a ζ true
      have hSK:(∫⁻h,S h ∂ρ)≤W:=by
        rw [VisitImpulseLocalClockOmegaJoint.value C step Λ S₀ hS]
        exact HA C hA Λ ν hKL step Ipos ht₀ ht i a ζ false
      have h1:=ae_lt_top (hR (prefixAddr C i a)) (hI.trans_lt hB).ne
      have h2:=ae_lt_top (hR (output C i a)) (hO.trans_lt hB).ne
      have h3:=ae_lt_top hD (hDK.trans_lt hW).ne
      let k:=ENNReal.ofReal C.a
      calc
        (∫⁻h,F h ∂ρ)≤∫⁻h,(k*R (prefixAddr C i a) h+S h)+(k*R (output C i a) h+D h) ∂ρ:=by
          apply lintegral_mono_ae
          filter_upwards [support C step Λ ν hKL,h1,h2,h3] with h hh hIh hOh hDh
          have hh' := clip_mem (show (0:ℝ)≤1/16 by norm_num) h.1.1
          exact VisitImpulseLocalClockNativePointPrice.actual C ht₀ Λ h.1.2 hh.2 i a ζ hh'
            (le_max_left _ _) ht hDh hIh hOh
        _= (k*(∫⁻h,R (prefixAddr C i a) h ∂ρ)+(∫⁻h,S h ∂ρ))+
          (k*(∫⁻h,R (output C i a) h ∂ρ)+(∫⁻h,D h ∂ρ)):=by
          have hOut : Measurable (fun h=>k*R (output C i a) h+D h) :=
            (measurable_const.mul (hR (output C i a))).add hD
          rw [lintegral_add_right (μ:=ρ) (fun h=>k*R (prefixAddr C i a) h+S h) hOut,
            lintegral_add_right (μ:=ρ) (fun h=>k*R (prefixAddr C i a) h) hS,
            lintegral_add_right (μ:=ρ) (fun h=>k*R (output C i a) h) hD]
          have hk : k≠⊤:=ENNReal.ofReal_ne_top
          rw [lintegral_const_mul' (μ:=ρ) k (R (prefixAddr C i a)) hk,
            lintegral_const_mul' (μ:=ρ) k (R (output C i a)) hk]
        _ ≤ fixedBudget C step Λ ν Ipos:=by
          unfold fixedBudget
          rw [two_mul]
          exact add_le_add (add_le_add (mul_le_mul' (le_refl k) hI) hSK) (add_le_add (mul_le_mul' (le_refl k) hO) hDK)
    · have h:W=⊤:=top_le_iff.mp (not_lt.mp hW)
      simp [fixedBudget,show endBudget C step Λ ν Ipos=⊤ from h]
  · have h:B=⊤:=top_le_iff.mp (not_lt.mp hB)
    simp [fixedBudget,show bill C step Λ ν Ipos=⊤ from h,ha.ne']

end
end ColdStartV13.VisitImpulseLocalClockFixedPrice
#print axioms ColdStartV13.VisitImpulseLocalClockFixedPrice.actual
