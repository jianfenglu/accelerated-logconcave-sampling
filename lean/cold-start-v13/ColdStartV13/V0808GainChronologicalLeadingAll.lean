import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalLeadingRead
import ColdStartV13.V0808GainChronologicalAngle
import ColdStartV13.V0808GainAllChartBook

/-! Exact global leading scalar for every non-star chronological row.
This is the manuscript τ+δ (sampled length) and sδ (uniform angle),
with δ read at the original unscaled retained row. -/
namespace ColdStartV13.V0808GainChronologicalLeadingAll
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction bare)
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open V0808GainMaximumReadback (Path t₀)
open V0808GainChronologicalAngle (coefficient)
open V0808GainAllChartBook (height node Material)
open V0808GainChronologicalMixedMarks (direction)
open V0808UniformGainColumn (uniformDirection)
open VisitSparePhysical (precisionGain)
open V0808GainChronologicalLeadingRead
  (root_length root_uniform entering_length entering_uniform length uniform original_reduced)
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 900000
variable {d : ℕ}

theorem actual (C : Data d) (dpos : 0<d) (r : Path C) (hStar : r.row≠some none)
    (E : State d (M C.p (C.H-1))≃State d (M C.p (C.H-1)))
    (c : Fin (M C.p (C.H-1))→ℝ)
    (hm : Material C r.start r.clock r.row E c)
    (hc : c (Fin.last (physicalCount C.p (C.H-1)+size C.p (C.H-1)))=0)
    (ζ' : Reduction C.p (C.H-1+1)) (s : ℝ) {p : ℝ} (hp : 10≤p) :
    let ζ := (height C ▸ r.red : Reduction C.p (C.H-1+1))
    (∑i,c i*(precisionGain p*direction ζ (bare C.p (C.H-1+1) ζ) s p i))=
      t₀ C r+coefficient C r ∧
    (∑i,c i*(precisionGain p*direction ζ' (uniformDirection ζ s) s p i))=
      s*coefficient C r := by
  intro ζ
  rcases hr : r.row with _|j
  · have hMat : V0808GainLiteralRootBook.RootMaterial C E c r.start := by
      simpa only [hr,Material] using hm
    simpa only [coefficient,t₀,hr,Option.elim,add_zero,mul_zero] using
      And.intro (root_length C dpos r.start E c hMat ζ s hp hc)
        (root_uniform C dpos r.start E c hMat ζ ζ' s hp hc)
  rcases j with _|j
  · exact False.elim (hStar hr)
  obtain ⟨i,k⟩ := j
  rcases k with _|k
  · let τ := ClockScheduledTableAddresses.time C.p C.H (some (i,none))
    have hMat : V0808GainLiteralRootBook.RootMaterial C E c τ := by
      change V0808GainLiteralRootBook.RootMaterial C E c (Quadrature.node ((2^C.p)^2) i.val/2)
      simpa only [hr,Material] using hm
    simpa only [coefficient,t₀,hr,Option.elim,add_zero,mul_zero] using
      And.intro (root_length C dpos τ E c hMat ζ s hp hc)
        (root_uniform C dpos τ E c hMat ζ ζ' s hp hc)
  obtain ⟨a,b⟩ := k
  let w := node C i a
  have hRoot : VisitStackAuxiliaryCoefficientNodeAddress.root C w=i := rfl
  let τ := ClockScheduledTableAddresses.time C.p C.H (some (i,some (a,b)))
  rcases b with _|b
  · by_cases h0 : a.1.val=0
    · have hMat : V0808GainLiteralRootBook.RootMaterial C E c
          (ClockScheduledTableAddresses.time C.p C.H (some (i,some (a,none)))) := by
        change V0808GainLiteralRootBook.RootMaterial C E c (Quadrature.node ((2^C.p)^2) i.val/2)
        simpa only [hr,Material,ite_eq_left h0] using hm
      simpa only [coefficient,t₀,hr,Option.elim,add_zero,mul_zero] using
        And.intro (root_length C dpos _ E c hMat ζ s hp hc)
          (root_uniform C dpos _ E c hMat ζ ζ' s hp hc)
    · have hMat : V0808GainLiteralEnteringBook.EnteringMaterial C (height C) w E c := by
        simpa only [hr,Material,ite_eq_right h0] using hm
      simpa only [coefficient,t₀,hr,Option.elim,ClockScheduledTableAddresses.time,hRoot,add_zero,mul_zero] using
        And.intro (entering_length C dpos (height C) w E c hMat ζ s hp hc)
          (entering_uniform C dpos (height C) w E c hMat ζ ζ' s hp hc)
  have hMat : V0808GainLiteralLocalBookAddress.LocalMaterial C (height C) w r.clock b E c := by
    simpa only [hr,Material] using hm
  have hh1 := length C dpos (height C) w r.clock b E c hMat ζ s hp hc
  have hh2 := uniform C dpos (height C) w r.clock b E c hMat ζ ζ' s hp hc
  have hOrig := original_reduced C dpos (height C) w r.red
  change ClockScheduledRetainedColumn.reduced C.p (C.H-1+1) ζ (VisitStackAuxiliaryTreeRestriction.tag w)=_ at hOrig
  rw [hOrig] at hh1 hh2
  have hBranch : VisitStackAuxiliaryCoefficientNodeAddress.branch C (height C) w=a := rfl
  have hPath : List.ofFn (VisitStackAuxiliaryCoefficientNodeAddress.branch C (height C) w).2 =
      List.ofFn a.2 := congrArg (fun a'=>List.ofFn a'.2) hBranch
  rw [hPath] at hh1 hh2
  cases b
  · simpa only [coefficient,t₀,hr,Option.elim,ClockScheduledTableAddresses.time,hRoot,
      mul_zero,zero_mul,add_zero] using And.intro hh1 hh2
  · simpa only [coefficient,t₀,hr,Option.elim,ClockScheduledTableAddresses.time,hRoot,hBranch]
      using And.intro hh1 hh2

#assert_standard_axioms ColdStartV13.V0808GainChronologicalLeadingAll.actual
end
end ColdStartV13.V0808GainChronologicalLeadingAll
