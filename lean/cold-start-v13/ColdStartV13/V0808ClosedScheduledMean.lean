import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808ClosedClockJointProduct
import ColdStartV13.V0808NativeRawBorel
import ColdStartV13.V0808ScheduledClosedPairFirst
import ColdStartV13.V0808OldBracketL1

/-! The genuine initial C*(t,p) on the original padded law. Its
joint Borel representative, closed finite-p continuity, and zero
anchor concern one canonical old likelihood and one signed read. -/
namespace ColdStartV13.V0808ClosedScheduledMean
open Set MeasureTheory ProbabilityTheory WithLp
open scoped BigOperators
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitNativeAncestralDensity (rawLaw State)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff paddedCoeff_mass)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced reduced_mass)
open ColdStartV13.VisitSparePhysical (precisionGain observedColumn)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitController (Edge)
open ColdStartV13.V0808ClosedNativeChart (slice)
open ColdStartV13.V0808ClosedNativeProduct (output)
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.V0808OldPositionFisher (prior)
open ColdStartV13.V0808OldBracketL1 (likelihood law)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "I" => Icc (0:ℝ) (1/2)

def b (η : Fin n→ℝ) (p : ℝ) :=
  observedColumn (spareCompletion η) (Fin.last n) (precisionGain p)
def alpha (η : Fin n→ℝ) (p : ℝ) : ℝ :=
  (Real.sqrt ((precisionGain p)^2-∑i,(η i)^2))⁻¹

def mean (C : Data d) (depth : ℕ) (ξ : ℝ) (history : ℕ→ℝ×ℝ) (step : ℕ)
    (η : Fin n→ℝ) : ℝ×ℝ→ℝ :=
  V0808ClosedClockJointProduct.mean C (prior C)
    (fun p=>raw (likelihood C depth ξ history step (max 10 p)) (b η (max 10 p)))
    (fun p=>alpha η (max 10 p))

private theorem clamp_meas {E : Type} [MeasurableSpace E] (k : ℝ → E → ℝ)
    (hk : Measurable (Function.uncurry k)) :
    Measurable (Function.uncurry (fun p=>k (max 10 p))) := by
  let g : ℝ × E → ℝ × E := fun z => (max 10 z.1,z.2)
  have hg0 : Measurable (fun p : ℝ=>max 10 p) := measurable_const.max measurable_id
  have hg : Measurable g := (hg0.comp measurable_fst).prodMk measurable_snd
  change Measurable ((Function.uncurry k) ∘ g)
  exact hk.comp hg

private theorem clipped_k_meas (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (history : ℕ→ℝ×ℝ) (step : ℕ) :
    Measurable (Function.uncurry (fun p=>likelihood C depth ξ history step (max 10 p))) := by
  let k : ℝ → Joint X → ℝ := likelihood C depth ξ history step
  change Measurable (Function.uncurry (fun p=>k (max 10 p)))
  apply clamp_meas k
  exact (V0808CanonicalOldLikelihood.actual C.frame depth hξ history step).1

private theorem clipped_raw_meas (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (history : ℕ→ℝ×ℝ) (step : ℕ) (η : Fin n→ℝ) :
    Measurable (Function.uncurry (fun p=>raw (likelihood C depth ξ history step (max 10 p)) (b η (max 10 p)))) := by
  have hb (i : Fin (n+1)) : Measurable (fun p=>b η (max 10 p) i) :=
    V0808NativeRawBorel.column (spareCompletion η) (Fin.last n) i
  exact V0808NativeRawBorel.actual
    (fun p=>likelihood C depth ξ history step (max 10 p)) (clipped_k_meas C depth hξ history step)
    (fun p=>b η (max 10 p)) hb

private theorem clipped_raw_diff (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (history : ℕ→ℝ×ℝ) (step : ℕ) (η : Fin n→ℝ) (p : ℝ) :
    Differentiable ℝ (Real.log ∘ raw (likelihood C depth ξ history step (max 10 p)) (b η (max 10 p))) := by
  let k := likelihood C depth ξ history step (max 10 p)
  have hK := (V0808CanonicalOldLikelihood.actual C.frame depth hξ history step).2 (max 10 p) (le_max_left _ _)
  have hC : ContDiff ℝ 2 k := hK.1
  have hP : ∀y,0<k y := hK.2.1
  obtain ⟨h1,hPos⟩ := raw_jets k hC hP (b η (max 10 p))
  exact (h1.log (fun y=>(hPos y).ne')).differentiable (by norm_num)

private theorem clipped_alpha_meas (η : Fin n→ℝ) :
    Measurable (fun p : ℝ=>alpha η (max 10 p)) := by
  have hc : Measurable (fun p : ℝ=>max 10 p) := measurable_const.max measurable_id
  have hgain : Measurable precisionGain := by unfold precisionGain; fun_prop
  have hbase : Measurable (fun p : ℝ => (precisionGain (max 10 p))^2 - ∑ i,(η i)^2) :=
    ((hgain.comp hc).pow_const 2).sub measurable_const
  exact (Real.continuous_sqrt.measurable.comp hbase).inv

theorem measurable_mean (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (step : ℕ) (η : Fin n→ℝ) :
    Measurable (mean C depth ξ history step η) := by
  let : IsProbabilityMeasure (prior C) := (V0808OldPositionFisher.reference C).1
  exact V0808ClosedClockJointProduct.mean_measurable C (prior C)
    (fun p=>raw (likelihood C depth ξ history step (max 10 p)) (b η (max 10 p)))
    (clipped_raw_meas C depth hξ history step η)
    (clipped_raw_diff C depth hξ history step η)
    (fun p=>alpha η (max 10 p)) (clipped_alpha_meas η)

theorem actual (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (step H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge C.p)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows C.p H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) {p : ℝ} (hp : 10≤p) :
    let n := (paddedRows C.p H nw g₁ g₂).length
    let Y := State d (n+1)
    let η := reduced (paddedCoeff C.p H nw g₁ g₂) ζ
    let μ := rawLaw C.frame depth ξ history step H nw time g₁ g₂ paths ζ p
    let k := likelihood C depth ξ history step p
    let F := fun t=>mean C depth ξ history step η (t,p)
    ContinuousOn F I ∧ F 0=V0808OldBracketL1.mean C depth ξ history step p ∧
      ∀ (e : ℝ→Y≃Y),
        (∀t∈I,(∀y,e t y=slice C t y) ∧ ContDiff ℝ 3 (e t) ∧ ContDiff ℝ 3 (e t).symm) →
        ∀t∈I,
          F t=(∫y,output (prior C) (raw k (b η p)) (alpha η p) t (e t) y ∂μ.map (slice C t)) ∧
          Integrable (output (prior C) (raw k (b η p)) (alpha η p) t (e t)) (μ.map (slice C t)) := by
  intro n Y η μ k F
  let : IsProbabilityMeasure (prior C) := (V0808OldPositionFisher.reference C).1
  have h := (V0808CanonicalOldLikelihood.actual C.frame depth hξ history step).2 p hp
  have hk : ContDiff ℝ 2 k := h.1
  have hkP : ∀y,0<k y := h.2.1
  have hLaw := h.2.2
  obtain ⟨hμ,_,hAxis,_⟩ := V0808OriginalRawFirst.actual C.frame depth hξ history step H nw time
    C.p1 g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp k hk hkP hLaw
  obtain ⟨hf,hfP⟩ := raw_jets k hk hkP (b η p)
  have hfib (e : ℝ→Y≃Y) (he : ∀t∈I,(∀y,e t y=slice C t y) ∧
      ContDiff ℝ 3 (e t) ∧ ContDiff ℝ 3 (e t).symm) (t : ℝ) (ht : t∈I) :
      F t=(∫y,output (prior C) (raw k (b η p)) (alpha η p) t (e t) y ∂μ.map (slice C t)) := by
    obtain ⟨hE,hS,hI⟩ := he t ht
    let f₀ := fun r=>raw (likelihood C depth ξ history step (max 10 r)) (b η (max 10 r))
    have he₀ : f₀ p=raw k (b η p) := by
      change raw (likelihood C depth ξ history step (max 10 p)) (b η (max 10 p))=raw k (b η p)
      rw [max_eq_right hp]
    have hf₀ : ContDiff ℝ 2 (f₀ p) := he₀.symm ▸ hf
    have hP₀ : ∀y,0<f₀ p y := he₀.symm ▸ hfP
    have hμ₀ : μ=densityLaw (VisitNativeAncestralDensity.vol d (n+1)) (f₀ p) := he₀.symm ▸ hμ
    have h' := V0808ClosedClockJointProduct.exact_mean C (prior C) f₀
      (fun r=>alpha η (max 10 r)) p t ht hf₀ hP₀ (e t) hE hS hI μ hμ₀
    change V0808ClosedClockJointProduct.mean C (prior C) f₀ (fun r=>alpha η (max 10 r)) (t,p)=_
    simpa only [max_eq_right hp,he₀] using h'
  have hPair (e : ℝ→Y≃Y) (he : ∀t∈I,(∀y,e t y=slice C t y) ∧
      ContDiff ℝ 3 (e t) ∧ ContDiff ℝ 3 (e t).symm) :=
    V0808ScheduledClosedPairFirst.actual C depth hξ history step H nw time g₁ g₂ paths
      hpaths ζ hζ₀ hζ₁ hp k hk hkP hLaw e he
  obtain ⟨e,hE⟩ := V0808ClosedNativeChart.smooth (n:=n) C
  refine ⟨(hPair e hE).1.congr (fun t ht=>hfib e hE t ht),?_,?_⟩
  · have hη : ∑i,(η i)^2≤1/128 :=
      (reduced_mass _ ζ hζ₀ hζ₁).trans (paddedCoeff_mass C.p H nw C.p1 g₁ g₂)
    have h0 : (0:ℝ)∈I := by norm_num
    have hOld := V0808ZeroClockMean.actual C (prior C) k hk hkP η hη hp (e 0) (hE 0 h0).1
      μ (law C depth ξ history step p) hLaw hAxis hμ
    exact (hfib e hE 0 h0).trans hOld
  · intro e' he' t ht
    exact ⟨hfib e' he' t ht,(hPair e' he').2 t ht⟩

end
end ColdStartV13.V0808ClosedScheduledMean

#assert_standard_axioms ColdStartV13.V0808ClosedScheduledMean.measurable_mean
#print axioms ColdStartV13.V0808ClosedScheduledMean.measurable_mean
#assert_standard_axioms ColdStartV13.V0808ClosedScheduledMean.actual
#print axioms ColdStartV13.V0808ClosedScheduledMean.actual
