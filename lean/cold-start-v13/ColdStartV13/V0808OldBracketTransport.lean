import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808OldBracketMeasurable

/-! Exact observed Gaussian transport and finite precision envelope
for the true old product, before any scheduled-data elaboration. -/
namespace ColdStartV13.V0808OldBracketTransport
open Set Filter MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw observeMomentum)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.V0808ZeroClockProduct (oldProduct)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitPrecisionAverage (endPoint)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X
local notation "γ" => stdGaussian X

def read (Λ : Measure S) (p : ℝ) : Measure S :=
  momentumObservedLaw Λ (precisionGain p) (Real.sqrt (1-(precisionGain p)^2))

def mean (P : Measure X) (Λ : Measure S) (k : ℝ→Joint X→ℝ) (p : ℝ) : ℝ :=
  ∫ y,oldProduct P (k p) (precisionGain p) y ∂read Λ p

private theorem observe_meas (a b : ℝ → ℝ) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun z : ℝ × (S × X) => observeMomentum (a z.1) (b z.1) z.2) := by
  change Measurable (fun z : ℝ × (S × X) =>
    (z.2.1.1, a z.1 • z.2.1.2 + b z.1 • z.2.2))
  have h₁ : Measurable (fun z : ℝ × (S × X) => z.2.1.1) :=
    measurable_fst.comp (measurable_fst.comp measurable_snd)
  have h₂ : Measurable (fun z : ℝ × (S × X) => z.2.1.2) :=
    measurable_snd.comp (measurable_fst.comp measurable_snd)
  have h₃ : Measurable (fun z : ℝ × (S × X) => z.2.2) :=
    measurable_snd.comp measurable_snd
  exact h₁.prodMk (((ha.comp measurable_fst).smul h₂).add ((hb.comp measurable_fst).smul h₃))

private theorem mean_map (P : Measure X) [IsProbabilityMeasure P] (Λ : Measure S)
    (k : ℝ → Joint X → ℝ) (p : ℝ) (hk : ContDiff ℝ 2 (k p))
    (hp : ∀ y, 0 < k p y) :
    mean P Λ k p =
      ∫ z : S × X, oldProduct P (k p) (precisionGain p)
        (observeMomentum (precisionGain p) (Real.sqrt (1-(precisionGain p)^2)) z) ∂(Λ.prod γ) := by
  have hm : Measurable (observeMomentum (precisionGain p) (Real.sqrt (1-(precisionGain p)^2)) :
      S × X → S) := by unfold observeMomentum; fun_prop
  have hO := V0808ZeroClockMean.oldProduct_continuous P (k p) hk hp (precisionGain p)
  change (∫ y, oldProduct P (k p) (precisionGain p) y
    ∂(Λ.prod γ).map (observeMomentum (precisionGain p) (Real.sqrt (1-(precisionGain p)^2)))) = _
  exact integral_map hm.aemeasurable hO.aestronglyMeasurable

theorem measured (P : Measure X) [IsProbabilityMeasure P] (Λ : Measure S)
    [IsProbabilityMeasure Λ] (k : ℝ→Joint X→ℝ) (hkm : Measurable (Function.uncurry k))
    (hk : ∀p≥10,ContDiff ℝ 2 (k p) ∧ (∀y,0<k p y)) (L : ℝ) :
    AEStronglyMeasurable (mean P Λ k) (bracketMeasure L) := by
  let c (p : ℝ) := max 10 p
  let a (p : ℝ) := precisionGain (c p)
  let b (p : ℝ) := Real.sqrt (1 - a p ^ 2)
  have hc : Measurable c := measurable_const.max measurable_id
  have hpg : Measurable precisionGain := by unfold precisionGain; fun_prop
  have ha : Measurable a := hpg.comp hc
  have hb : Measurable b := Real.continuous_sqrt.measurable.comp (measurable_const.sub (ha.pow_const 2))
  let T (z : ℝ × (S × X)) : ℝ × S := (z.1,observeMomentum (a z.1) (b z.1) z.2)
  have hT : Measurable T := measurable_fst.prodMk (observe_meas a b ha hb)
  let G (z : ℝ × S) : ℝ := oldProduct P (k (c z.1)) (a z.1) z.2
  have hG : Measurable G := V0808OldBracketL1.old_product_measurable P k hkm hk
  have hF : StronglyMeasurable (fun p : ℝ => ∫ z : S × X, G (T (p,z)) ∂(Λ.prod γ)) :=
    (show StronglyMeasurable (Function.uncurry (fun (p : ℝ) (z : S × X) => G (T (p,z)))) from (hG.comp hT).stronglyMeasurable).integral_prod_right
  apply hF.aestronglyMeasurable.congr
  filter_upwards [V0808OldBracketL1.support L] with p hp
  have h0 : (10:ℝ) ≤ p := hp.1.le
  have hE := mean_map P Λ k p (hk p h0).1 (hk p h0).2
  simpa only [G,T,b,a,c,max_eq_right h0] using hE.symm

theorem integrable (P : Measure X) (Λ : Measure S) (k : ℝ→Joint X→ℝ)
    {L : ℝ} (hL : 1≤L) (hM : AEStronglyMeasurable (mean P Λ k) (bracketMeasure L))
    (A B : ℝ) (hB : 0≤B)
    (hK : ∀p≥10,(∫ y,‖oldProduct P (k p) (precisionGain p) y‖ ∂read Λ p)≤A+3*p*B) :
    Integrable (mean P Λ k) (bracketMeasure L) := by
  let : IsProbabilityMeasure (bracketMeasure L) := V0808OldBracketL1.bracket_probability hL
  let K := A+3*max 0 (endPoint L)*B
  refine (integrable_const K : Integrable (fun _ : ℝ=>K) (bracketMeasure L)).mono' hM ?_
  filter_upwards [V0808OldBracketL1.support L] with p hp
  change ‖∫ y,oldProduct P (k p) (precisionGain p) y ∂read Λ p‖≤K
  refine (norm_integral_le_integral_norm _).trans ((hK p hp.1.le).trans ?_)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hp.2.trans (le_max_right _ _)) (by norm_num)) hB)

end
end ColdStartV13.V0808OldBracketTransport

#assert_standard_axioms ColdStartV13.V0808OldBracketTransport.measured
#print axioms ColdStartV13.V0808OldBracketTransport.measured
#assert_standard_axioms ColdStartV13.V0808OldBracketTransport.integrable
#print axioms ColdStartV13.V0808OldBracketTransport.integrable
