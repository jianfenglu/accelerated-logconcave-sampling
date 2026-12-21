import ColdStartV13.VisitRectangularPositionAdjoint
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

namespace ColdStartV13.VisitAdjointSourceCostMeasurable
open MeasureTheory Finset Real InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open private cont_grad from ColdStartV13.VisitActualMatrixAdjoint
open ColdStartV13.VisitRectangularPositionAdjoint (sourceR sourceR_fderiv)
open ColdStartV13.VisitMatrixPositionCutoff (localDiv jetCost scoreCost)
open ColdStartV13.VisitGramGeometry (hsSq)
open scoped RealInnerProductSpace Gradient ContDiff
noncomputable section
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
local notation "X" => V I
local notation "S" => (X × X)
local notation "Y" => V K
local notation "Op" => (X →L[ℝ] X)

private theorem sm_apply {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Ω → E →L[ℝ] F} {g : Ω → E} (hf : StronglyMeasurable f) (hg : StronglyMeasurable g) :
    StronglyMeasurable (fun x => f x (g x)) :=
  (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable (hf.prodMk hg)

private theorem sm_comp {Ω E F H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : Ω → F →L[ℝ] H} {g : Ω → E →L[ℝ] F} (hf : StronglyMeasurable f) (hg : StronglyMeasurable g) :
    StronglyMeasurable (fun x => (f x).comp (g x)) :=
  (continuous_fst.clm_comp continuous_snd).comp_stronglyMeasurable (hf.prodMk hg)

omit [DecidableEq I] in
private theorem sm_hs {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : Ω → X →L[ℝ] F} (hf : StronglyMeasurable f) :
    StronglyMeasurable (fun x => hsSq (std (I:=I)) (f x)) := by
  unfold hsSq
  simpa only [Finset.sum_apply,Pi.pow_apply] using
    (Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset I)
      fun i _ => (sm_apply hf (stronglyMeasurable_const (b:=std i))).norm.pow 2)

omit [DecidableEq I] in
private theorem sm_adj {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Y →L[ℝ] X}
    (hf : StronglyMeasurable f) : StronglyMeasurable (fun x => (f x).adjoint) :=
  (adjoint : (Y →L[ℝ] X) ≃ₗᵢ[ℝ] X →L[ℝ] Y).continuous.comp_stronglyMeasurable hf

omit [DecidableEq I] in
theorem source_adjoint_costs_measurable
    (W : X → ℝ) (hW : ContDiff ℝ 2 W) (ℓ : X → X → ℝ)
    (N : X → Y →L[ℝ] X) (hN : ContDiff ℝ 2 N)
    (T : X → X → Op) (hT : ∀ o, ContDiff ℝ 2 (T o))
    (H M : X → Op) (hH : Continuous H) (hM : Continuous M)
    (hT₀ : StronglyMeasurable (fun z : S => T z.2 z.1))
    (hT₁ : StronglyMeasurable (fun z : S => fderiv ℝ (T z.2) z.1))
    (hU : StronglyMeasurable (fun z : S => gradient (ℓ z.2) z.1)) :
    let e := std (I:=I)
    Measurable (fun z : S => hsSq e (T z.2 z.1)) ∧
    Measurable (fun z : S => hsSq e ((H z.1).comp (T z.2 z.1))) ∧
    Measurable (fun z : S => hsSq e ((M z.1).comp (T z.2 z.1))) ∧
    Measurable (fun z : S => jetCost e (T z.2) z.1) ∧
    Measurable (fun z : S => ∑ i, hsSq e ((fderiv ℝ N z.1 (e i)).adjoint.comp (T z.2 z.1))) ∧
    Measurable (fun z : S => scoreCost (gradient (ℓ z.2)) (T z.2) z.1) ∧
    Measurable (fun z : S => localDiv e (gradient W) (sourceR N (T z.2)) z.1) := by
  intro e
  have hNN : StronglyMeasurable (fun z : S => N z.1) := (hN.continuous.comp continuous_fst).stronglyMeasurable
  have hND : StronglyMeasurable (fun z : S => fderiv ℝ N z.1) :=
    ((hN.continuous_fderiv (by decide)).comp continuous_fst).stronglyMeasurable
  have hW' : StronglyMeasurable (fun z : S => gradient W z.1) :=
    ((cont_grad (hW.of_le (by decide))).comp continuous_fst).stronglyMeasurable
  have hR : StronglyMeasurable (fun z : S => sourceR N (T z.2) z.1) := sm_comp (sm_adj hNN) hT₀
  have hNT (i : I) : StronglyMeasurable (fun z : S => fderiv ℝ N z.1 (e i)) :=
    sm_apply hND stronglyMeasurable_const
  have hTT (i : I) : StronglyMeasurable (fun z : S => fderiv ℝ (T z.2) z.1 (e i)) :=
    sm_apply hT₁ stronglyMeasurable_const
  have hJR (i : I) : StronglyMeasurable (fun z : S => fderiv ℝ (sourceR N (T z.2)) z.1 (e i)) := by
    have he : (fun z : S => fderiv ℝ (sourceR N (T z.2)) z.1 (e i)) =
        fun z => (N z.1).adjoint.comp (fderiv ℝ (T z.2) z.1 (e i)) +
         (fderiv ℝ N z.1 (e i)).adjoint.comp (T z.2 z.1) := funext fun z =>
      sourceR_fderiv N (T z.2) z.1 (e i) (hN.differentiable (by decide) z.1)
        ((hT z.2).differentiable (by decide) z.1)
    rw [he]
    exact (sm_comp (sm_adj hNN) (hTT i)).add (sm_comp (sm_adj (hNT i)) hT₀)
  refine ⟨(sm_hs hT₀).measurable,
    (sm_hs (sm_comp (hH.comp continuous_fst).stronglyMeasurable hT₀)).measurable,
    (sm_hs (sm_comp (hM.comp continuous_fst).stronglyMeasurable hT₀)).measurable,
    ?_,?_,
    ((hT₀.norm.pow 2).mul (hU.norm.pow 2)).measurable,?_⟩
  · simpa only [jetCost,Finset.sum_apply] using
      (Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset I) fun i _ => sm_hs (hTT i)).measurable
  · simpa only [Finset.sum_apply,Pi.pow_apply] using
      (Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset I) fun i _ =>
        sm_hs (sm_comp (sm_adj (hNT i)) hT₀)).measurable
  · have hEach (i : I) : StronglyMeasurable (fun z : S =>
      ⟪gradient W z.1,e i⟫_ℝ • sourceR N (T z.2) z.1 (e i) -
        fderiv ℝ (sourceR N (T z.2)) z.1 (e i) (e i)) := by
      have he : StronglyMeasurable (fun _ : S => e i) := stronglyMeasurable_const
      exact ((hW'.inner (𝕜:=ℝ) he).smul (sm_apply hR he)).sub (sm_apply (hJR i) he)
    simpa only [localDiv,Finset.sum_apply] using
      (Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset I) fun i _ => hEach i).measurable

end
end ColdStartV13.VisitAdjointSourceCostMeasurable

