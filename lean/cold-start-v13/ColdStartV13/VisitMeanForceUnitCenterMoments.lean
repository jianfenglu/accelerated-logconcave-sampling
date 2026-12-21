import ColdStartV13.VisitMeanForceUnitCenterLaw
import ColdStartV13.VisitCoefficientFreshPhysicalCenter
import ColdStartV13.ExponentialSquareMoment
import Mathlib.Probability.Kernel.Disintegration.Integral

namespace ColdStartV13.VisitMeanForceUnitCenterMoments
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitGrid ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientSplitArray ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitMeanForceUnitActiveLaw (unitActive)
open ColdStartV13.VisitMeanForceUnitCenterLaw (centerActive)
open ColdStartV13.ExponentialSquareMoment
open scoped ENNReal
noncomputable section

private theorem integrable_lipschitz {A E U : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [NormedAddCommGroup U]
    {ρ : Measure A} [IsFiniteMeasure ρ] {F : A→E} (hF : Integrable F ρ)
    {g : E→U} {c : NNReal} (hg : LipschitzWith c g) :
    Integrable (fun x=>g (F x)) ρ := by
  have hi := (hF.norm.const_mul (c:ℝ)).add (integrable_const ‖g 0‖)
  refine hi.mono' (hg.continuous.comp_aestronglyMeasurable hF.aestronglyMeasurable)
    (ae_of_all _ (fun x=>?_))
  have hL := hg.dist_le_mul (F x) 0
  rw [dist_eq_norm,dist_zero_right] at hL
  calc
    ‖g (F x)‖≤‖g (F x)-g 0‖+‖g 0‖ := by
      simpa only [sub_add_cancel] using norm_add_le (g (F x)-g 0) (g 0)
    _≤_ := by
      change ‖g (F x)-g 0‖+‖g 0‖≤(c:ℝ)*‖F x‖+‖g 0‖
      exact add_le_add hL le_rfl

variable {p H d : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "Z" => ArraySpace (Total p H) d
local notation "Y" => ArraySpace (Total p H+1) d

theorem center_lipschitz (F : Frame p q L X) (i : Root p) (l : List (Clock p)) (x : X) :
    ∃ c : NNReal,LipschitzWith c (centerActive (H:=H) F i l x) := by
  let R := reads p H d
  let D := keep (m:=Total p H) (d:=d)
  obtain ⟨c,hc⟩ := F.physicalCenter_lipschitz
    (show LipschitzWith 0 (fun _ : Y=>x) from LipschitzWith.const _)
    (R.Z.lipschitzWith.comp D.lipschitzWith)
    (fun a=>⟨_,(R.W a).lipschitzWith.comp D.lipschitzWith⟩)
    (fun a=>⟨_,(R.G a).lipschitzWith.comp D.lipschitzWith⟩) i.val l
  exact ⟨_,hc.comp ins.lipschitzWith⟩

/-- An original phase conditional momentum first moment suffices for
all actual unit raw physical leaf force means. It uses the very same
unit raw rank-one map, whose replacement has linear growth. -/
theorem actual (μ : Measure X) [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    (η : Fin (Total p H)→ℝ) (F : Frame p q L X) (i : Root p) (l : List (Clock p)) (x : X)
    (g : X→X) {C : NNReal} (hg : LipschitzWith C g) :
    Integrable (fun y=>g (centerActive F i l x y)) (unitActive μ η) := by
  let Γ := stdGaussian Y
  let J := axis (d:=d) 1 (full 1 η)
  let B : X×Y→Z := fun z=>keep (replaceProjection J z.1 z.2)
  let F₀ := fun y : Z=>g (centerActive F i l x y)
  have hi : Integrable (fun z : X×Y=>z.1) (μ.prod Γ) := hμ.comp_fst Γ
  have hj : Integrable (fun z : X×Y=>z.2) (μ.prod Γ) :=
    (IsGaussian.integrable_id (μ:=Γ)).comp_snd μ
  have hk : Integrable B (μ.prod Γ) := by
    change Integrable (fun z:X×Y=>keep (z.2+J (z.1-J.adjoint z.2))) (μ.prod Γ)
    exact keep.integrable_comp (hj.add (J.integrable_comp (hi.sub (J.adjoint.integrable_comp hj))))
  obtain ⟨c,hc⟩ := center_lipschitz (H:=H) F i l x
  have hL : LipschitzWith (C*c) F₀ := hg.comp hc
  have hB : Measurable B := by unfold B replaceProjection;fun_prop
  change Integrable F₀ ((μ.prod Γ).map B)
  apply (integrable_map_measure hL.continuous.measurable.aestronglyMeasurable hB.aemeasurable).2
  exact integrable_lipschitz hk hL

/-- The actual refreshed history carries this first moment for
almost every original observed X, shared across every leaf and S. -/
theorem conditional_moment (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (hΛ : HasMoment Λ) :
    ∀ᵐ x ∂Λ.fst,Integrable id (Λ.condKernel x) := by
  obtain ⟨c,hc,hI⟩ := hΛ
  have hF : Integrable (fun z:X×X=>z.2) Λ := by
    refine (hI.const_mul (1+c⁻¹)).mono'
      continuous_snd.aestronglyMeasurable (ae_of_all _ (fun z=>?_))
    have hE := Real.add_one_le_exp (c*‖z‖^2)
    have hE₀ : 1≤Real.exp (c*‖z‖^2) := by nlinarith [sq_nonneg ‖z‖]
    have hE₁ : c*‖z‖^2≤Real.exp (c*‖z‖^2) := by linarith only [hE]
    have hSq : ‖z‖^2≤c⁻¹*Real.exp (c*‖z‖^2) := by
      rw [←div_eq_inv_mul]
      exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hE₁)
    have hL : ‖z‖≤1+‖z‖^2 := by nlinarith only [sq_nonneg (‖z‖-(1:ℝ)/2)]
    change ‖z.2‖≤(1+c⁻¹)*Real.exp (c*‖z‖^2)
    calc
      ‖z.2‖≤‖z‖ := le_max_right _ _
      _≤1+‖z‖^2 := hL
      _≤_ := by rw [add_mul,one_mul]; exact add_le_add hE₀ hSq
  exact hF.condKernel_ae

#print axioms center_lipschitz
#print axioms actual
#print axioms conditional_moment
end
end ColdStartV13.VisitMeanForceUnitCenterMoments
