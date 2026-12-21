import ColdStartV13.VisitCoefficientNativeZeroGaussian
import ColdStartV13.VisitCoefficientActualInitialOrigin

namespace ColdStartV13.VisitTerminalRoughGaussianAnchor
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.VisitCoefficientPhysicalPath (full localRetained)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitCoefficientRetainedRows (nodeSlot)
open ColdStartV13.VisitCoefficientFreshPhysicalCenter (center)
open ColdStartV13.VisitCoefficientLocalZeroFibre (gaussianE)
open ColdStartV13.VisitCoefficientInitialZeroFibre (gaussianScore score_eq)
open ColdStartV13.VisitCoefficientInitialOmega (scoreEnergy)
open ColdStartV13.VisitCoefficientInitialFitOrigin (Native)
open ColdStartV13.VisitCoefficientPhysicalDyadic (base)
open scoped ENNReal ProbabilityTheory
noncomputable section
set_option maxHeartbeats 850000
variable {d:ℕ}
local notation "X" => V (Fin d)

/-- The original physical local lag's Gaussian zero-coefficient origin on
each actual entering center and the untouched conditional retained law. -/
def localCost (C:Data d) (u:C.ClockChoice) (Λ:Measure (X×X)) [IsProbabilityMeasure Λ]
    (i:Root C.p) (a:Prefix C.p C.H) (term:Bool) (ζ:Reduction C.p C.H) (s p:ℝ) : ℝ≥0∞ :=
  ∫⁻ x,∫⁻ y,∫⁻ w,∫⁻ g, ENNReal.ofReal
    (∑ j,(gaussianE C u i a term .lag (center C.frame x i.val (List.ofFn a.2) y) w g j)^2)
    ∂stdGaussian X ∂stdGaussian X
    ∂(sourceRetainedJoint (Λ.condKernel x)
      (axis (gain p) (full (gain p) (localRetained ζ (nodeSlot C i a) s 0))) (gain p)).fst ∂Λ.fst

/-- The original Gaussian initial origin on the same Λ.fst position. -/
def initialCost (C:Data d) (t:ℝ) (Λ:Measure (X×X)) : ℝ≥0∞ :=
  ∫⁻ x,∫⁻ z,ENNReal.ofReal (∑i,(gaussianScore C t x z i)^2) ∂stdGaussian X ∂Λ.fst

theorem selected :
    ∃ Amin:ℕ,∀{d:ℕ}(C:Data d),Amin≤C.A→∀(u:C.ClockChoice)
      (Λ:Measure (V (Fin d)×V (Fin d))) [IsProbabilityMeasure Λ]
      (i:Root C.p) (a:Prefix C.p C.H) (term:Bool) (ζ:Reduction C.p C.H)
      (s:ℝ) {t p:ℝ},t∈Icc (0:ℝ) (1/2)→10≤p→
      localCost C u Λ i a term ζ s p≤1 ∧ initialCost C t Λ≤1 := by
  obtain ⟨A₀,hA₀⟩:=VisitCoefficientNativeZeroGaussian.actual 0
  obtain ⟨J,hJ⟩:=VisitCoefficientInitialFitOrigin.zero_origin
  let Amin:=max A₀ (max 6602 (2*(J+3)+1))
  refine ⟨Amin,?_⟩
  intro e C hA u Λ _ i a term ζ s t p ht hp
  have h₁ : A₀≤C.A := (le_max_left _ _).trans hA
  have h₂ : 6602≤C.A := (le_max_left 6602 (2*(J+3)+1)).trans ((le_max_right _ _).trans hA)
  have h₃ : 2*(J+3)+1≤C.A := (le_max_right 6602 _).trans ((le_max_right _ _).trans hA)
  have H:=VisitCoefficientActualInitialOrigin.native C i a J h₂ h₃
  constructor
  · unfold localCost
    refine (lintegral_mono (g:=fun _=>1) (fun x=>?_)).trans (by simp [lintegral_const])
    refine (lintegral_mono (g:=fun _=>1) (fun y=>?_)).trans (by simp [lintegral_const])
    simpa only [pow_zero,ENNReal.ofReal_one] using
      (hA₀ C h₁ u i a term (center C.frame x i.val (List.ofFn a.2) y)).1
  · have hb:1≤base C := by unfold base; exact one_le_pow₀ (by norm_num)
    have bp:0<base C := (by norm_num : (0:ℝ)<1).trans_le hb
    have hi:(base C)⁻¹≤1 := inv_le_one_of_one_le₀ hb
    have hpow:(base C)⁻¹^4≤(1:ℝ) := by
      simpa only [one_pow] using (pow_le_pow_left₀ (inv_nonneg.mpr bp.le) hi 4)
    unfold initialCost
    refine (lintegral_mono (g:=fun _=>1) (fun x=>?_)).trans (by simp [lintegral_const])
    rw [←score_eq C ht Λ ζ x hp]
    exact (hJ C H i a ht Λ ζ x p hp).1.trans (by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hpow)
end
end ColdStartV13.VisitTerminalRoughGaussianAnchor
#print axioms ColdStartV13.VisitTerminalRoughGaussianAnchor.selected

