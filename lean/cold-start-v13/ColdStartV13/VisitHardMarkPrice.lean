import ColdStartV13.VisitHardProjectedFubini
import ColdStartV13.VisitHardProjectedOUPrice
import ColdStartV13.VisitHardCorrectionWindow

namespace ColdStartV13.VisitHardMarkPrice
open MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.OUGradientBudget ColdStartV13.VisitMomentumClock
open ColdStartV13.VisitHardCorrectionWindow (jac jac_nonneg)
open ColdStartV13.VisitHardProjectedFubini ColdStartV13.VisitHardProjectedOUPrice
open scoped MeasureTheory ProbabilityTheory
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => V I
local notation "S" => (X×X)
local notation "Ω" => X×(X×X)
local notation "Γ" => stdGaussian X
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

def price (ρ : ℝ→X→Measure X) (v : ℝ) (f : ℝ→S→Y) (s : ℝ×X) :=
  (1+4*v)*(∫ o, ‖f s.1 (s.2,o)‖^2 ∂ρ s.1 s.2) +
  ∫ o, jac (fun o => f s.1 (s.2,o)) o ∂ρ s.1 s.2

set_option maxHeartbeats 650000 in
/-- Rowwise lower Gibbs prices of an actual projected mark are bounded
by its upper source energy. Both absolute-gain and interpolated clocks
are admitted: in the latter case the relative OU clock has c=0. -/
theorem observed_mark_price (ν : Measure X) [IsProbabilityMeasure ν] (κ : Kernel X X)
    [IsMarkovKernel κ] (F : S→Y) (f : ℝ→S→Y) (hm : StronglyMeasurable F)
    (hF : MemLp F 2 (ν ⊗ₘ κ)) {c a v : ℝ} (hc : 0≤c) (hc' : c≤1/128) (ha : 10≤a) (hv : a+1<v)
    (ρ : ℝ→X→Measure X)
    (hLo : ∀ p ∈ Set.Icc a (a+1), ∀ x, ρ p x = ((κ x).prod Γ).map (observedPair (ouPrecisionClock c v p)))
    (hw : Measurable (fun s : ℝ×S => ‖f s.1 s.2‖^2))
    (hd : Measurable (fun s : ℝ×S => jac (fun o => f s.1 (s.2.1,o)) s.2.2)) :
    let ζ := (volume : Measure ℝ).restrict (Set.Icc a (a+1))
    let μ := ν ⊗ₘ κ.prod (Kernel.const X Γ)
    let Z := fun p (z : Ω) => (z.1,observedPair (ouPrecisionClock c v p) z.2)
    (∀ᵐ p ∂ζ, ∀ᵐ x ∂ν, Continuous (fun o => f p (x,o))) →
    (∀ᵐ p ∂ζ, μ[fun z : Ω => F (z.1,z.2.1) | (inferInstance : MeasurableSpace S).comap (Z p)]
      =ᵐ[μ] fun z => f p (Z p z)) →
    Integrable (price ρ v f) (ζ.prod ν) ∧
      (∫ s, price ρ v f s ∂ζ.prod ν) ≤ (1+4*v+4*v^2)*(∫ z, ‖F z‖^2 ∂ν ⊗ₘ κ) := by
  intro ζ μ Z hfc hce
  let W := fun s : ℝ×S => ‖f s.1 s.2‖^2
  let D := fun s : ℝ×S => jac (fun o => f s.1 (s.2.1,o)) s.2.2
  let H := fun s : ℝ×Ω => (s.1,Z s.1 s.2)
  have hHm : Measurable H := by
    have ht : Measurable (ouPrecisionClock c v) := by
      unfold ouPrecisionClock VisitSparePrecisionSpeed.spareLogGain VisitSparePrecisionSpeed.spareVariance
      fun_prop
    unfold H Z observedPair OUIntegratedMark.clock
    fun_prop
  have hb (i : I) : EuclideanSpace.basisFun I ℝ i = basisDir i := EuclideanSpace.basisFun_apply I ℝ i
  have hDM : Measurable (fun s : ℝ×Ω => ∑ i, ‖fderiv ℝ (fun o => f s.1 (s.2.1,o))
        (Z s.1 s.2).2 (EuclideanSpace.basisFun I ℝ i)‖^2) := by
    simp_rw [hb]
    exact hd.comp hHm
  obtain ⟨hWI,hDI,hcap⟩ := actual_projected_value_and_jac ν κ F f hm hF hc hc' ha hv hfc hce
    ((hw.comp hHm).stronglyMeasurable.aestronglyMeasurable) hDM
  simp_rw [hb] at hDI hcap
  let wf := fun s : ℝ×X => ∫ o, W (s.1,(s.2,o)) ∂ρ s.1 s.2
  let df := fun s : ℝ×X => ∫ o, D (s.1,(s.2,o)) ∂ρ s.1 s.2
  obtain ⟨hwI,hwe⟩ := prices_to_observed_fibres ν κ ρ hLo W hw (fun s => sq_nonneg _) hWI
  obtain ⟨hdI,hde⟩ := prices_to_observed_fibres ν κ ρ hLo D hd (fun s => jac_nonneg _ _) hDI
  change Integrable wf (ζ.prod ν) at hwI
  change Integrable df (ζ.prod ν) at hdI
  refine ⟨(hwI.const_mul _).add hdI,?_⟩
  change (∫ s, (1+4*v)*wf s+df s ∂ζ.prod ν) ≤ _
  rw [integral_add (hwI.const_mul _) hdI, integral_const_mul, hwe, hde]
  rw [integral_add (hWI.const_mul _) hDI,integral_const_mul] at hcap
  exact hcap
end
end ColdStartV13.VisitHardMarkPrice
#print axioms ColdStartV13.VisitHardMarkPrice.observed_mark_price
