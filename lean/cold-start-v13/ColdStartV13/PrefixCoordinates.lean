import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Exact last-coordinate splitting of finite Cartesian space -/
namespace ColdStartV13.PrefixCoordinates

open MeasureTheory Set Function
open scoped ENNReal

noncomputable section

abbrev Vec (n : ℕ) := Fin n → ℝ

def splitLast (n : ℕ) : Vec (n+1) ≃ₗᵢ[ℝ] (Vec n × ℝ) where
  toFun x := (Fin.init x,x (Fin.last n))
  invFun x := Fin.snoc x.1 x.2
  left_inv := Fin.snoc_init_self
  right_inv := by
    rintro ⟨x,y⟩
    apply Prod.ext
    · change Fin.init (@Fin.snoc n (fun _ => ℝ) x y) = x
      exact Fin.init_snoc ..
    · change (@Fin.snoc n (fun _ => ℝ) x y) (Fin.last n) = y
      exact Fin.snoc_last ..
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change max ‖Fin.init x‖ ‖x (Fin.last n)‖ = ‖x‖
    apply le_antisymm
    · rw [max_le_iff]
      refine ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr (fun j => ?_),
        norm_le_pi_norm _ _⟩
      exact norm_le_pi_norm x j.castSucc
    · have h0 : 0 ≤ max ‖Fin.init x‖ ‖x (Fin.last n)‖ := (norm_nonneg _).trans (le_max_left _ _)
      apply (pi_norm_le_iff_of_nonneg h0).mpr
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · exact le_max_right _ _
      · exact (norm_le_pi_norm (Fin.init x) i).trans (le_max_left _ _)

def splitHomeo (n : ℕ) : Vec (n+1) ≃ₜ (Vec n × ℝ) :=
  (splitLast n).toContinuousLinearEquiv.toHomeomorph

theorem split_measurePreserving (n : ℕ) :
    MeasurePreserving (splitHomeo n) volume volume := by
  have h := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)
  have hSwap : MeasurePreserving (Prod.swap : (ℝ × Vec n) → (Vec n × ℝ)) volume volume := by
    rw [Measure.volume_eq_prod ℝ (Vec n), Measure.volume_eq_prod (Vec n) ℝ]
    exact Measure.measurePreserving_swap
  have hM := hSwap.comp h
  convert hM using 1
  funext x
  simp [splitHomeo,splitLast,MeasurableEquiv.piFinSuccAbove,Fin.insertNthEquiv,Prod.swap,Function.comp_apply]
  rfl

theorem map_weighted_of_preserving {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} (Q : A ≃ᵐ B) (hM : MeasurePreserving Q μ ν)
    {f : A → ℝ≥0∞} (_hf : Measurable f) :
    (μ.withDensity f).map Q = ν.withDensity (f ∘ Q.symm) := by
  ext s hs
  rw [Measure.map_apply Q.measurable hs,withDensity_apply _ (hs.preimage Q.measurable),
    withDensity_apply _ hs,← lintegral_indicator (hs.preimage Q.measurable),← lintegral_indicator hs]
  rw [hM.lintegral_map_equiv _ Q]
  apply lintegral_congr
  intro x
  by_cases hx : Q x ∈ s
  · rw [indicator_of_mem (show x ∈ Q ⁻¹' s from hx),indicator_of_mem hx]
    simp
  · rw [indicator_of_notMem (show x ∉ Q ⁻¹' s from hx),indicator_of_notMem hx]

def law {n : ℕ} (f : Vec n → ℝ) : Measure (Vec n) :=
  (volume : Measure (Vec n)).withDensity (fun u => ENNReal.ofReal (f u))

theorem law_probability {n : ℕ} {f : Vec n → ℝ} (hi : Integrable f volume)
    (hf : ∀ x, 0 ≤ f x) (hMass : ∫ x, f x ∂volume = 1) :
    IsProbabilityMeasure (law f) := by
  constructor
  rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hf),hMass,ENNReal.ofReal_one]

end
end ColdStartV13.PrefixCoordinates
