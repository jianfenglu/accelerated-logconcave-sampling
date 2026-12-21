import ColdStartV13.GainLinearGrowthFlow

/-! A jointly C¹ parameterized autonomous field with linear growth
has a jointly measurable actual clock. The parameter is frozen in the
augmented state, not separately chosen at every conditioning value. -/
namespace ColdStartV13.GainFrozenParameter

open ColdStartV13.GainLinearGrowthFlow
open Set MeasureTheory

noncomputable section

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual autonomous characteristics retain the same external
parameter and vary C¹ with the entire augmented starting state. -/
theorem frozen_characteristics (v : X×E → E) (hv : ContDiff ℝ 1 v)
    (C B : NNReal) (hGrow : ∀ y, ‖v y‖ ≤ (C:ℝ)*‖y‖+B) :
    ∃ Ψ : ℝ → X → E → E,
      (∀ x z, Ψ 0 x z=z) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ x z,
        HasDerivAt (fun u => Ψ u x z) (v (x,Ψ t x z)) t) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ContDiff ℝ 1 (Function.uncurry (Ψ t)) := by
  let V := fun y : X×E => ((0:X),v y)
  have hV : ContDiff ℝ 1 V := contDiff_const.prodMk hv
  have hB : ∀ y, ‖V y‖ ≤ (C:ℝ)*‖y‖+B := by
    intro y
    simpa [V,Prod.norm_def] using hGrow y
  obtain ⟨e,he0,heD,heC,heI⟩ :=
    autonomous_linear_growth_characteristics V hV C B hB (a:=(-1:ℝ)) (b:=2) (by norm_num)
  have hIntro (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : t∈Ioo (-1:ℝ) 2 :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hFirst (t : ℝ) (ht:t∈Icc (-1:ℝ) 2) (y : X×E) :
      (e t y).1=y.1 := by
    have hD (u : ℝ) (hu:u∈Icc (-1:ℝ) 2) :
        HasDerivWithinAt (fun s => (e s y).1) (0:X) (Icc (-1:ℝ) 2) u :=
      (ContinuousLinearMap.fst ℝ X E).hasFDerivAt.comp_hasDerivWithinAt u (heD y u hu)
    have hC (u : ℝ) (hu:u∈Icc (-1:ℝ) 2) :
        HasDerivWithinAt (fun _ : ℝ => y.1) (0:X) (Icc (-1:ℝ) 2) u :=
      hasDerivWithinAt_const u (Icc (-1:ℝ) 2) y.1
    exact autonomous_unique (fun _ : X => 0) contDiff_const (by norm_num) hD hC
      (congrArg Prod.fst (he0 y)) ht
  let start := (e 0).symm
  let Ψ := fun (t : ℝ) (x : X) (z : E) => (e t (start (x,z))).2
  have hzero : (0:ℝ) ∈ Icc (-1:ℝ) 2 := by constructor <;> norm_num
  have hStart (x : X) (z : E) : (start (x,z)).1=x :=
    (hFirst 0 hzero _).symm.trans (congrArg Prod.fst ((e 0).apply_symm_apply (x,z)))
  refine ⟨Ψ,fun x z => congrArg Prod.snd ((e 0).apply_symm_apply (x,z)),?_,?_⟩
  · intro t ht x z
    have ht' := hIntro t ht
    have ht₁ : t∈Icc (-1:ℝ) 2 := Ioo_subset_Icc_self ht'
    have hD : HasDerivAt (fun u => Ψ u x z) (v (e t (start (x,z)))) t := by
      exact ((ContinuousLinearMap.snd ℝ X E).hasFDerivAt.comp_hasDerivWithinAt t
        (heD (start (x,z)) t ht₁)).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
    have hpt : e t (start (x,z)) = (x,Ψ t x z) :=
      Prod.ext ((hFirst t ht₁ _).trans (hStart x z)) rfl
    rwa [← hpt]
  · intro t ht
    have hEC : ContDiff ℝ 1 (e t) := by
      apply contDiffOn_univ.mp
      exact heC.comp ((contDiff_const.prodMk contDiff_id).contDiffOn)
        (fun _ _ => ⟨hIntro t ht,mem_univ _⟩)
    have hIC : ContDiff ℝ 1 start := by
      apply contDiffOn_univ.mp
      exact heI.comp ((contDiff_const.prodMk contDiff_id).contDiffOn)
        (fun _ _ => ⟨by constructor <;> norm_num,mem_univ _⟩)
    exact contDiff_snd.comp (hEC.comp hIC)

/-- If the globally defined vector field is already known to preserve
a given fiber law via any exact characteristics, uniqueness transfers
that result to the new *jointly* chosen characteristics. -/
theorem frozen_preserving_characteristics [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (v : X×E → E) (hv : ContDiff ℝ 1 v)
    (C B : NNReal) (hGrow : ∀ y, ‖v y‖ ≤ (C:ℝ)*‖y‖+B)
    (hFiber : ∀ x, ∃ Φ : ℝ→E→E, (∀ z, Φ 0 z=z) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ z, HasDerivAt (fun u => Φ u z) (v (x,Φ t z)) t) ∧
      ∀ t ∈ Icc (0:ℝ) 1, Measure.map (Φ t) μ=μ) :
    ∃ Ψ : ℝ → X → E → E,
      (∀ x z, Ψ 0 x z=z) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ x z,
        HasDerivAt (fun u => Ψ u x z) (v (x,Ψ t x z)) t) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ContDiff ℝ 1 (Function.uncurry (Ψ t))) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ x, Measure.map (Ψ t x) μ=μ := by
  obtain ⟨Ψ,hzero,hD,hC⟩ := frozen_characteristics v hv C B hGrow
  refine ⟨Ψ,hzero,hD,hC,fun t ht x => ?_⟩
  obtain ⟨Φ,h0,hΦD,hΦ⟩ := hFiber x
  have hvx : ContDiff ℝ 1 (fun z => v (x,z)) := hv.comp (contDiff_const.prodMk contDiff_id)
  have hEq : Ψ t x=Φ t := funext fun z =>
    autonomous_unique (fun z => v (x,z)) hvx zero_le_one
      (fun u hu => (hD u hu x z).hasDerivWithinAt)
      (fun u hu => (hΦD u hu z).hasDerivWithinAt)
      ((hzero x z).trans (h0 z).symm) ht
  rw [hEq,hΦ t ht]

end
end ColdStartV13.GainFrozenParameter
