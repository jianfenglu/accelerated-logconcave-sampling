import ColdStartV13.ImplicitRowAffineExpansion
import ColdStartV13.ImplicitRowAffineStars

/-!
# Actual tested Fréchet compositions with selected affine children

The checked star controls apply to the exact selected Fréchet
chain-rule term. Summing over the choice of child type preserves
the tested application through the actual selected affine map.
-/

namespace ColdStartV13.ImplicitRowSelectedControls

open Finset ColdStartV13.GaussianSobolev
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowStars ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowAffineStars ColdStartV13.ImplicitRowAffineExpansion
open ColdStartV13.ImplicitRowTensorSums

noncomputable section

variable {ι : Type*} [Fintype ι]

private theorem splitInst {S : Type*} {f f' : Fintype S}
    {t : Tensor S ι} {c : ℝ} (h : @allSplits S ι f _ t c) :
    @allSplits S ι f' _ t c := by
  have he : f=f' := Subsingleton.elim _ _
  subst f'; exact h

private theorem testInst {S : Type*} {f f' : Fintype S}
    {t : Tensor S ι} {G : S→(ι→ℝ)→ℝ} {c : ℝ} (h : @allTests S ι f _ t G c) :
    @allTests S ι f' _ t G c := by
  have he : f=f' := Subsingleton.elim _ _
  subst f'; exact h

variable [DecidableEq ι]

/-- Exact mixed tested geometry on the naturally ordered global slots
of the selected Fréchet composition. -/
def selectedGeometry {n : ℕ} (c : Composition n) (u d : FormalMultilinearSeries ℝ (V ι) (V ι))
    (β : Fin c.length→Bool) (a : ℝ) (b : Fin c.length→ℝ) (flags : AffineFlags c.blocks)
    (G : (PUnit.{1}⊕Fin c.length)→(ι→ℝ)→ℝ) (H : ChildGeometry c.blocks ι) :
    (PUnit.{1}⊕Fin n)→(ι→ℝ)→ℝ :=
  renameGeometry (compositionExterior c) (mixedStarGeometry c.blocks PUnit.{1}
    a b (childCoeff c.blocks (selectedChild c u d β)) flags G H)

/-- Checked control of the actual selected term, including the
physical test vector passed to the neighboring force for each
affine-marked child. -/
theorem selectedTensor_controls {n : ℕ} (c : Composition n)
    (q u d : FormalMultilinearSeries ℝ (V ι) (V ι))
    (β : Fin c.length→Bool) (flags : AffineFlags c.blocks)
    {a : ℝ} {b : Fin c.length→ℝ}
    {G : (PUnit.{1}⊕Fin c.length)→(ι→ℝ)→ℝ} {H : ChildGeometry c.blocks ι}
    (ha : 0≤a) (hb : ∀ j,0≤b j)
    (hQ : allSplits (rootCoeff c.blocks (q c.length)) a)
    (hQt : allTests (rootCoeff c.blocks (q c.length)) G 1)
    (hP : ∀ j, allSplits (childCoeff c.blocks (selectedChild c u d β) j) (b j))
    (hPt : ∀ j, flags j = none → allTests (childCoeff c.blocks (selectedChild c u d β) j) (H j) 1) :
    allSplits (selectedTensor c q u d β) (a*∏ j,b j) ∧
      allTests (selectedTensor c q u d β) (selectedGeometry c u d β a b flags G H) 1 := by
  have hl (j : Fin c.blocks.length) : 0<c.blocks.get j := c.blocks_pos (List.get_mem _ _)
  have h := mixed_star_controls c.blocks PUnit.{1} hl flags ha hb hQ hQt hP hPt
  let hF : Fintype (ExternalSlots c.blocks PUnit.{1}) :=
    Fintype.ofEquiv (PUnit.{1}⊕Fin n) (compositionExterior c).symm
  exact ⟨allSplits_rename (compositionExterior c) (splitInst h.1),
    allTests_rename (compositionExterior c) (testInst h.2)⟩

/-- Exact selection-sum allowances for the original unsplit actual
chain-rule term, using the exact selection expansion. -/
theorem compAlongComposition_selected_controls {n : ℕ} (c : Composition n)
    (q u d : FormalMultilinearSeries ℝ (V ι) (V ι))
    (C : (Fin c.length→Bool)→ℝ)
    (G : (Fin c.length→Bool)→(PUnit.{1}⊕Fin n)→(ι→ℝ)→ℝ)
    (hC : ∀ β,allSplits (selectedTensor c q u d β) (C β))
    (hG : ∀ β,allTests (selectedTensor c q u d β) (G β) 1) :
    allSplits (coeffTensor (q.compAlongComposition (u+d) c)) (∑ β, C β) ∧
    allTests (coeffTensor (q.compAlongComposition (u+d) c)) (fun s w => ∑ β, G β s w) 1 := by
  rw [affineExpansion]
  constructor
  · simpa only [abs_one,one_mul] using
      allSplits_linearCombination (fun _=>1) C _ hC
  · simpa only [abs_one,one_mul] using
      allTests_linearCombination (fun _=>1) _ G (fun _=>1) hG

/-- If a selected higher-order child coefficient vanishes, the actual
composition term vanishes. This applies in particular to any selected
nonlinear-degree coefficient of an affine series. -/
theorem selectedTensor_of_zero_child {n : ℕ} (c : Composition n)
    (q u d : FormalMultilinearSeries ℝ (V ι) (V ι))
    (β : Fin c.length→Bool) (j : Fin c.length)
    (hz : selectedChild c u d β j = 0) :
    selectedTensor c q u d β = 0 := by
  funext z
  rw [selectedTensor_eval]
  have h0 : (fun k => (selectedChild c u d β k)
        (fun p=>basisDir (z (.inr (c.embedding k p))))) j = 0 := by simp [hz]
  rw [(q c.length).map_coord_zero j h0]
  rfl

end
end ColdStartV13.ImplicitRowSelectedControls
