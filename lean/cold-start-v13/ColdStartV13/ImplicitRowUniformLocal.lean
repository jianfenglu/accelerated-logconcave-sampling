import ColdStartV13.ImplicitRowFinitePrimitive
import ColdStartV13.ImplicitRowAffinePush
import ColdStartV13.ImplicitRowLinearSplit

/-!
# Local ordered tensor caps for the Appendix A H=aI specialization

The analytic source's Gaussian Sobolev bound uses H=aI, so the
normalized reference energy is Euclidean. Every actual affine
input push is contractive in this reference; this lets the exact
ordered composition stay in the same geometry pointwise, with
no separate local energy measurability hypotheses.
-/

namespace ColdStartV13.ImplicitRowUniformLocal

open Finset ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowStars ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowAffineExpansion
open ColdStartV13.ImplicitRowAffineStars ColdStartV13.ImplicitRowGeometricStar
open ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.ImplicitRowSelectionAverage ColdStartV13.ImplicitRowSelectedControls
open ColdStartV13.ImplicitRowFinitePrimitive ColdStartV13.ImplicitRowAffinePush
open ColdStartV13.ImplicitRowLinearSplit
open private ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm from ColdStartV13.ImplicitRowTestedSlots
open private ColdStartV13.ImplicitRowFinitePrimitive.child_eq_rename
  ColdStartV13.ImplicitRowFinitePrimitive.root_eq_coeff
  ColdStartV13.ImplicitRowFinitePrimitive.invalid_selection_zero
  ColdStartV13.ImplicitRowFinitePrimitive.invalid_factor_zero
  ColdStartV13.ImplicitRowFinitePrimitive.valid_factor_eq
  ColdStartV13.ImplicitRowFinitePrimitive.zero_allSplits
  from ColdStartV13.ImplicitRowFinitePrimitive
open scoped ContDiff

noncomputable section

variable {ι J : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem jet_add_pointwise (Y d : V ι→J→V ι)
    (hY : ∀ j, ContDiff ℝ ω (fun z=>Y z j))
    (hd : ∀ j, ContDiff ℝ ω (fun z=>d z j)) (x : V ι) (j : J) :
    jet (fun z=>Y z j) x = uJet Y d x j + dJet d x j := by
  ext k v
  have he : (fun z=>Y z j) = fun z=>(Y z j-d z j)+d z j := by funext z; abel
  have h1 := (hY j).sub (hd j)
  have h2 := hd j
  rw [he]
  simp only [uJet,dJet,jet,FormalMultilinearSeries.add_apply,add_apply,
    fun_iteratedFDeriv_add_apply (h1.of_le (by simp)).contDiffAt (h2.of_le (by simp)).contDiffAt,
    smul_add]

set_option maxHeartbeats 650000 in
/-- Local root and affine coefficients control the full ordered
term in the exact H=aI reference, for arbitrary (including
continuum) row labels. -/
theorem ordered_uniform_controls (f : J→V ι→V ι) (Y d : V ι→J→V ι)
    (hY : ∀ j,ContDiff ℝ ω (fun z=>Y z j)) (hd : ∀ j,ContDiff ℝ ω (fun z=>d z j))
    (x : V ι) {a : ℝ} (ha : 0≤a)
    (hForce : ∀ j k, 0<k →
      allSplits (coeffTensor (fJet f Y x j k)) (a*(2:ℝ)^k) ∧
      allTests (coeffTensor (fJet f Y x j k)) (fun _ w=>Real.sqrt (energy w)) (a*(2:ℝ)^k))
    (hAffine : ∀ j, allSplits (coeffTensor (dJet d x j 1)) 1)
    (hdZero : ∀ j k, 1<k → dJet d x j k=0)
    (hPush : ∀ {k : ℕ} (γ : Composition k) (s : Fin γ.length)
      (e : Fin (γ.blocks.get s) ≃ PUnit.{1}) (j : J) (w : ι→ℝ),
      energy (affinePush e
        (childCoeff γ.blocks (fun p=>dJet d x j (γ.blocks.get p)) s) w)≤energy w)
    (c : ℕ→ℝ) {n : ℕ} (hn : 0<n)
    (hbud : ∀ l,0<l → l≤n →
      c l ∈ budgetSet (rowTensor Y d x l) (fun _ w=>Real.sqrt (energy w))) :
    (∀ γ : Composition n,0≤geomFactor c γ) ∧
    ∀ j (γ : Composition n),
      allSplits (orderedTensor f Y x j γ) (a*geomFactor c γ) ∧
      allTests (orderedTensor f Y x j γ) (fun _ w=>Real.sqrt (energy w)) (a*geomFactor c γ) := by
  classical
  let b (γ : Composition n) (β : Fin γ.length→Bool) := a*selectionFactor c γ β
  let children (γ : Composition n) (β : Fin γ.length→Bool) (j : J) :=
    childCoeff γ.blocks (selectedChild γ (uJet Y d x j) (dJet d x j) β)
  have hc (γ : Composition n) (p : Fin γ.length) : 0≤c (γ.blocksFun p) :=
    (hbud _ (γ.blocks_pos (γ.blocksFun_mem_blocks p)) (γ.blocksFun_le p)).1
  have hfactor (γ : Composition n) (β : Fin γ.length→Bool) : 0≤selectionFactor c γ β := by
    unfold selectionFactor
    refine mul_nonneg (by positivity) (prod_nonneg fun p _=>?_ )
    by_cases hb : β p=true
    · by_cases h1 : γ.blocksFun p=1 <;> simp [hb,h1]
    · simpa [hb] using hc γ p
  have hb (γ : Composition n) (β : Fin γ.length→Bool) : 0≤b γ β := mul_nonneg ha (hfactor γ β)
  have hsum (γ : Composition n) : (∑ β,b γ β)=a*geomFactor c γ := by
    simp only [b,← mul_sum,selectionFactor_sum]
  have hTerm (j : J) (γ : Composition n) (β : Fin γ.length→Bool) :
      allSplits (selectedTensor γ (fJet f Y x j) (uJet Y d x j) (dJet d x j) β) (b γ β) ∧
      allTests (selectedTensor γ (fJet f Y x j) (uJet Y d x j) (dJet d x j) β)
        (fun _ w=>Real.sqrt (energy w)) (b γ β) := by
    by_cases hv : valid γ β
    · let fl := flags γ β hv
      let leaf := leafFactor c γ β
      have hleaf (p : Fin γ.length) : 0≤leaf p := by
        by_cases ht : β p=true
        · simp [leaf,leafFactor,ht]
        · simpa [leaf,leafFactor,ht] using hc γ p
      have hleaf1 (p : Fin γ.length) (hp : (fl p).isSome) : leaf p = 1 := by
        by_cases ht : β p=true
        · simp [leaf,leafFactor,ht]
        · simp [fl,flags,ht] at hp
      have hchild (p : Fin γ.length) : allSplits (children γ β j p) (leaf p) := by
        unfold children
        rw [ColdStartV13.ImplicitRowFinitePrimitive.child_eq_rename]
        apply allSplits_rename
        by_cases ht : β p=true
        · have hp : γ.blocks.get p = 1 := hv p ht
          simp only [selectedChild,ht,ite_true,leaf,leafFactor]
          rw [hp]
          exact hAffine j
        · simp only [selectedChild,ht,leaf,leafFactor]
          change allSplits (rowTensor Y d x (γ.blocks.get p) j) (c (γ.blocks.get p))
          exact ((hbud (γ.blocks.get p) (γ.blocks_pos (List.get_mem _ _))
            (γ.blocks_le (List.get_mem _ _))).2 j).1
      have htest (p : Fin γ.length) (hp : fl p = none) :
          allTests (children γ β j p) (fun _ w=>Real.sqrt (energy w)) (leaf p) := by
        have ht : β p≠true := by
          intro hh
          simp [fl,flags,hh] at hp
        unfold children
        rw [ColdStartV13.ImplicitRowFinitePrimitive.child_eq_rename]
        simp only [selectedChild,ht,leaf,leafFactor]
        change allTests (rename (Equiv.sumComm PUnit.{1} (Fin (γ.blocks.get p)))
          (rowTensor Y d x (γ.blocks.get p) j)) _ (c (γ.blocks.get p))
        have hh := ((hbud (γ.blocks.get p) (γ.blocks_pos (List.get_mem _ _))
          (γ.blocks_le (List.get_mem _ _))).2 j).2
        exact allTests_rename (Equiv.sumComm PUnit.{1} (Fin (γ.blocks.get p))) hh
      have hF := hForce j γ.length (γ.length_pos_of_pos hn)
      have hG := selectedTensor_geometric_controls γ (fJet f Y x j) (uJet Y d x j)
        (dJet d x j) β fl (a:=a*(2:ℝ)^γ.length) (fun _ w=>energy w) (fun _ _ w=>energy w) (mul_nonneg ha (by positivity))
        hleaf hleaf1 (by simpa only [ColdStartV13.ImplicitRowFinitePrimitive.root_eq_coeff] using hF.1) (by simpa only [ColdStartV13.ImplicitRowFinitePrimitive.root_eq_coeff] using hF.2)
        hchild htest
      have hroute (s : PUnit.{1}⊕Fin n) (w : ι→ℝ) :
          routedEnergy γ.blocks (children γ β j) fl (fun _ w=>energy w)
            (fun _ _ w=>energy w) ((compositionExterior γ).symm s) w≤energy w := by
        let p := (compositionExterior γ).symm s
        obtain ⟨r,hr⟩ := (externalEquiv γ.blocks PUnit.{1}).surjective p
        have hr' : (externalEquiv γ.blocks PUnit.{1}).symm ((compositionExterior γ).symm s) = r := by
          change (externalEquiv γ.blocks PUnit.{1}).symm p = _
          rw [← hr,Equiv.symm_apply_apply]
        simp only [routedEnergy,renameGeometry,hr']
        rcases r with o|⟨l,z⟩
        · exact le_rfl
        · cases he : fl l with
          | none => simp only [he]; exact le_rfl
          | some e =>
            have ht : β l=true := by
              by_contra hf
              simp [fl,flags,hf] at he
            have hh : children γ β j l =
                childCoeff γ.blocks (fun p=>dJet d x j (γ.blocks.get p)) l := by
              funext v
              simp [children,childCoeff,selectedChild,ht]
            simpa only [he,hh] using hPush γ l e j w
      have heq : a*(2:ℝ)^γ.length*(∏ t,leaf t)=b γ β := by
        simp only [b,ColdStartV13.ImplicitRowFinitePrimitive.valid_factor_eq c γ β hv,← mul_assoc,leaf]
      refine ⟨heq ▸ hG.1,fun s w=>?_⟩
      exact (heq ▸ (hG.2 s w)).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hroute s w)) (hb γ β))
    · rw [ColdStartV13.ImplicitRowFinitePrimitive.invalid_selection_zero γ _ _ _ β (hdZero j) hv,
        show b γ β = 0 by simp [b,ColdStartV13.ImplicitRowFinitePrimitive.invalid_factor_zero c γ β hv]]
      refine ⟨ColdStartV13.ImplicitRowFinitePrimitive.zero_allSplits,fun s w=>?_⟩
      simp [hsNorm,ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm,testAt,energy]

  refine ⟨?_,?_⟩
  · intro γ
    rw [← selectionFactor_sum]
    exact sum_nonneg (fun β _ => hfactor γ β)
  · intro j γ
    have hp := compAlongComposition_selected_controls γ (fJet f Y x j) (uJet Y d x j)
      (dJet d x j) (b γ) (fun β _ w=>b γ β*Real.sqrt (energy w))
      (fun β=>(hTerm j γ β).1) (fun β s w=>by simpa only [one_mul] using (hTerm j γ β).2 s w)
    unfold orderedTensor
    rw [jet_add_pointwise Y d hY hd x j]
    refine ⟨(hsum γ) ▸ hp.1,fun s w=>?_⟩
    have hT := hp.2 s w
    simpa only [one_mul,← sum_mul,hsum γ,fJet] using hT

end
end ColdStartV13.ImplicitRowUniformLocal
