import ColdStartV13.ImplicitRowSelectionAverage
import ColdStartV13.ImplicitRowGeometricStar

/-!
# Finite same-ambient implicit row bound from primitive derivative estimates

The coefficient recurrence uses only bounds on the actual outer
force jets and the normalized affine first derivatives, two local
quadratic comparisons, and the row sum. All ordered Taylor terms are
derived, including the special treatment of a tested affine input.
-/

namespace ColdStartV13.ImplicitRowFinitePrimitive

open Finset ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowStars ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowAffineExpansion
open ColdStartV13.ImplicitRowAffineStars ColdStartV13.ImplicitRowGeometricStar
open ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.ImplicitRowSelectionAverage
open private ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm from ColdStartV13.ImplicitRowTestedSlots
open scoped ContDiff

noncomputable section

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]

/-- A Boolean selection is admissible if each affine child is
first order. Other selections vanish in the actual composition. -/
def valid {n : ℕ} (γ : Composition n) (β : Fin γ.length→Bool) : Prop :=
  ∀ j, β j = true → γ.blocksFun j = 1

/-- For admissible choices, mark precisely the selected affine leaves. -/
def flags {n : ℕ} (γ : Composition n) (β : Fin γ.length→Bool) (hv : valid γ β) :
    AffineFlags γ.blocks := fun j =>
  if hb : β j = true then some ((finCongr (hv j hb)).trans (Equiv.equivPUnit (Fin 1))) else none

/-- Exact unit-normalized coefficient of a selected leaf. -/
def leafFactor {n : ℕ} (c : ℕ→ℝ) (γ : Composition n) (β : Fin γ.length→Bool)
    (j : Fin γ.length) : ℝ := if β j then 1 else c (γ.blocksFun j)

/-- Root force coefficient, displacement coefficient and fixed
affine contribution, restricted to one actual expansion site. -/
def fJet (f : J→V ι→V ι) (Y : V ι→J→V ι) (x : V ι) (j : J) :
    FormalMultilinearSeries ℝ (V ι) (V ι) := jet (f j) (Y x j)

def uJet (Y d : V ι→J→V ι) (x : V ι) (j : J) :
    FormalMultilinearSeries ℝ (V ι) (V ι) := jet (fun z=>Y z j-d z j) x

def dJet (d : V ι→J→V ι) (x : V ι) (j : J) :
    FormalMultilinearSeries ℝ (V ι) (V ι) := jet (fun z=>d z j) x

private theorem child_eq_rename (l : List ℕ)
    (w : ∀ j : Fin l.length, V ι [×(l.get j)]→L[ℝ] V ι) (j : Fin l.length) :
    childCoeff l w j = rename (Equiv.sumComm PUnit.{1} (Fin (l.get j))) (coeffTensor (w j)) := by
  rfl

private theorem root_eq_coeff (l : List ℕ) (w : V ι [×l.length]→L[ℝ] V ι) :
    rootCoeff l w = coeffTensor w := rfl

omit [DecidableEq ι] in
private theorem actual_jet_add (Y d : V ι→J→V ι)
    (hY : ContDiff ℝ ω Y) (hd : ContDiff ℝ ω d) (x : V ι) (j : J) :
    jet (fun z=>Y z j) x = uJet Y d x j + dJet d x j := by
  ext k v
  have he : (fun z=>Y z j) = fun z=>(Y z j-d z j)+d z j := by funext z; abel
  have h1 := (contDiff_pi.mp hY j).sub (contDiff_pi.mp hd j)
  have h2 := contDiff_pi.mp hd j
  rw [he]
  simp only [uJet,dJet,jet,FormalMultilinearSeries.add_apply,add_apply,
    fun_iteratedFDeriv_add_apply (h1.of_le (by simp)).contDiffAt (h2.of_le (by simp)).contDiffAt,
    smul_add]

omit [DecidableEq ι] in
private theorem norm_zero_test {S : Type*} [Fintype S] [DecidableEq S] (s : S) (w : ι→ℝ) :
    hsNorm (testAt (0 : Tensor S ι) s w) = 0 := by
  simp [testAt,hsNorm,ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm,energy]

omit [DecidableEq ι] in
private theorem zero_allSplits {S : Type*} [Fintype S] :
    allSplits (0 : Tensor S ι) 0 := by
  intro p hp hp' u v
  simp only [flatten,Pi.zero_apply,action,zero_mul,sum_const_zero,mul_zero,abs_zero,le_refl]

private theorem invalid_selection_zero {n : ℕ}
    (γ : Composition n) (q u d : FormalMultilinearSeries ℝ (V ι) (V ι)) (β : Fin γ.length→Bool)
    (hz : ∀ k,1<k → d k = 0) (hv : ¬valid γ β) :
    selectedTensor γ q u d β = 0 := by
  classical
  obtain ⟨j,hb,hj⟩ : ∃ j, β j = true ∧ γ.blocksFun j ≠ 1 := by
    simpa [valid,not_forall,not_imp] using hv
  have hj' := γ.one_le_blocksFun j
  apply ColdStartV13.ImplicitRowSelectedControls.selectedTensor_of_zero_child γ q u d β j
  simpa only [selectedChild,hb,ite_true] using hz (γ.blocks.get j) (by change 1<γ.blocksFun j; omega)

private theorem invalid_factor_zero {n : ℕ} (c : ℕ→ℝ)
    (γ : Composition n) (β : Fin γ.length→Bool) (hv : ¬valid γ β) :
    selectionFactor c γ β = 0 := by
  classical
  obtain ⟨j,hb,hj⟩ : ∃ j, β j = true ∧ γ.blocksFun j ≠ 1 := by
    simpa [valid,not_forall,not_imp] using hv
  unfold selectionFactor
  rw [prod_eq_zero (mem_univ j) (by simp [hb,hj]),mul_zero]

private theorem valid_factor_eq {n : ℕ} (c : ℕ→ℝ)
    (γ : Composition n) (β : Fin γ.length→Bool) (hv : valid γ β) :
    selectionFactor c γ β = (2:ℝ)^γ.length * ∏ j,leafFactor c γ β j := by
  unfold selectionFactor
  congr 1
  apply prod_congr rfl
  intro j _
  by_cases hb : β j = true
  · simp [leafFactor,hb,hv j hb]
  · simp [leafFactor,hb]

omit [DecidableEq ι] in
private theorem routes_nonneg {n : ℕ} (γ : Composition n)
    (ch : ChildTensors γ.blocks ι) (fl : AffineFlags γ.blocks)
    (Q H : (ι→ℝ)→ℝ) (hQ : ∀ w,0≤Q w) (hH : ∀ w,0≤H w)
    (s : ExternalSlots γ.blocks PUnit.{1}) (w : ι→ℝ) :
    0≤routedEnergy γ.blocks ch fl (fun _ v=>Q v) (fun _ _ v=>H v) s w := by
  obtain ⟨r,rfl⟩ := (externalEquiv γ.blocks PUnit.{1}).surjective s
  rcases r with i|⟨j,k⟩
  · simpa only [routedEnergy,renameGeometry,Equiv.symm_apply_apply] using hQ w
  · cases he : fl j with
    | none => simpa only [routedEnergy,renameGeometry,Equiv.symm_apply_apply,he] using hH w
    | some e => simpa only [routedEnergy,renameGeometry,Equiv.symm_apply_apply,he] using hQ (affinePush e (ch j) w)


set_option maxHeartbeats 900000 in
/-- Finite same-ambient normalized Appendix A row estimate with no
hypothesis on a composed term. The local force and affine quadratic
comparisons are stated on the actual factors. Affine coefficients
beyond degree one are zero, and the linear affine factor has split
cap one. Both raw and tested row caps are obtained together. -/
theorem actual_finite_primitive_row_bound
    (A : J→J→ℝ) (f : J→V ι→V ι) (Y d : V ι→J→V ι)
    (hY : ContDiff ℝ ω Y) (hd : ContDiff ℝ ω d) (hf : ∀ j, ContDiff ℝ ω (f j))
    (h : ∀ x i, Y x i-d x i = ∑ j, A i j • f j (Y x j))
    (x : V ι) {a L : ℝ} (ha : 0≤a) (hL : 0≤L) (hα : a*L≤1/8)
    (hrow : ∀ i, ∑ j, |A i j|≤L)
    (Q : J→(ι→ℝ)→ℝ) (H : (ι→ℝ)→ℝ)
    (hQ : ∀ j w,0≤Q j w) (hH : ∀ w,0≤H w)
    {m : ℝ} (hm : 0<m) (hCoerc : ∀ w,m*Real.sqrt (energy w) ≤ Real.sqrt (H w))
    (hForce : ∀ j k, 0<k →
      allSplits (coeffTensor (fJet f Y x j k)) (a*(2:ℝ)^k) ∧
      allTests (coeffTensor (fJet f Y x j k)) (fun _ w=>Real.sqrt (Q j w)) (a*(2:ℝ)^k))
    (hAffine : ∀ j, allSplits (coeffTensor (dJet d x j 1)) 1)
    (hdZero : ∀ j k, 1<k → dJet d x j k=0)
    (hRoot : ∀ i w, ∑ j, |A i j| * Q j w ≤ L*H w)
    (hPushed : ∀ {k : ℕ} (γ : Composition k) (s : Fin γ.length)
      (e : Fin (γ.blocks.get s) ≃ PUnit.{1}) (i : J) (w : ι→ℝ),
      ∑ j, |A i j| * Q j (affinePush e
        (childCoeff γ.blocks (fun p=>dJet d x j (γ.blocks.get p)) s) w) ≤ L*H w)
    {k : ℕ} (hk : 0<k) :
    (a*L)*(8:ℝ)^k ∈ budgetSet (rowTensor Y d x k) (fun _ w=>Real.sqrt (H w)) := by
  classical
  apply actual_finite_normalized_row_bound A f Y d hY hf h x ha hL hα hrow H hH hm hCoerc _ hk
  intro c n hn hbud
  let b (γ : Composition n) (β : Fin γ.length→Bool) := a*selectionFactor c γ β
  let children (γ : Composition n) (β : Fin γ.length→Bool) (j : J) :=
    childCoeff γ.blocks (selectedChild γ (uJet Y d x j) (dJet d x j) β)
  let E (j : J) (γ : Composition n) (β : Fin γ.length→Bool) (s : PUnit.{1}⊕Fin n) (w : ι→ℝ) :=
    if hv : valid γ β then
      routedEnergy γ.blocks (children γ β j) (flags γ β hv) (fun _ v=>Q j v) (fun _ _ v=>H v)
        ((compositionExterior γ).symm s) w
    else 0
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
  have hE (j : J) (γ : Composition n) (β : Fin γ.length→Bool) (s : PUnit.{1}⊕Fin n) (w : ι→ℝ) :
      0≤E j γ β s w := by
    by_cases hv : valid γ β
    · simpa only [E,hv,dite_eq_left] using
        routes_nonneg γ (children γ β j) (flags γ β hv) (Q j) H (hQ j) hH ((compositionExterior γ).symm s) w
    · simp [E,hv]
  have hErow (i : J) (γ : Composition n) (β : Fin γ.length→Bool)
      (s : PUnit.{1}⊕Fin n) (w : ι→ℝ) : ∑ j, |A i j| *E j γ β s w ≤ L*H w := by
    by_cases hv : valid γ β
    · let p := (compositionExterior γ).symm s
      obtain ⟨r,hr⟩ := (externalEquiv γ.blocks PUnit.{1}).surjective p
      have hr' : (externalEquiv γ.blocks PUnit.{1}).symm ((compositionExterior γ).symm s) = r := by
        change (externalEquiv γ.blocks PUnit.{1}).symm p = _
        rw [← hr,Equiv.symm_apply_apply]
      simp only [E,hv,dite_eq_left,routedEnergy,renameGeometry,hr']
      rcases r with o|⟨l,z⟩
      · exact hRoot i w
      · cases he : flags γ β hv l with
        | none =>
          simpa only [he] using ColdStartV13.ImplicitRowTestWeighted.reference_hessian_budget
            (fun j=>|A i j|) (hH w) (hrow i)
        | some e =>
          have ht : β l=true := by
            by_contra hf
            simp [flags,hf] at he
          have hh (j : J) : children γ β j l =
              childCoeff γ.blocks (fun p=>dJet d x j (γ.blocks.get p)) l := by
            funext v
            simp [children,childCoeff,selectedChild,ht]
          simpa only [he,hh] using hPushed γ l e i w
    · simp [E,hv,mul_nonneg hL (hH w)]
  have hTerm (j : J) (γ : Composition n) (β : Fin γ.length→Bool) :
      allSplits (selectedTensor γ (fJet f Y x j) (uJet Y d x j) (dJet d x j) β) (b γ β) ∧
      allTests (selectedTensor γ (fJet f Y x j) (uJet Y d x j) (dJet d x j) β)
        (fun s w=>Real.sqrt (E j γ β s w)) (b γ β) := by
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
        rw [child_eq_rename]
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
          allTests (children γ β j p) (fun _ w=>Real.sqrt (H w)) (leaf p) := by
        have ht : β p≠true := by
          intro hh
          simp [fl,flags,hh] at hp
        unfold children
        rw [child_eq_rename]
        simp only [selectedChild,ht,leaf,leafFactor]
        change allTests (rename (Equiv.sumComm PUnit.{1} (Fin (γ.blocks.get p)))
          (rowTensor Y d x (γ.blocks.get p) j)) _ (c (γ.blocks.get p))
        have hh := ((hbud (γ.blocks.get p) (γ.blocks_pos (List.get_mem _ _))
          (γ.blocks_le (List.get_mem _ _))).2 j).2
        exact allTests_rename (Equiv.sumComm PUnit.{1} (Fin (γ.blocks.get p))) hh
      have hF := hForce j γ.length (γ.length_pos_of_pos hn)
      have hG := selectedTensor_geometric_controls γ (fJet f Y x j) (uJet Y d x j)
        (dJet d x j) β fl (a:=a*(2:ℝ)^γ.length) (fun _ w=>Q j w) (fun _ _ w=>H w) (mul_nonneg ha (by positivity))
        hleaf hleaf1 (by simpa only [root_eq_coeff] using hF.1) (by simpa only [root_eq_coeff] using hF.2)
        hchild htest
      simpa only [b,valid_factor_eq c γ β hv,← mul_assoc,E,hv,dite_eq_left,children,fl,leaf] using hG
    · rw [invalid_selection_zero γ _ _ _ β (hdZero j) hv,
        show b γ β = 0 by simp [b,invalid_factor_zero c γ β hv]]
      refine ⟨zero_allSplits,fun s w=>?_⟩
      simp [hsNorm,ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm,testAt,energy]
  let M (j : J) (γ : Composition n) (s : PUnit.{1}⊕Fin n) (w : ι→ℝ) :=
    averageEnergy (b γ) (fun β=>E j γ β s w)
  refine ⟨M,?_,fun j γ s w=>averageEnergy_nonneg _ _ (hb γ) (fun β=>hE j γ β s w),
    ?_,?_,?_⟩
  · intro γ
    rw [← selectionFactor_sum]
    exact sum_nonneg (fun β _ => hfactor γ β)
  · intro i γ s w
    exact averageEnergy_row_bound (b γ) (fun j=>|A i j|) (fun j β=>E j γ β s w)
      (hb γ) hL (hH w) (fun β=>hErow i γ β s w)
  · intro j γ
    have hp := affineExpansion_rms_controls γ (fJet f Y x j) (uJet Y d x j) (dJet d x j)
      (b γ) (fun β=>E j γ β) (hb γ) (fun β=>hE j γ β)
      (fun β=>(hTerm j γ β).1) (fun β=>(hTerm j γ β).2)
    rw [hsum] at hp
    unfold orderedTensor
    rw [actual_jet_add Y d hY hd x j]
    exact hp.1
  · intro j γ
    have hp := affineExpansion_rms_controls γ (fJet f Y x j) (uJet Y d x j) (dJet d x j)
      (b γ) (fun β=>E j γ β) (hb γ) (fun β=>hE j γ β)
      (fun β=>(hTerm j γ β).1) (fun β=>(hTerm j γ β).2)
    rw [hsum] at hp
    unfold orderedTensor
    rw [actual_jet_add Y d hY hd x j]
    intro s w
    rw [one_mul]
    exact hp.2 s w

end
end ColdStartV13.ImplicitRowFinitePrimitive
