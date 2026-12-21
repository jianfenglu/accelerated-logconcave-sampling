import ColdStartV13.ImplicitRowIntegralMajorant
import ColdStartV13.ImplicitRowFinitePrimitive

/-!
# Exact anisotropic continuum primitive-to-row theorem

The actual ordered expansion and every tested-slot route use
the genuine local quadratic form. Weighted integration of the
same finite selection average yields the global source cap
without assuming the final derivative estimate.
-/

namespace ColdStartV13.ImplicitRowIntegralAnisotropic

open Filter Finset MeasureTheory Polynomial
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowStars ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowAffineExpansion
open ColdStartV13.ImplicitRowAffineStars ColdStartV13.ImplicitRowGeometricStar
open ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.ImplicitRowSelectionAverage ColdStartV13.ImplicitRowFinitePrimitive
open ColdStartV13.ImplicitRowTensorSums ColdStartV13.ImplicitRowIntegralTensor
open ColdStartV13.ImplicitRowIntegralMajorant
open private ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm from ColdStartV13.ImplicitRowTestedSlots
open private ColdStartV13.ImplicitRowFinitePrimitive.child_eq_rename
  ColdStartV13.ImplicitRowFinitePrimitive.root_eq_coeff
  ColdStartV13.ImplicitRowFinitePrimitive.invalid_selection_zero
  ColdStartV13.ImplicitRowFinitePrimitive.invalid_factor_zero
  ColdStartV13.ImplicitRowFinitePrimitive.valid_factor_eq
  ColdStartV13.ImplicitRowFinitePrimitive.routes_nonneg
  ColdStartV13.ImplicitRowFinitePrimitive.zero_allSplits
  from ColdStartV13.ImplicitRowFinitePrimitive
open scoped ContDiff

noncomputable section

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace J] {μ : Measure J}

theorem averageEnergy_integral_eq {B : Type*} [Fintype B]
    (w : B→ℝ) (A : J→ℝ) (E : J→B→ℝ) (hI : ∀ j,Integrable (fun t=>A t*E t j) μ) :
    (∫ t,A t*averageEnergy w (E t) ∂μ) =
      averageEnergy w (fun j=>∫ t,A t*E t j ∂μ) := by
  have he (t : J) : A t*averageEnergy w (E t)=
      (∑ j,w j*(A t*E t j))/(∑ j,w j) := by
    unfold averageEnergy
    rw [← mul_div_assoc,mul_sum]
    congr 1
    exact sum_congr rfl (fun j _=>by ring)
  simp_rw [he]
  rw [integral_div,integral_finsetSum _ (fun j _=>(hI j).const_mul _)]
  simp only [integral_const_mul,averageEnergy]

theorem averageEnergy_integral_integrable {B : Type*} [Fintype B]
    (w : B→ℝ) (A : J→ℝ) (E : J→B→ℝ) (hI : ∀ j,Integrable (fun t=>A t*E t j) μ) :
    Integrable (fun t=>A t*averageEnergy w (E t)) μ := by
  have he (t : J) : A t*averageEnergy w (E t)=
      (∑ j,w j*(A t*E t j))/(∑ j,w j) := by
    unfold averageEnergy
    rw [← mul_div_assoc,mul_sum]
    congr 1
    exact sum_congr rfl (fun j _=>by ring)
  simp_rw [he]
  exact (integrable_finsetSum _ (fun j _=>(hI j).const_mul (w j))).div_const _

theorem averageEnergy_le_const {B : Type*} [Fintype B] (w f : B→ℝ)
    (hw : ∀ j,0≤w j) {C : ℝ} (hC : 0≤C) (hf : ∀ j,f j≤C) :
    averageEnergy w f≤C := by
  have h : 0≤∑ j,w j := sum_nonneg (fun j _=>hw j)
  rcases h.eq_or_lt with h0|h0
  · simp [averageEnergy,← h0,hC]
  · apply (div_le_iff₀ h0).mpr
    rw [mul_sum]
    exact sum_le_sum (fun j _=>by rw [mul_comm C]; exact mul_le_mul_of_nonneg_left (hf j) (hw j))

omit [DecidableEq ι] [MeasurableSpace J] in
private theorem actual_jet_add (Y d : V ι→J→V ι)
    (hY : ∀ j,ContDiff ℝ ω (fun z=>Y z j)) (hd : ∀ j,ContDiff ℝ ω (fun z=>d z j))
    (x : V ι) (j : J) :
    jet (fun z=>Y z j) x = uJet Y d x j + dJet d x j := by
  ext k v
  have he : (fun z=>Y z j) = fun z=>(Y z j-d z j)+d z j := by funext z; abel
  have h1 := (hY j).sub (hd j)
  have h2 := hd j
  rw [he]
  simp only [uJet,dJet,jet,FormalMultilinearSeries.add_apply,add_apply,
    fun_iteratedFDeriv_add_apply (h1.of_le (by simp)).contDiffAt (h2.of_le (by simp)).contDiffAt,
    smul_add]

set_option maxHeartbeats 1150000 in
/-- Derive the actual local composed terms and the exact anisotropic
bounded row coefficients from the primitive force and affine
coefficients, without assumptive whole-term or whole-row bounds. -/
theorem actual_integral_anisotropic_rows
    (A : J→J→ℝ) (f : J→V ι→V ι) (Y d : V ι→J→V ι)
    (hY : ∀ j,ContDiff ℝ ω (fun z=>Y z j)) (hd : ∀ j,ContDiff ℝ ω (fun z=>d z j))
    (x : V ι) {a L : ℝ} (ha : 0≤a) (hL : 0≤L) (hα : a*L≤1/8)
    (hA : ∀ i,Integrable (fun j=>|A i j|) μ) (hrow : ∀ i,(∫ j,|A i j| ∂μ)≤L)
    (Q : J→(ι→ℝ)→ℝ) (H : (ι→ℝ)→ℝ)
    (hQ : ∀ j w,0≤Q j w) (hH : ∀ w,0≤H w)
    {m : ℝ} (hm : 0<m) (hCoerc : ∀ w,m*Real.sqrt (energy w) ≤ Real.sqrt (H w))
    (hForce : ∀ j k,0<k →
      allSplits (coeffTensor (fJet f Y x j k)) (a*(2:ℝ)^k) ∧
      allTests (coeffTensor (fJet f Y x j k)) (fun _ w=>Real.sqrt (Q j w)) (a*(2:ℝ)^k))
    (hAffine : ∀ j, allSplits (coeffTensor (dJet d x j 1)) 1)
    (hdZero : ∀ j k,1<k → dJet d x j k=0)
    (hQm : ∀ w,AEMeasurable (fun j=>Q j w) μ)
    (hQI : ∀ i w,Integrable (fun j=>|A i j| * Q j w) μ)
    (hRoot : ∀ i w,(∫ j,|A i j| * Q j w ∂μ)≤L*H w)
    (hPm : ∀ {k : ℕ} (γ : Composition k) (s : Fin γ.length)
      (e : Fin (γ.blocks.get s) ≃ PUnit.{1}) (w : ι→ℝ),
      AEMeasurable (fun j=>Q j (affinePush e
        (childCoeff γ.blocks (fun p=>dJet d x j (γ.blocks.get p)) s) w)) μ)
    (hPI : ∀ {k : ℕ} (γ : Composition k) (s : Fin γ.length)
      (e : Fin (γ.blocks.get s) ≃ PUnit.{1}) (i : J) (w : ι→ℝ),
      Integrable (fun j=>|A i j| * Q j (affinePush e
        (childCoeff γ.blocks (fun p=>dJet d x j (γ.blocks.get p)) s) w)) μ)
    (hPushed : ∀ {k : ℕ} (γ : Composition k) (s : Fin γ.length)
      (e : Fin (γ.blocks.get s) ≃ PUnit.{1}) (i : J) (w : ι→ℝ),
      (∫ j,|A i j| * Q j (affinePush e
        (childCoeff γ.blocks (fun p=>dJet d x j (γ.blocks.get p)) s) w) ∂μ)≤L*H w)
    (hD : ∀ n,∃ D : ℝ,0≤D ∧ ∀ j,hsNorm (rowTensor Y d x n j)≤D)
    (hi : ∀ i n (γ : Composition n) w,Integrable (fun j=>A i j * orderedTensor f Y x j γ w) μ)
    (hJet : ∀ i n,rowTensor Y d x n i =
      symmetrize n (linearCombination (fun _ : Composition n=>1)
        (fun γ=>integratedTensor μ (A i) (fun j=>orderedTensor f Y x j γ))))
    {k : ℕ} (hk : 0<k) :
    (a*L)*(8:ℝ)^k ∈ budgetSet (rowTensor Y d x k) (fun _ w=>Real.sqrt (H w)) := by
  classical
  apply actual_integral_normalized_row_bound A f Y d x ha hL hα hA hrow H hH hm hCoerc hD hi hJet _ hk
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
        ColdStartV13.ImplicitRowFinitePrimitive.routes_nonneg γ (children γ β j) (flags γ β hv) (Q j) H (hQ j) hH ((compositionExterior γ).symm s) w
    · simp [E,hv]
  have hErow (i : J) (γ : Composition n) (β : Fin γ.length→Bool)
      (s : PUnit.{1}⊕Fin n) (w : ι→ℝ) : (∫ j, |A i j| * E j γ β s w ∂μ) ≤ L*H w := by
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
          simp only [he,integral_mul_const]
          exact mul_le_mul_of_nonneg_right (hrow i) (hH w)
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
  have hEm (γ : Composition n) (β : Fin γ.length→Bool) (s : PUnit.{1}⊕Fin n) (w : ι→ℝ) :
      AEMeasurable (fun j=>E j γ β s w) μ := by
    by_cases hv : valid γ β
    · let p := (compositionExterior γ).symm s
      obtain ⟨r,hr⟩ := (externalEquiv γ.blocks PUnit.{1}).surjective p
      have hr' : (externalEquiv γ.blocks PUnit.{1}).symm ((compositionExterior γ).symm s) = r := by
        change (externalEquiv γ.blocks PUnit.{1}).symm p = _
        rw [← hr,Equiv.symm_apply_apply]
      simp only [E,hv,dite_eq_left,routedEnergy,renameGeometry,hr']
      rcases r with o|⟨l,z⟩
      · exact hQm w
      · cases he : flags γ β hv l with
        | none =>
          simpa only [he] using (aemeasurable_const (μ:=μ) (b:=H w))
        | some e =>
          have ht : β l=true := by
            by_contra hf
            simp [flags,hf] at he
          have hh (j : J) : children γ β j l =
              childCoeff γ.blocks (fun p=>dJet d x j (γ.blocks.get p)) l := by
            funext v
            simp [children,childCoeff,selectedChild,ht]
          simpa only [he,hh] using hPm γ l e w
    · simp [E,hv]
  have hEI (i : J) (γ : Composition n) (β : Fin γ.length→Bool) (s : PUnit.{1}⊕Fin n) (w : ι→ℝ) :
      Integrable (fun j=>|A i j| * E j γ β s w) μ := by
    by_cases hv : valid γ β
    · let p := (compositionExterior γ).symm s
      obtain ⟨r,hr⟩ := (externalEquiv γ.blocks PUnit.{1}).surjective p
      have hr' : (externalEquiv γ.blocks PUnit.{1}).symm ((compositionExterior γ).symm s) = r := by
        change (externalEquiv γ.blocks PUnit.{1}).symm p = _
        rw [← hr,Equiv.symm_apply_apply]
      simp only [E,hv,dite_eq_left,routedEnergy,renameGeometry,hr']
      rcases r with o|⟨l,z⟩
      · exact hQI i w
      · cases he : flags γ β hv l with
        | none =>
          simpa only [he] using (hA i).mul_const (H w)
        | some e =>
          have ht : β l=true := by
            by_contra hf
            simp [flags,hf] at he
          have hh (j : J) : children γ β j l =
              childCoeff γ.blocks (fun p=>dJet d x j (γ.blocks.get p)) l := by
            funext v
            simp [children,childCoeff,selectedChild,ht]
          simpa only [he,hh] using hPI γ l e i w
    · simp [E,hv]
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
          allTests (children γ β j p) (fun _ w=>Real.sqrt (H w)) (leaf p) := by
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
        (dJet d x j) β fl (a:=a*(2:ℝ)^γ.length) (fun _ w=>Q j w) (fun _ _ w=>H w) (mul_nonneg ha (by positivity))
        hleaf hleaf1 (by simpa only [ColdStartV13.ImplicitRowFinitePrimitive.root_eq_coeff] using hF.1) (by simpa only [ColdStartV13.ImplicitRowFinitePrimitive.root_eq_coeff] using hF.2)
        hchild htest
      simpa only [b,ColdStartV13.ImplicitRowFinitePrimitive.valid_factor_eq c γ β hv,← mul_assoc,E,hv,dite_eq_left,children,fl,leaf] using hG
    · rw [ColdStartV13.ImplicitRowFinitePrimitive.invalid_selection_zero γ _ _ _ β (hdZero j) hv,
        show b γ β = 0 by simp [b,ColdStartV13.ImplicitRowFinitePrimitive.invalid_factor_zero c γ β hv]]
      refine ⟨ColdStartV13.ImplicitRowFinitePrimitive.zero_allSplits,fun s w=>?_⟩
      simp [hsNorm,ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm,testAt,energy]

  let M (j : J) (γ : Composition n) (s : PUnit.{1}⊕Fin n) (w : ι→ℝ) :=
    averageEnergy (b γ) (fun β=>E j γ β s w)
  refine ⟨M,?_,fun γ s w=>Eventually.of_forall (fun j=>averageEnergy_nonneg _ _ (hb γ)
    (fun β=>hE j γ β s w)),?_,?_,?_,?_,?_⟩
  · intro γ
    rw [← selectionFactor_sum]
    exact sum_nonneg (fun β _ => hfactor γ β)
  · intro γ s w
    unfold M averageEnergy
    apply AEMeasurable.div _ aemeasurable_const
    exact Finset.aemeasurable_fun_sum _ (fun β _=>aemeasurable_const.mul (hEm γ β s w))
  · intro i γ s w
    exact averageEnergy_integral_integrable (b γ) (fun j=>|A i j|)
      (fun j β=>E j γ β s w) (fun β=>hEI i γ β s w)
  · intro i γ s w
    unfold M
    rw [averageEnergy_integral_eq (b γ) (fun j=>|A i j|) (fun j β=>E j γ β s w)
      (fun β=>hEI i γ β s w)]
    exact averageEnergy_le_const _ _ (hb γ) (mul_nonneg hL (hH w)) (fun β=>hErow i γ β s w)
  · intro γ
    apply Eventually.of_forall
    intro j
    have hp := affineExpansion_rms_controls γ (fJet f Y x j) (uJet Y d x j) (dJet d x j)
      (b γ) (fun β=>E j γ β) (hb γ) (fun β=>hE j γ β)
      (fun β=>(hTerm j γ β).1) (fun β=>(hTerm j γ β).2)
    rw [hsum] at hp
    unfold orderedTensor
    rw [actual_jet_add Y d hY hd x j]
    exact hp.1
  · intro γ s w
    apply Eventually.of_forall
    intro j
    have hp := affineExpansion_rms_controls γ (fJet f Y x j) (uJet Y d x j) (dJet d x j)
      (b γ) (fun β=>E j γ β) (hb γ) (fun β=>hE j γ β)
      (fun β=>(hTerm j γ β).1) (fun β=>(hTerm j γ β).2)
    rw [hsum] at hp
    unfold orderedTensor
    rw [actual_jet_add Y d hY hd x j]
    exact hp.2 s w

end
end ColdStartV13.ImplicitRowIntegralAnisotropic
