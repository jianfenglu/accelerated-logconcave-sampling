import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitCoefficientConcreteInitial

/-! Uniform finite-dimensional bounds extracted from the original
already priced initial score matrix and its first derivative.
No dimension loss is used for a rate: these are finiteness witnesses. -/
open private ColdStartV13.ImplicitRowTensorSlots.splitBound_instanceEq from ColdStartV13.ImplicitRowTensorSlots
namespace ColdStartV13.V0808InitialHeldMatrixCaps
open Set Finset
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.CumulantMajorant (splitBound action energy)
open ColdStartV13.ImplicitRowTestedSlots (edgeOp edgeOp_bound)
open ColdStartV13.ClockAllSlotMatrixProduct (Bound matrixTensor)
open ColdStartV13.ClockFittedAllSlots (b0 b1)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.VisitCoefficientConcreteInitial (matrix)
open ColdStartV13.VisitScheduledSupportedScore (scheduled_initial_supported_score)
open private basisDir_sum from ColdStartV13.ImplicitRowStarCML
open scoped BigOperators
noncomputable section

private theorem split_entry {A I : Type} [Fintype A] [Fintype I] {M : A→I→ℝ} {c : ℝ}
    (h : splitBound M c) (v : A) (k : I) : |M v k|≤c := by
  classical
  let f := fun x : A=>if x=v then (1:ℝ) else 0
  let g := fun x : I=>if x=k then (1:ℝ) else 0
  have he := h f g
  simpa [action,energy,f,g,mul_ite,ite_mul] using he

private theorem bank_entry {D I : Type} [Fintype D] [Fintype I] (M : (D→I)→I→I→ℝ)
    {H : (I→ℝ)→ℝ} {c t : ℝ}
    (h : Bound M H c t) (w : D→I) (i j : I) : |M w i j|≤c := by
  classical
  let f : D⊕PUnit.{1}→I := Sum.elim w (fun _=>i)
  have he := edgeOp_bound h.1
  have he' : splitBound (edgeOp (matrixTensor M)) c :=
    (ColdStartV13.ImplicitRowTensorSlots.splitBound_instanceEq _ inferInstance _ inferInstance _ _).mp he
  exact split_entry he' f j

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "W" => V I
local notation "Op" => W→L[ℝ]W

private theorem vector_cap (v : W) {c : ℝ} (h : ∀ i, |v i|≤c) :
    ‖v‖≤(Fintype.card I:ℝ)*c := by
  calc _ = ‖∑ i,v i • basisDir i‖ := congrArg norm (basisDir_sum v).symm
       _ ≤ ∑ i,‖v i • basisDir i‖ := norm_sum_le _ _
       _ ≤ ∑ _ : I,c := Finset.sum_le_sum fun i _=> by simpa [norm_smul,basisDir,Real.norm_eq_abs] using h i
       _ = _ := by simp

private theorem operator_cap {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (P : W→L[ℝ]H)
    {c : ℝ} (hc : 0≤c) (hb : ∀ i,‖P (basisDir i)‖≤c) : ‖P‖≤(Fintype.card I:ℝ)*c := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have he : P v=∑ i,v i • P (basisDir i) := by conv_lhs=>rw [←basisDir_sum v,map_sum];simp
  rw [he]
  calc _ ≤ ∑ i,‖v i • P (basisDir i)‖ := norm_sum_le _ _
       _ ≤ ∑ _ : I,‖v‖*c := Finset.sum_le_sum fun i _=>by
            rw [norm_smul,Real.norm_eq_abs]
            have h : |v i|≤‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
            exact mul_le_mul h (hb i) (norm_nonneg _) (norm_nonneg _)
       _ = _ := by simp;ring

private theorem both (M : W→Op) (w : W) {H : (I→ℝ)→ℝ} {c t : ℝ} (hc : 0≤c)
    (h0 : Bound (b0 M w) H c t) (h1 : Bound (b1 M w) H c t) :
    ‖M w‖≤(Fintype.card I:ℝ)^2*c ∧ ‖fderiv ℝ M w‖≤(Fintype.card I:ℝ)^3*c := by
  let n : ℝ := Fintype.card I
  have hn : 0≤n := Nat.cast_nonneg _
  have hval (j : I) : ‖M w (basisDir j)‖≤n*c :=
    vector_cap _ (fun i=>bank_entry (b0 M w) h0 (fun z=>PEmpty.elim z) i j)
  have he (k j i : I) : |((fderiv ℝ M w (basisDir k)) (basisDir j)) i|≤c :=
    bank_entry (b1 M w) h1 (fun _=>k) i j
  have hvec (k j : I) : ‖(fderiv ℝ M w (basisDir k)) (basisDir j)‖≤n*c := vector_cap _ (he k j)
  have hmat (k : I) : ‖fderiv ℝ M w (basisDir k)‖≤n*(n*c) := operator_cap _ (by positivity) (hvec k)
  exact ⟨(operator_cap _ (show 0≤n*c by positivity) hval).trans_eq (by dsimp [n];ring),
    (operator_cap _ (show 0≤n*(n*c) by positivity) hmat).trans_eq (by dsimp [n];ring)⟩

theorem actual {d : ℕ} (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) :
    let N := Fintype.card (Bool×Fin d)
    let c := 12*priceC C.q*C.a
    ∀ y,‖matrix C t y‖≤(N:ℝ)^2*c ∧ ‖fderiv ℝ (matrix C t) y‖≤(N:ℝ)^3*c := by
  intro n c y
  have hA : 90≤C.A := by have := C.hA;omega
  have ha : 0<C.a := C.pars.1
  have hq : 0<C.q := C.frame.q_pos
  have hc : 0≤c := by dsimp [c,priceC]; positivity
  have h := (scheduled_initial_supported_score hA C.k16 rfl C.cut C.hk C.hU C.hsc C.hlip
    C.x₀ C.hmode ht y).2.2.2
  exact both (matrix C t) y hc h.1 h.2.1
end
end ColdStartV13.V0808InitialHeldMatrixCaps
#assert_standard_axioms ColdStartV13.V0808InitialHeldMatrixCaps.actual
#print axioms ColdStartV13.V0808InitialHeldMatrixCaps.actual
