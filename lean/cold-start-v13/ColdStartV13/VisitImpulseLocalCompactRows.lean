import ColdStartV13.VisitImpulseLocalInstantaneous

namespace ColdStartV13.VisitImpulseLocalCompactRows
open Set MeasureTheory ContinuousLinearMap Finset
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitGrid ColdStartV13.LocalZeroGainBlock
open ColdStartV13.VisitImpulsePhi0Frozen ColdStartV13.VisitImpulseLocalClockWeights
open scoped NNReal
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {p : ℕ} {q L r : ℝ}
local notation "B" => X×X
local notation "I" => Bool×Cube p

/-- A single fixed-frame bound on the literal finite injection bank,
uniform in the actual physical centre and W/G pair. -/
theorem bank (F : Frame p q L X) (hr : 0<r) (hr₁ : r≤1)
    (hF : ∀ t : ℝ,0<t→t≤1→ContDiff ℝ 1 (F.force t)) :
    ∃ M≥(0:ℝ), ∀ (i : I) (z : X×B),
      ‖injections F hr hr₁ i z.1 z.2‖≤ M*(1+‖z‖) ∧
      ‖fderiv ℝ (injections F hr hr₁ i z.1) z.2‖≤M := by
  let c := F.lip*((1-F.lip*F.localBound)⁻¹*3)
  let C := injections F hr hr₁
  let A := fun i (z : X×B)=>C i z.1 z.2
  have hA (i : I) : LipschitzWith c (A i) := by
    obtain ⟨b,j⟩ := i
    have hj := actualForce_lipschitz F hr hr₁ j
    cases b
    · change LipschitzWith c (fun z=>(actualForce F hr hr₁ z j,(0:X)))
      exact (hj.prodMk (LipschitzWith.const (0:X))).weaken (max_le le_rfl zero_le)
    · change LipschitzWith c (fun z=>((0:X),actualForce F hr hr₁ z j))
      exact ((LipschitzWith.const (0:X)).prodMk hj).weaken (max_le zero_le le_rfl)
  have hC (i : I) (x : X) : ContDiff ℝ 1 (C i x) := by
    obtain ⟨b,j⟩ := i
    have hj : ContDiff ℝ 1 (fun y : B=>actualForce F hr hr₁ (x,y) j) :=
      (actualForce_contDiff F hr hr₁ hF one_ne_zero j).comp (contDiff_const.prodMk contDiff_id)
    cases b
    · exact hj.prodMk contDiff_const
    · exact contDiff_const.prodMk hj
  let S : ℝ := ∑ i,‖A i 0‖
  have hS : 0≤S := Finset.sum_nonneg fun _ _=>norm_nonneg _
  let M := (c:ℝ)+S
  have hc : (c:ℝ)≤M := le_add_of_nonneg_right hS
  have hSM : S≤M := le_add_of_nonneg_left c.coe_nonneg
  refine ⟨M,c.coe_nonneg.trans hc,fun i z=>⟨?_,?_⟩⟩
  · have hb := (hA i).norm_sub_le z 0
    rw [sub_zero] at hb
    have hn := norm_add_le (A i z-A i 0) (A i 0)
    rw [sub_add_cancel] at hn
    have h0 : ‖A i 0‖≤S := Finset.single_le_sum (fun j _=>norm_nonneg (A j 0)) (mem_univ i)
    change ‖A i z‖≤M*(1+‖z‖)
    calc
      _ ≤ ‖A i z-A i 0‖+‖A i 0‖ := hn
      _ ≤ M*‖z‖+M := add_le_add (hb.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg z))) (h0.trans hSM)
      _ = _ := by ring
  · apply le_trans _ hc
    exact (((hC i z.1).differentiable one_ne_zero) z.2).hasFDerivAt.le_of_lipschitz (by
      change LipschitzWith c (A i ∘ fun w : B=>(z.1,w))
      simpa using (hA i).comp ((LipschitzWith.const z.1).prodMk LipschitzWith.id))

/-- The two distinct original finite weight rows are uniformly
bounded on the physical clock interval. -/
theorem coefficient (p : ℕ) (q L r : ℝ) :
    ∃ D≥(0:ℝ), ∀ u∈Icc (0:ℝ) 1,
      (∑ i : Bool×Cube p,|weights p q L r u i|)≤D ∧ (∑ i : Bool×Cube p,|rates p q L r u i|)≤D := by
  obtain ⟨D,hD,hDw⟩ := compact_bound p q L r
  refine ⟨D,hD,fun u hu=>?_⟩
  have h := hDw u hu
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,weights,rates]
  constructor
  · rw [←Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun j _=>?_).trans h
    linarith only [abs_nonneg (Wrate p q L r u j),abs_nonneg (Grate p u j)]
  · rw [←Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun j _=>?_).trans h
    linarith only [abs_nonneg (zeroRowW p q L r u j),abs_nonneg (zeroRowG p u j)]

end
end ColdStartV13.VisitImpulseLocalCompactRows
#print axioms ColdStartV13.VisitImpulseLocalCompactRows.bank
#print axioms ColdStartV13.VisitImpulseLocalCompactRows.coefficient
