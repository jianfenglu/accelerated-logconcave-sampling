import ColdStartV13.VisitInitialCanonicalTail

namespace ColdStartV13.VisitInitialCompactTailContinuity
open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap Finset
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitInitialPhysicalPrefix
open ColdStartV13.VisitInitialCanonicalTail ColdStartV13.VisitInitialSignedNeumann
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Op" => (X→L[ℝ]X)
local notation "I" => Icc (0:ℝ) (1/2)
local notation "e" => EuclideanSpace.basisFun (Fin d) ℝ

theorem contraction_on {A : Type*} [TopologicalSpace A] (Q K : A→Op) (u : Set A)
    (hQ : ContinuousOn Q u) (hK : ContinuousOn K u) :
    ContinuousOn (fun a=>contraction (Q a) (K a)) u := by
  unfold contraction
  exact continuousOn_finsetSum _ fun i _=>continuousOn_const.inner
    (hQ.clm_apply (hK.clm_apply continuousOn_const))

theorem mean_on {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (Q : E→Op) (K : ℝ×E→Op) (C : ℝ) (_hc : 0≤C)
    (hQ : Continuous Q) (hQi : Integrable (fun y=>‖Q y‖) μ)
    (hKy : ∀t∈I,Continuous (fun y=>K (t,y)))
    (hKt : ∀y,ContinuousOn (fun t=>K (t,y)) I)
    (hcap : ∀ t∈I,∀ y,‖K (t,y)‖≤C) :
    ContinuousOn (fun t=>∫ y,contraction (Q y) (K (t,y)) ∂μ) I ∧
      ∀t∈I,Integrable (fun y=>contraction (Q y) (K (t,y))) μ := by
  let M := fun y=>(d:ℝ)*C*‖Q y‖
  have hM : Integrable M μ := hQi.const_mul ((d:ℝ)*C)
  have hy (t : ℝ) (ht : t∈I) : Continuous (fun y=>contraction (Q y) (K (t,y))) := by
    unfold contraction
    exact continuous_finsetSum _ fun i _=>continuous_const.inner
      (hQ.clm_apply ((hKy t ht).clm_apply continuous_const))
  have hb (t : ℝ) (ht : t∈I) (y : E) : ‖contraction (Q y) (K (t,y))‖≤M y := by
    calc
      _ ≤ (d:ℝ)*(‖Q y‖*‖K (t,y)‖) := norm_contraction _ _
      _ ≤ (d:ℝ)*(‖Q y‖*C) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hcap t ht y) (norm_nonneg _)) (by positivity)
      _ = M y := by unfold M; ring
  refine ⟨continuousOn_of_dominated (fun t ht=>(hy t ht).aestronglyMeasurable)
    (fun t ht=>ae_of_all μ (hb t ht)) hM
    (ae_of_all μ (fun y=>contraction_on _ _ I continuousOn_const (hKt y))),?_⟩
  exact fun t ht=>hM.mono' (hy t ht).aestronglyMeasurable (ae_of_all μ (hb t ht))

theorem actualK_on {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (Q : E→Op) (S D : ℝ×E→Op) (N : ℕ)
    (hQ : Continuous Q) (hQi : Integrable (fun y=>‖Q y‖) μ)
    (hS : Continuous S) (hD : Continuous D)
    (hcap : ∀ t∈I,∀ y,‖S (t,y)‖≤(1/256:ℝ) ∧ ‖D (t,y)‖≤1) :
    let full := fun t y=>contraction (Q y) (canonicalRootK (S (t,y)) (D (t,y)))
    let pre := fun t y=>contraction (Q y) (neumannPrefix (S (t,y)) (D (t,y)) N)
    (ContinuousOn (fun t=>∫ y,full t y ∂μ) I ∧ ∀t∈I,Integrable (full t) μ) ∧
      (ContinuousOn (fun t=>∫ y,pre t y ∂μ) I ∧ ∀t∈I,Integrable (pre t) μ) := by
  intro full pre
  let K := fun z : ℝ×E=>canonicalRootK (S z) (D z)
  let P := fun z : ℝ×E=>neumannPrefix (S z) (D z) N
  have hP : Continuous P := by
    unfold P neumannPrefix
    exact continuous_finsetSum _ (fun k _=>(hS.neg.pow k).mul hD)
  constructor
  · apply mean_on μ Q K 2 (by norm_num) hQ hQi
    · intro t ht
      have h := hS.comp (continuous_const.prodMk continuous_id : Continuous (fun y : E=>(t,y)))
      have h' : Continuous (fun y : E=>Ring.inverse (1+S (t,y))) := by
        apply continuous_iff_continuousAt.mpr
        intro y
        have hA : Continuous (fun x : E=>(1:Op)+S (t,x)) := continuous_const.add h
        exact ContinuousAt.comp (f:=fun x : E=>(1:Op)+S (t,x))
          (inverse_cont_here (S (t,y)) (hcap t ht y).1) hA.continuousAt
      exact h'.mul (hD.comp (continuous_const.prodMk continuous_id))
    · intro y
      have h := hS.comp (continuous_id.prodMk continuous_const : Continuous (fun t : ℝ=>(t,y)))
      have h' : ContinuousOn (fun t : ℝ=>Ring.inverse (1+S (t,y))) I := by
        intro t ht
        have hA : Continuous (fun x : ℝ=>(1:Op)+S (x,y)) := continuous_const.add h
        exact ContinuousAt.comp_continuousWithinAt (f:=fun x : ℝ=>(1:Op)+S (x,y))
          (inverse_cont_here (S (t,y)) (hcap t ht y).1) hA.continuousAt.continuousWithinAt
      exact h'.mul (hD.comp (continuous_id.prodMk continuous_const)).continuousOn
    · exact fun t ht y=>rootK_bound _ _ (hcap t ht y).1 (hcap t ht y).2
  · apply mean_on μ Q P N (by positivity) hQ hQi
    · exact fun _ _=>hP.comp (continuous_const.prodMk continuous_id)
    · exact fun _=>(hP.comp (continuous_id.prodMk continuous_const)).continuousOn
    · exact fun t ht y=>prefix_cap _ _ N ((hcap t ht y).1.trans (by norm_num)) (hcap t ht y).2

#print axioms mean_on
#print axioms actualK_on
end
end ColdStartV13.VisitInitialCompactTailContinuity
