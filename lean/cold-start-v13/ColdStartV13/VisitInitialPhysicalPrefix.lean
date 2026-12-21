import ColdStartV13.VisitInitialCompactOperators
import ColdStartV13.VisitInitialSignedExpectationFubini
import ColdStartV13.VisitInitialSignedBound
import ColdStartV13.VisitInitialSourceQSymmetry
import ColdStartV13.VisitInitialOperationalNeumannBound

namespace ColdStartV13.VisitInitialPhysicalPrefix
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap Finset
open ColdStartV13.VisitInitialSignedNeumann ColdStartV13.VisitInitialSourceQSymmetry
open ColdStartV13.VisitInitialSignedExpectationFubini ColdStartV13.VisitInitialSignedBound
open ColdStartV13.Quadrature ColdStartV13.VisitController
open ColdStartV13.VisitArrayConditioning
open scoped RealInnerProductSpace BigOperators ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Op" => (X→L[ℝ]X)
local notation "e" => EuclideanSpace.basisFun (Fin d) ℝ

theorem prefix_cap (S D : Op) (N : ℕ) (hS : ‖S‖≤1) (hD : ‖D‖≤1) :
    ‖neumannPrefix S D N‖≤(N:ℝ) := by
  have hpow (k : ℕ) : ‖(-S)^k‖≤1 := by
    have hneg : ‖-S‖≤1 := by simpa only [norm_neg] using hS
    induction k with
    | zero =>
      rw [pow_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      rw [pow_succ]
      exact (norm_mul_le _ _).trans (by
        simpa only [one_mul] using mul_le_mul ih hneg (norm_nonneg _) zero_le_one)
  unfold neumannPrefix
  calc
    _ ≤ ∑ k∈range N,‖(-S)^k*D‖ := norm_sum_le _ _
    _ ≤ ∑ k∈range N,(1:ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      calc
        _ ≤ ‖(-S)^k‖*‖D‖ := norm_mul_le _ _
        _ ≤ (1:ℝ)*1 := mul_le_mul (hpow k) hD (norm_nonneg _) zero_le_one
        _ = 1 := one_mul _
    _ = _ := by simp

theorem norm_contraction (Q K : Op) : ‖contraction Q K‖≤(d:ℝ)*(‖Q‖*‖K‖) := by
  have h (i : Fin d) : ‖⟪e i,Q (K (e i))⟫_ℝ‖≤‖Q‖*‖K‖ := by
    have hei : ‖e i‖=1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one i
    calc
      _ ≤ ‖e i‖*‖Q (K (e i))‖ := norm_inner_le_norm _ _
      _ = ‖Q (K (e i))‖ := by rw [hei,one_mul]
      _ ≤ ‖Q‖*‖K (e i)‖ := Q.le_opNorm _
      _ ≤ ‖Q‖*(‖K‖*‖e i‖) := mul_le_mul_of_nonneg_left (K.le_opNorm _) (norm_nonneg _)
      _ = _ := by rw [hei,mul_one]
  calc
    _ ≤ ∑i : Fin d,‖⟪e i,Q (K (e i))⟫_ℝ‖ := norm_sum_le _ _
    _ ≤ ∑_i : Fin d,(‖Q‖*‖K‖) := Finset.sum_le_sum (fun i _=>h i)
    _ = _ := by simp [nsmul_eq_mul]

/-- The exact continuous representative is integrable on the product
of the true compact time window and a fixed raw source law. No
uniform bound on each conditional fibre has been inserted. -/
theorem compact_integrable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [SFinite μ] (Q : E→Op) (S D : ℝ×E→Op) (N : ℕ)
    (hQ : Continuous Q) (hQi : Integrable (fun y=>‖Q y‖) μ)
    (hS : Continuous S) (hD : Continuous D)
    (hcap : ∀ z : ℝ×E,z.1∈Icc (0:ℝ) (1/2) → ‖S z‖≤1 ∧ ‖D z‖≤1) :
    let g := fun (t : ℝ) (y : E)=>contraction (Q y) (neumannPrefix (S (t,y)) (D (t,y)) N)
    Integrable (Function.uncurry g) ((volume.restrict (Ioc (0:ℝ) (1/2))).prod μ) ∧
    (∀t∈Icc (0:ℝ) (1/2),Integrable (g t) μ) := by
  intro g
  let J := volume.restrict (Ioc (0:ℝ) (1/2))
  let M := fun y : E=>(d:ℝ)*(N:ℝ)*‖Q y‖
  have hM : Integrable M μ := hQi.const_mul ((d:ℝ)*(N:ℝ))
  have hP : Continuous (fun z : ℝ×E=>neumannPrefix (S z) (D z) N) := by
    unfold neumannPrefix
    exact continuous_finsetSum _ (fun k _=>(hS.neg.pow k).mul hD)
  have hG : Continuous (Function.uncurry g) := by
    change Continuous (fun z : ℝ×E=>contraction (Q z.2) (neumannPrefix (S z) (D z) N))
    unfold contraction
    exact continuous_finsetSum _ fun i _=>continuous_const.inner
      ((hQ.comp continuous_snd).clm_apply (hP.clm_apply continuous_const))
  have hb (t : ℝ) (y : E) (ht : t∈Icc (0:ℝ) (1/2)) : ‖g t y‖≤M y := by
    have h := hcap (t,y) ht
    exact (norm_contraction (Q y) _).trans (by
      calc
        _ ≤ (d:ℝ)*(‖Q y‖*(N:ℝ)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (prefix_cap (S (t,y)) (D (t,y)) N h.1 h.2)
            (norm_nonneg _)) (by positivity)
        _ = M y := by unfold M; ring)
  constructor
  · have hT : ∀ᵐ z ∂J.prod μ,z.1∈Ioc (0:ℝ) (1/2) := by
      apply (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)).2
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc (0:ℝ) (1/2)) measurableSet_Ioc] with t ht
      exact ae_of_all μ (fun _=>ht)
    exact (hM.comp_snd J).mono' hG.aestronglyMeasurable
      (hT.mono (fun z hz=>hb z.1 z.2 ⟨hz.1.le,hz.2⟩))
  · intro t ht
    exact hM.mono' (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (ae_of_all μ (fun y=>hb t y ht))

/-- Same finite prefix but at every original Fejér node, including
zero-weight endpoints, and on the original compact Haar interval. -/
theorem compact_signed_cancel {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [SFinite μ] (m N : ℕ) (Q : E→Op) (S D : ℝ×E→Op)
    (hQ : Continuous Q) (hQi : Integrable (fun y=>‖Q y‖) μ)
    (hS : Continuous S) (hD : Continuous D)
    (hcap : ∀ z : ℝ×E,z.1∈Icc (0:ℝ) (1/2) → ‖S z‖≤1 ∧ ‖D z‖≤1)
    (hzero : ∀ᵐ y ∂μ,signedFejer m
      (fun t=>contraction (Q y) (neumannPrefix (S (t,y)) (D (t,y)) N))=0) :
    signedFejer m (fun t=>∫ y,contraction (Q y) (neumannPrefix (S (t,y)) (D (t,y)) N) ∂μ)=0 := by
  have HI := compact_integrable μ Q S D N hQ hQi hS hD hcap
  exact cancel_ae μ m _ HI.1 (fun i _=>HI.2 _ (original_nodes m i)) hzero

#print axioms prefix_cap
#print axioms compact_integrable
#print axioms compact_signed_cancel
end
end ColdStartV13.VisitInitialPhysicalPrefix
