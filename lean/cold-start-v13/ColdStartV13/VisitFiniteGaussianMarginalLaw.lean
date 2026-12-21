import ColdStartV13.VisitFiniteGaussianProjection

namespace ColdStartV13.VisitFiniteGaussianMarginalLaw
open MeasureTheory ProbabilityTheory
open ColdStartV13.PrefixCoordinates ColdStartV13.PrefixLaws
open ColdStartV13.GaussianFiberTails ColdStartV13.ConditionalQuantileLift
open ColdStartV13.VisitFiniteGaussianProjection
open scoped ENNReal

noncomputable section

theorem gaussian_of_tame {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {f : S → ℝ} {k : ℕ} (h : TameRatio f k) : GaussianJetBound f := by
  obtain ⟨hf,C,L,c,b,D,hC,hL,hc,hb,hD,hT,hLo,hR⟩ := h
  have hP (x : S) : 0 < f x := lt_of_lt_of_le (mul_pos hL (Real.exp_pos _)) (hLo x)
  obtain ⟨K,hK,hAbs⟩ := SourceGaussianTails.polynomial_absorbed_in_gaussian hc k
  let M := C+D*C*K
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨hf,hP,M,c/2,hM,by positivity,fun x => ?_⟩
  apply max_le
  · rw [Real.norm_of_nonneg (hP x).le]
    refine (hT x).trans (mul_le_mul ?_ ?_ (Real.exp_nonneg _) hM.le)
    · exact le_add_of_nonneg_right (by positivity)
    · exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hc.le (sq_nonneg ‖x‖)])
  · calc
      ‖fderiv ℝ f x‖ ≤ D*(1+‖x‖)^k*f x := hR x
      _ ≤ (D*C)*((1+‖x‖)^k*Real.exp (-c*‖x‖^2)) := by
        simpa only [mul_assoc,mul_left_comm,mul_comm] using
          mul_le_mul_of_nonneg_left (hT x) (show 0 ≤ D*(1+‖x‖)^k by positivity)
      _ ≤ (D*C)*(K*Real.exp (-(c/2)*‖x‖^2)) :=
        mul_le_mul_of_nonneg_left (hAbs _ (norm_nonneg _)) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (Real.exp_nonneg _)

/-- The prefix density is the actual marginal measure, not merely a
pointwise envelope for another density. -/
theorem prefix_map_law {n k : ℕ} {f : Vec (n+1) → ℝ}
    (h : TameRatio f k) (hi : Integrable f volume) :
    (law f).map Fin.init = law (prefixDensity f) ∧
      Integrable (prefixDensity f) volume := by
  obtain ⟨_,hI,_,hFiber,hMF,_,hLaw⟩ := prefix_law_step (gaussian_of_tame h) hi
  let : SFinite (law (prefixDensity f)) := by unfold law; infer_instance
  let : IsMarkovKernel (densityKernel (fiberDensity f)) := densityKernel_markov hMF hFiber
  have h := congrArg Measure.fst hLaw
  rw [Measure.fst_compProd] at h
  change (((law f).map (splitHomeo n)).map Prod.fst) = law (prefixDensity f) at h
  rw [Measure.map_map measurable_fst (splitHomeo n).continuous.measurable] at h
  exact ⟨h,hI⟩

def prefixMap (m : ℕ) : (r : ℕ) → Vec (m+r) → Vec m
  | 0, x => x
  | r+1, x => prefixMap m r (Fin.init x)

theorem prefixMap_measurable (m r : ℕ) : Measurable (prefixMap m r) := by
  induction r with
  | zero => exact measurable_id
  | succ r ihr =>
    exact ihr.comp (measurable_fst.comp (splitHomeo (m+r)).continuous.measurable)

theorem drop_map_law (m r k : ℕ) (p : Vec (m+r) → ℝ) (h : TameRatio p k)
    (hi : Integrable p volume) :
    (law p).map (prefixMap m r) = law (dropLast m r p) ∧
      Integrable (dropLast m r p) volume := by
  induction r with
  | zero => exact ⟨Measure.map_id,hi⟩
  | succ r ih =>
    obtain ⟨h1,h2⟩ := prefix_map_law h hi
    obtain ⟨h3,h4⟩ := ih (prefixDensity p) (tame_of_prefix h) h2
    refine ⟨?_,h4⟩
    change (law p).map (prefixMap m r ∘ Fin.init) = _
    have hInit : Measurable (Fin.init : Vec (m+r+1) → Vec (m+r)) := by
      exact measurable_fst.comp (splitHomeo (m+r)).continuous.measurable
    rw [← Measure.map_map (prefixMap_measurable m r) hInit,h1,h3]
    rfl

#print axioms prefix_map_law
#print axioms drop_map_law

end
end ColdStartV13.VisitFiniteGaussianMarginalLaw
