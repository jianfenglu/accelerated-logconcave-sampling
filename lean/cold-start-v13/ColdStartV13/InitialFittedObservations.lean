import ColdStartV13.ComparisonTableTree

open private ColdStartV13.QuadratureFitTransfer.deltaGrid from ColdStartV13.QuadratureFitTransfer

/-! Literal half-interval initial fit and polynomial observation
equations on the source root table. -/
namespace ColdStartV13.InitialFittedObservations
open Finset Set MeasureTheory
open ColdStartV13.Quadrature ColdStartV13.QuadratureFit ColdStartV13.QuadratureFitTransfer
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.ComparisonTableTree
open scoped BigOperators
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def forcePrimitive {n : ℕ} (M : ℕ) (h : Grid n→E) (t : ℝ) : E :=
  ∫ x in (0:ℝ)..t, fitFunction n M h (x/(1/2))

theorem forcePrimitive_mean {n M : ℕ} (h : Grid n→E)
    (hM : 2≤M) (horder : order n=M^2) :
    forcePrimitive M h (1/2)=∑ i : Grid n, ((1/2:ℝ)*fejer n i) • h i := by
  unfold forcePrimitive
  rw [intervalIntegral.integral_comp_div (fitFunction n M h) (by norm_num), zero_div,
    show (1/2:ℝ)/(1/2)=1 by norm_num]
  unfold fitFunction
  rw [intervalIntegral.integral_finsetSum
    (f:=fun i x => (weightedFit n M (ColdStartV13.QuadratureFitTransfer.deltaGrid i)).eval x • h i)
    (fun i _ => ((Polynomial.continuous _).smul continuous_const).intervalIntegrable _ _)]
  rw [Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_smul_const,weightedFit_integral_mean _ hM horder,smul_smul]
  have hs : (∑ j : Grid n, fejer n j * ColdStartV13.QuadratureFitTransfer.deltaGrid i j)=fejer n i := by
    rw [Fintype.sum_eq_single i]
    · simp [ColdStartV13.QuadratureFitTransfer.deltaGrid]
    · intro j hji
      simp [ColdStartV13.QuadratureFitTransfer.deltaGrid,Pi.single_eq_of_ne hji]
  rw [hs]

/-- For the actual source fitted forces, the half-interval primitive
is bounded by sqrt(c) times the scaled discrete energy square root. -/
theorem source_primitive_energy {ι : Type*} [Fintype ι] {n M : ℕ}
    (h : Grid n→EuclideanSpace ℝ ι) (hM : 2≤M) (horder : order n=M^2)
    {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) :
    ‖forcePrimitive M h t‖ ≤
      Real.sqrt (1/2) * Real.sqrt (∑ i : Grid n, ((1/2:ℝ)*fejer n i)*‖h i‖^2) := by
  have hF : fitFunction n M h=vectorFit M h := by
    funext x
    ext i
    exact map_fitFunction hM horder (PiLp.proj (𝕜:=ℝ) 2 (fun _ : ι => ℝ) i) h x
  unfold forcePrimitive
  rw [hF,intervalIntegral.integral_comp_div (vectorFit M h) (by norm_num),zero_div,
    norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  let v := t/(1/2)
  have hv0 : 0≤v := by dsimp [v]; exact div_nonneg ht.1 (by norm_num)
  have hv1 : v≤1 := by
    dsimp [v]
    exact (div_le_iff₀ (by norm_num)).2 (by simpa using ht.2)
  have hBound := vectorFit_primitive_stability h hM horder hv0 hv1
  have he : (∑ i : Grid n, ((1/2:ℝ)*fejer n i)*‖h i‖^2) =
      (1/2:ℝ)*(∑ i : Grid n, fejer n i*‖h i‖^2) := by
    rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  rw [he,Real.sqrt_mul (by norm_num : (0:ℝ)≤1/2),← mul_assoc,Real.mul_self_sqrt (by norm_num)]
  exact mul_le_mul_of_nonneg_left hBound (by norm_num)

/-- The normalized least-squares energy bound gives exactly the
scaled L² bound, with the same physical masses as the primitive. -/
theorem source_scaled_fit_L2 {ι : Type*} [Fintype ι] {n M : ℕ}
    (h : Grid n→EuclideanSpace ℝ ι) (hM : 2≤M) (horder : order n=M^2) :
    (∫ x in (0:ℝ)..(1/2), ‖fitFunction n M h (x/(1/2))‖^2) ≤
      ∑ i : Grid n, ((1/2:ℝ)*fejer n i)*‖h i‖^2 := by
  have hF : fitFunction n M h=vectorFit M h := by
    funext x
    ext i
    exact map_fitFunction hM horder (PiLp.proj (𝕜:=ℝ) 2 (fun _ : ι => ℝ) i) h x
  rw [hF,intervalIntegral.integral_comp_div (fun x => ‖vectorFit M h x‖^2) (by norm_num),
    zero_div,show (1/2:ℝ)/(1/2)=1 by norm_num,smul_eq_mul]
  simp only [mul_assoc,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (vectorFit_L2_stability h hM horder) (by norm_num)

/-- The signed initial table solve is the exact manuscript system
Bᵢ=Z−∫ΠF and Yᵢ=X+tᵢBᵢ. Its F is the original posterior force at
the original radius and original implicit solution center. -/
theorem actual_root_polynomial {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {p : ℕ} (hp : 1≤p) {q L : ℝ} (F : Frame p q L H)
    (X Z : H) (i : Clock p) :
    let k := gridN p
    let e : Grid k ≃ Clock p := finCongr (by rw [order_gridN p hp])
    let h := fun j : Grid k => F.force (rootRadius p (e j)) (F.rootSolve X Z (e j))
    let v := node ((2^p)^2) i
    F.rootSolve X Z i=X+(v/2) • (Z-forcePrimitive (2^p) h (v/2)) := by
  intro k e h v
  rw [F.rootSolve_eq X Z i]
  unfold forcePrimitive
  rw [ColdStartV13.InitialRow.center X Z h (2^p) v]
  change X+(v/2) • Z+
    (∑ j : Clock p, rootCoeff p v j • F.force (rootRadius p j) (F.rootSolve X Z j)) =
      X+(v/2) • Z+∑ j : Grid k, ColdStartV13.InitialRow.coeff k (2^p) v j • h j
  congr 1
  symm
  refine Fintype.sum_equiv e _ _ (fun j => ?_)
  rw [rootCoeff_exact hp]
  rfl

omit [CompleteSpace E] in
/-- Literal middle inequality in eq:poly on the real half interval. -/
theorem forcePrimitive_continuous_energy {n M : ℕ} (h : Grid n→E)
    {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) :
    ‖forcePrimitive M h t‖ ≤ Real.sqrt (1/2) *
      Real.sqrt (∫ x in (0:ℝ)..(1/2), ‖fitFunction n M h (x/(1/2))‖^2) := by
  let f := fun x => fitFunction n M h (x/(1/2))
  have hf : Continuous f := (continuous_iff_continuousAt.mpr
     (fun x => (fitFunction_hasDerivAt n M h x).continuousAt)).comp (continuous_id.div_const _)
  let I := ∫ x in (0:ℝ)..t, ‖f x‖
  let J := ∫ x in (0:ℝ)..(1/2), ‖f x‖^2
  have hI : 0≤I := intervalIntegral.integral_nonneg_of_forall ht.1 (fun _ => norm_nonneg _)
  have hJ : 0≤J := intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun _ => sq_nonneg _)
  have h := integral_sq_le_length_mul_integral_sq (fun x => ‖f x‖) hf.norm ht.1
  have hmono : (∫ x in (0:ℝ)..t, ‖f x‖^2)≤J :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Filter.Eventually.of_forall (fun x => sq_nonneg ‖f x‖))
      ((hf.norm.pow 2).intervalIntegrable _ _)
  have hSq : I^2≤(1/2:ℝ)*J := h.trans (mul_le_mul ht.2 hmono
    (intervalIntegral.integral_nonneg_of_forall ht.1 (fun _ => sq_nonneg _))
    (by norm_num))
  change ‖∫ x in (0:ℝ)..t, f x‖≤Real.sqrt (1/2)*Real.sqrt J
  apply (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
  apply (sq_le_sq₀ hI (by positivity)).mp
  rwa [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤1/2),Real.sq_sqrt hJ]

private theorem interior_count (n : ℕ) (hn : 0<n) :
    ((List.finRange (n+1)).filter fun i => i.val≠0 ∧ i.val≠n).length=n-1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [List.finRange_succ]
  simp only [List.filter_cons,Fin.val_zero,ne_eq,not_true_eq_false,false_and,decide_false,
    Bool.false_eq_true]
  rw [List.finRange_succ_last,List.map_append,List.filter_append]
  simp only [List.map_cons,List.map_nil,List.filter_cons,List.filter_nil,Fin.val_succ,
    Fin.val_last,not_true_eq_false,and_false,decide_false,Bool.false_eq_true]
  rw [List.map_map,List.filter_eq_self.mpr]
  · simp
  · intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    simp only [Function.comp_apply,Fin.val_succ,Fin.val_castSucc,decide_eq_true_eq]
    exact ⟨by omega, by have := j.isLt; omega⟩

/-- The executed source root list has exactly N₀−1 entries: both
padding endpoints are absent, rather than evaluated at zero weight. -/
theorem actual_initial_root_count (p : ℕ) : (rootIndices p).length=(2^p)^2-1 := by
  unfold rootIndices
  exact interior_count ((2^p)^2) (by positivity)

end
end ColdStartV13.InitialFittedObservations

#print axioms ColdStartV13.InitialFittedObservations.forcePrimitive_mean
#print axioms ColdStartV13.InitialFittedObservations.source_primitive_energy
#print axioms ColdStartV13.InitialFittedObservations.actual_root_polynomial
#print axioms ColdStartV13.InitialFittedObservations.forcePrimitive_continuous_energy
#print axioms ColdStartV13.InitialFittedObservations.actual_initial_root_count
#print axioms ColdStartV13.InitialFittedObservations.source_scaled_fit_L2
