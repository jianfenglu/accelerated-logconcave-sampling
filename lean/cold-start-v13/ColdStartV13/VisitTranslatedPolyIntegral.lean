import ColdStartV13.VisitNativePairAdjoints
import Mathlib.Analysis.Calculus.ParametricIntegral
namespace ColdStartV13.VisitTranslatedPolyIntegral
open Set Filter MeasureTheory
open scoped Topology
open ColdStartV13.VisitNativePairAdjoints ColdStartV13.ExponentialSquareMoment
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxHeartbeats 550000
omit [NormedSpace ℝ E] in
theorem poly_add {f g : E→ℝ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x+g x) := by
  obtain ⟨A,hA,k,ha⟩ := hf
  obtain ⟨B,hB,l,hb⟩ := hg
  refine ⟨A+B,add_nonneg hA hB,k+l,fun x=>?_⟩
  have hbase : 1≤1+‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
  have hk : (1+‖x‖)^k ≤ (1+‖x‖)^(k+l) := pow_le_pow_right₀ hbase (by omega)
  have hl : (1+‖x‖)^l ≤ (1+‖x‖)^(k+l) := pow_le_pow_right₀ hbase (by omega)
  exact (norm_add_le _ _).trans <| (add_le_add (ha x) (hb x)).trans
    ((add_le_add (mul_le_mul_of_nonneg_left hk hA) (mul_le_mul_of_nonneg_left hl hB)).trans_eq (by ring))

theorem shift_majorant {f : E→ℝ} (h : Poly f) (u : E) :
    ∃ g : E→ℝ, Continuous g ∧ Poly g ∧ ∀ x (s : ℝ), |s|≤1 → ‖f (x+s • u)‖≤g x := by
  obtain ⟨A,hA,k,hf⟩ := h
  let B := A*(1+‖u‖)^k
  have hb : 0≤B := by dsimp [B]; positivity
  let g := fun x : E => B*(1+‖x‖)^k
  refine ⟨g,continuous_const.mul ((continuous_const.add continuous_norm).pow k),⟨B,hb,k,?_⟩,?_⟩
  · intro x
    change ‖B*(1+‖x‖)^k‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity)]
  · intro x s hs
    have hsu : ‖s • u‖ ≤ ‖u‖ := by rw [norm_smul,Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) hs
    have hbnd : 1+‖x+s • u‖ ≤ (1+‖x‖)*(1+‖u‖) := by
      nlinarith [norm_add_le x (s • u),mul_nonneg (norm_nonneg x) (norm_nonneg u)]
    refine (hf _).trans <| (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbnd k) hA).trans_eq ?_
    dsimp only [g,B]; rw [mul_pow]; ring

variable [MeasurableSpace E] [BorelSpace E]
omit [NormedSpace ℝ E] in
theorem poly_int {μ : Measure E} [IsFiniteMeasure μ] (hm : HasMoment μ) {f : E→ℝ}
    (hf : Poly f) (hc : Continuous f) : Integrable f μ := (hf.memLp_two hm hc).integrable (by norm_num)

omit [MeasurableSpace E] [BorelSpace E] in
theorem shifted_poly {f : E→ℝ} (hf : Poly f) (u : E) (s : ℝ) (hs : |s|≤1) :
    Poly (fun x => f (x+s • u)) := by
  obtain ⟨g,_,⟨C,hC,k,hg⟩,hb⟩ := shift_majorant hf u
  exact ⟨C,hC,k,fun x => (hb x s hs).trans ((le_abs_self _).trans (hg x))⟩

theorem shift_diff (μ : Measure E) [IsFiniteMeasure μ] (hm : HasMoment μ)
    (a f : E→ℝ) (u : E) (ha : Continuous a) (hf : Differentiable ℝ f)
    (haP : Poly a) (hfP : Poly f) (hD : Poly (dir f u)) (hM : AEStronglyMeasurable (dir f u) μ) :
    HasDerivAt (fun s : ℝ => ∫ x, a x*f (x+s • u) ∂μ)
      (∫ x, a x*dir f u x ∂μ) 0 := by
  let G := fun (s : ℝ) (x : E) => a x*f (x+s • u)
  let G' := fun (s : ℝ) (x : E) => a x*dir f u (x+s • u)
  obtain ⟨g,hg,hgP,hb⟩ := shift_majorant hD u
  have hG : ∀ s, Continuous (G s) := fun s => ha.mul (hf.continuous.comp (continuous_id.add continuous_const))
  have hI : Integrable (G 0) μ := by
    simpa only [G,zero_smul,add_zero] using poly_int hm (haP.mul hfP) (ha.mul hf.continuous)
  have hgA : Poly (fun x => ‖a x‖) := by
    obtain ⟨C,hC,k,h⟩ := haP
    exact ⟨C,hC,k,fun x => by simpa using h x⟩
  have hbound : Integrable (fun x => ‖a x‖*g x) μ := poly_int hm (hgA.mul hgP) (ha.norm.mul hg)
  have he : G' 0 = fun x=>a x*dir f u x := by funext x; simp [G']
  have hd (x : E) (s : ℝ) : HasDerivAt (fun t=>G t x) (G' s x) s := by
    have h : HasDerivAt (fun t : ℝ => x+t • u) u s := by simpa using ((hasDerivAt_id s).smul_const u).const_add x
    exact ((hf _).hasFDerivAt.comp_hasDerivAt s h).const_mul _
  have hS : Ioo (-1:ℝ) 1 ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=G) (F':=G') hS
    (Eventually.of_forall fun s => (hG s).aestronglyMeasurable) hI (he ▸ ha.aestronglyMeasurable.mul hM)
    (ae_of_all _ (fun x s hs => by
      change ‖a x * dir f u (x+s • u)‖ ≤ _
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb x s (abs_le.mpr ⟨hs.1.le,hs.2.le⟩)) (norm_nonneg _))) hbound
    (ae_of_all _ (fun x s _ => hd x s))
  rw [he] at h
  exact h.2
end
end ColdStartV13.VisitTranslatedPolyIntegral
#print axioms ColdStartV13.VisitTranslatedPolyIntegral.shift_diff
