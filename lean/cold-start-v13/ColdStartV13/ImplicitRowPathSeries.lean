import ColdStartV13.ImplicitRowTaylor
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Analytic.ChangeOrigin

/-!
# Uniform analytic lifting to compact paths

A family of actual pointwise series with a common radius and
bounded coefficients gives the actual Nemytskii map on the Banach
space of continuous paths. This is uniform sup-norm convergence,
not differentiation of scalar evaluations alone.
-/

namespace ColdStartV13.ImplicitRowPathSeries

open Finset Filter
open scoped Topology

noncomputable section

variable {Ω E F : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Assemble a continuously varying family of multilinear maps
into a pointwise multilinear map on continuous paths. -/
def coefficientFun {n : ℕ} (p : Ω→E [×n]→L[ℝ] F) (hp : Continuous p) :
    MultilinearMap ℝ (fun _ : Fin n=>C(Ω,E)) C(Ω,F) where
  toFun v := ⟨fun t=>p t (fun j=>v j t), continuous_eval.comp (hp.prodMk (continuous_pi fun j=>(v j).continuous))⟩
  map_update_add' := by
    intro _ v j y z
    ext t
    change p t (fun k=>Function.update v j (y+z) k t) =
      p t (fun k=>Function.update v j y k t)+p t (fun k=>Function.update v j z k t)
    have h (w : C(Ω,E)) :
        (fun k=>Function.update v j w k t)=Function.update (fun k=>v k t) j (w t) := by
      funext k
      by_cases hk : k=j <;> simp [Function.update,hk]
    simp only [h,ContinuousMap.add_apply,ContinuousMultilinearMap.map_update_add]
  map_update_smul' := by
    intro _ v j a y
    ext t
    change p t (fun k=>Function.update v j (a•y) k t) = a•p t (fun k=>Function.update v j y k t)
    have h (w : C(Ω,E)) :
        (fun k=>Function.update v j w k t)=Function.update (fun k=>v k t) j (w t) := by
      funext k
      by_cases hk : k=j <;> simp [Function.update,hk]
    simp only [h,ContinuousMap.smul_apply,ContinuousMultilinearMap.map_update_smul]

omit [CompactSpace Ω] in
theorem coefficientFun_eval {n : ℕ} (p : Ω→E [×n]→L[ℝ] F) (hp : Continuous p)
    (v : Fin n→C(Ω,E)) (t : Ω) : coefficientFun p hp v t = p t (fun j=>v j t) := rfl

theorem coefficientFun_bound {n : ℕ} (p : Ω→E [×n]→L[ℝ] F) (hp : Continuous p)
    {c : ℝ} (hc : 0≤c) (hb : ∀ t,‖p t‖≤c) (v : Fin n→C(Ω,E)) :
    ‖coefficientFun p hp v‖≤c*(∏ j,‖v j‖) := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  rw [coefficientFun_eval]
  apply (ContinuousMultilinearMap.le_opNorm _ _).trans
  have he : ∏ j,‖v j t‖ ≤ ∏ j,‖v j‖ := by
    gcongr with j
    exact (v j).norm_coe_le_norm t
  exact mul_le_mul (hb t) he (by positivity) hc

/-- The bounded multilinear coefficient, acting in the sup norm. -/
def pathSeries (p : Ω→FormalMultilinearSeries ℝ E F) (hp : ∀ n,Continuous (fun t=>p t n))
    (c : ℕ→ℝ) (hc : ∀ n,0≤c n) (hb : ∀ t n,‖p t n‖≤c n) :
    FormalMultilinearSeries ℝ C(Ω,E) C(Ω,F) :=
  fun n => (coefficientFun (fun t=>p t n) (hp n)).mkContinuous (c n)
    (coefficientFun_bound _ _ (hc n) (fun t=>hb t n))

theorem pathSeries_eval (p : Ω→FormalMultilinearSeries ℝ E F) (hp : ∀ n,Continuous (fun t=>p t n))
    (c : ℕ→ℝ) (hc : ∀ n,0≤c n) (hb : ∀ t n,‖p t n‖≤c n)
    (n : ℕ) (v : Fin n→C(Ω,E)) (t : Ω) :
    pathSeries p hp c hc hb n v t = p t n (fun j=>v j t) := rfl

theorem pathSeries_norm (p : Ω→FormalMultilinearSeries ℝ E F) (hp : ∀ n,Continuous (fun t=>p t n))
    (c : ℕ→ℝ) (hc : ∀ n,0≤c n) (hb : ∀ t n,‖p t n‖≤c n) (n : ℕ) :
    ‖pathSeries p hp c hc hb n‖≤c n :=
  (coefficientFun (fun t=>p t n) (hp n)).mkContinuous_norm_le (hc n) _

variable [CompleteSpace F]

/-- Pointwise Taylor expansions with a common radius and a
uniform geometric envelope imply the actual uniform Banach
Taylor expansion of the lifted function. -/
theorem lifting_hasFPowerSeriesOnBall (f : Ω→E→F) (hfc : Continuous (Function.uncurry f))
    (Y : C(Ω,E)) (p : Ω→FormalMultilinearSeries ℝ E F) (hp : ∀ n,Continuous (fun t=>p t n))
    {R : NNReal} (hR : 0<R) {M : ℝ} (hM : 0≤M)
    (hb : ∀ t n,‖p t n‖*(R:ℝ)^n≤M)
    (hAt : ∀ t,HasFPowerSeriesOnBall (f t) (p t) (Y t) R) :
    let N : C(Ω,E)→C(Ω,F) := fun v=>⟨fun t=>f t (v t), hfc.comp (continuous_id.prodMk v.continuous)⟩
    ∃ P : FormalMultilinearSeries ℝ C(Ω,E) C(Ω,F), HasFPowerSeriesOnBall N P Y R := by
  intro N
  have hRp : 0<(R:ℝ) := hR
  let C := fun n : ℕ=>M/(R:ℝ)^n
  have hc (n : ℕ) : 0≤C n := by dsimp [C]; positivity
  have hbc (t : Ω) (n : ℕ) : ‖p t n‖≤C n := (le_div_iff₀ (pow_pos hRp n)).mpr (hb t n)
  let P := pathSeries p hp C hc hbc
  have hBP (n : ℕ) : ‖P n‖*(R:ℝ)^n≤M := by
    exact mul_le_mul_of_nonneg_right (pathSeries_norm p hp C hc hbc n) (by positivity)
      |>.trans (div_mul_cancel₀ _ (pow_ne_zero _ hRp.ne')).le
  refine ⟨P,P.le_radius_of_bound M hBP,by exact_mod_cast hR,?_⟩
  intro V hV
  have hnorm_lt : ‖V‖<(R:ℝ) := by exact_mod_cast
    (show ‖V‖₊<R from ENNReal.coe_lt_coe.mp (by simpa only [Metric.mem_eball,edist_zero_right,enorm_eq_nnnorm] using hV))
  have hG : Summable (fun n : ℕ=>M*(‖V‖/(R:ℝ))^n) :=
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hRp).mpr hnorm_lt)).mul_left _
  have hW (n : ℕ) : ‖P n (fun _=>V)‖≤M*(‖V‖/(R:ℝ))^n := by
    calc
      _ ≤ ‖P n‖*∏ _ : Fin n,‖V‖ := ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖P n‖*‖V‖^n := by rw [prod_const,card_univ,Fintype.card_fin]
      _ ≤ C n*‖V‖^n := mul_le_mul_of_nonneg_right (pathSeries_norm p hp C hc hbc n) (by positivity)
      _ = _ := by dsimp [C]; rw [div_pow]; ring
  have hS := hG.of_norm_bounded (f:=fun n=>P n (fun _=>V)) hW
  convert hS.hasSum using 1
  ext t
  have hVt : V t∈Metric.eball 0 (R:ENNReal) := by
    rw [Metric.mem_eball,edist_zero_right,enorm_eq_nnnorm,ENNReal.coe_lt_coe]
    exact (show ‖V t‖≤‖V‖ from V.norm_coe_le_norm t).trans_lt hnorm_lt
  have hpV := (hAt t).hasSum hVt
  have hQ := (ContinuousMap.evalCLM ℝ t).hasSum hS.hasSum
  simp only [ContinuousMap.evalCLM_apply] at hQ
  exact hpV.unique hQ

end
end ColdStartV13.ImplicitRowPathSeries
