import ColdStartV13.VisitTerminalBetaPathReadDerivative
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace ColdStartV13.VisitTerminalBetaReadFTC
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalReadGeometry ColdStartV13.VisitTerminalSpatialMotion
open ColdStartV13.VisitTerminalBetaRowNormal
open ColdStartV13.VisitTerminalBetaReadVelocity (row)
open scoped Topology
noncomputable section
variable {S C E : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup C] [InnerProductSpace ℝ C]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace (Tape S C E)] [BorelSpace (Tape S C E)]

omit [MeasurableSpace (Tape S C E)] [BorelSpace (Tape S C E)] in
theorem cost (row : C×ℝ) (x : Tape S C E) :
    ‖line row x‖≤(‖row.1‖+ |row.2|) *‖x‖ := by
  have hB : ‖x.2.1‖≤‖x‖ := by rw [Prod.norm_def,Prod.norm_def]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hG : ‖x.2.2‖≤‖x‖ := by rw [Prod.norm_def,Prod.norm_def]; exact (le_max_right _ _).trans (le_max_right _ _)
  rw [line_apply]
  calc
    _ ≤ ‖x.2.1 row.1‖+‖row.2 • x.2.2‖ := norm_add_le _ _
    _ ≤ ‖x‖*‖row.1‖+ |row.2| * ‖x‖ := by
      rw [norm_smul,Real.norm_eq_abs]
      exact add_le_add (((x.2.1).le_opNorm _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _)))
        (mul_le_mul_of_nonneg_left hG (abs_nonneg _))
    _ = _ := by ring

/-- Differentiate compactly supported tests of the actual beta-moving
physical observation on its single fixed raw law. The instantaneous
velocity is the exact beta row derivative, not a frozen-h p-rate. -/
theorem actual (μ : Measure (Tape S C E)) [IsFiniteMeasure μ]
    (h1 : Integrable (fun x=>x) μ) (e d₀ n : C) {b : ℝ} (hb : b≠0)
    (hV : 0<1-inner ℝ (row e d₀ b) (row e d₀ b))
    (φ : S×(E×E)→ℝ) (hφ : ContDiff ℝ 1 φ) {K : ℝ}
    (hK : ∀x,‖φ x‖≤K ∧ ‖fderiv ℝ φ x‖≤K) :
    let T := fun t=>read (S:=S) (E:=E) n (betaPath e d₀ t)
    let U := fun t=>line (S:=S) (E:=E) (betaSpeed e d₀ t)
    HasDerivAt (fun t=>∫x,φ (T t x) ∂μ) (∫x,fderiv ℝ φ (T b x) (0,(0,U b x)) ∂μ) b := by
  intro T U
  let V := fun t=>1-inner ℝ (row e d₀ t) (row e d₀ t)
  have hbV : 0<V b := hV
  let M := fun t=>‖(betaSpeed e d₀ t).1‖+|(betaSpeed e d₀ t).2|
  have hcV : ContinuousAt V b := by dsimp [V,row];fun_prop (disch := assumption)
  have hcM : ContinuousAt M b := by
    have hb₂ : b ^ 2 ≠ 0 := pow_ne_zero _ hb
    have hs : Real.sqrt (V b)≠0 := (Real.sqrt_pos.mpr hbV).ne'
    dsimp [M,betaSpeed,V,row] at hs ⊢
    fun_prop (disch := assumption)
  let dom := {t:ℝ | t≠0 ∧ 0<V t ∧ M t<M b+1}
  have hDom : dom∈𝓝 b := by
    have hn : ∀ᶠ t : ℝ in 𝓝 b, t ≠ 0 := isOpen_ne.mem_nhds hb
    have hv : ∀ᶠ t in 𝓝 b, 0 < V t := hcV.tendsto.eventually_const_lt hbV
    have hm : ∀ᶠ t in 𝓝 b, M t < M b + 1 :=
      hcM.tendsto.eventually_lt_const (lt_add_of_pos_right _ zero_lt_one)
    exact hn.and (hv.and hm)
  let F := fun t x=>φ (T t x)
  let T' := fun t x=>fderiv ℝ φ (T t x) (0,(0,U t x))
  have cF (t) : Continuous (F t) := hφ.continuous.comp (T t).continuous
  have cT' (t) : Continuous (T' t) := by
    apply ((hφ.continuous_fderiv (by norm_num)).comp (T t).continuous).clm_apply
    exact continuous_const.prodMk (continuous_const.prodMk (U t).continuous)
  have hK₀ : 0≤K := (norm_nonneg (φ 0)).trans (hK 0).1
  have hF : Integrable (F b) μ :=
    memLp_one_iff_integrable.mp (MemLp.of_bound (cF b).aestronglyMeasurable K (ae_of_all _ fun x=>(hK _).1))
  have hBound : Integrable (fun x=>K*(M b+1)*‖x‖) μ := h1.norm.const_mul _
  have bound (x : Tape S C E) (t : ℝ) (ht : t∈dom) : ‖T' t x‖≤K*(M b+1)*‖x‖ := by
    have hv := (cost (betaSpeed e d₀ t) x).trans (mul_le_mul_of_nonneg_right ht.2.2.le (norm_nonneg x))
    have hV : ‖((0,(0,U t x)):S×(E×E))‖=‖U t x‖ := by simp [Prod.norm_def]
    have hd := (fderiv ℝ φ (T t x)).le_opNorm (0,(0,U t x))
    rw [hV] at hd
    exact (hd.trans (mul_le_mul (hK _).2 hv (norm_nonneg _) hK₀)).trans_eq (mul_assoc _ _ _).symm
  have hder (t : ℝ) (ht : t∈dom) (x : Tape S C E) : HasDerivAt (fun u=>F u x) (T' t x) t := by
    have hP := VisitTerminalBetaPathReadDerivative.actual e d₀ n ht.1 ht.2.1 x
    exact ((hφ.differentiable (by norm_num) (T t x)).hasFDerivAt.comp_hasDerivAt t hP)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=F) (F':=T') hDom
    (Eventually.of_forall fun t=>(cF t).aestronglyMeasurable) hF (cT' b).aestronglyMeasurable
    (ae_of_all _ bound) hBound (ae_of_all _ fun x t ht=>hder t ht x)).2

end
end ColdStartV13.VisitTerminalBetaReadFTC
#print axioms ColdStartV13.VisitTerminalBetaReadFTC.actual
