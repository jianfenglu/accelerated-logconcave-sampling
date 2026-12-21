import ColdStartV13.StandardAxiomAudit
import ColdStartV13.BoundedHeatKernel

/-! The actual bounded-test Gaussian semigroup is C² in space at
positive variance, has a jointly continuous spatial derivative, and
solves the heat equation with the exact `Δ/2` normalization. -/
namespace ColdStartV13.BoundedHeatPDE
open Set Filter Topology MeasureTheory InnerProductSpace
open ColdStartV13.HeatEquation ColdStartV13.BoundedBackwardHeat ColdStartV13.BoundedHeatKernel
open scoped Laplacian BoundedContinuousFunction
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace
private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

private theorem K_contAt {X : Type*} [TopologicalSpace X]
    {u : X → ℝ} {y x : X → E} {p : X}
    (hu : ContinuousAt u p) (hy : ContinuousAt y p) (hx : ContinuousAt x p) (hp : 0 < u p) :
    ContinuousAt (fun q => K (u q) (y q) (x q)) p := by
  unfold K prefactor weight
  refine (((Real.continuous_sqrt.continuousAt.comp
    (continuousAt_const.mul hu)).inv₀ (show Real.sqrt (2*Real.pi*u p) ≠ 0 by positivity)).pow _).mul ?_
  exact Real.continuous_exp.continuousAt.comp (((hx.sub hy).norm.pow 2).neg.div
    (continuousAt_const.mul hu) (show 2*u p ≠ 0 by positivity))

private theorem D_contAt {X : Type*} [TopologicalSpace X]
    {u : X → ℝ} {y x : X → E} {p : X}
    (hu : ContinuousAt u p) (hy : ContinuousAt y p) (hx : ContinuousAt x p) (hp : 0 < u p) :
    ContinuousAt (fun q => D (u q) (y q) (x q)) p :=
  ((K_contAt hu hy hx hp).div hu hp.ne').smul
    ((I (E:=E)).continuous.continuousAt.comp (hx.sub hy))

private theorem DD_contAt {X : Type*} [TopologicalSpace X]
    {u : X → ℝ} {y x : X → E} {p : X}
    (hu : ContinuousAt u p) (hy : ContinuousAt y p) (hx : ContinuousAt x p) (hp : 0 < u p) :
    ContinuousAt (fun q => DD (u q) (y q) (x q)) p := by
  unfold DD
  refine (((K_contAt hu hy hx hp).div hu hp.ne').smul continuousAt_const).add ?_
  let A := ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)
  have h₁ := A.continuous.continuousAt.comp ((hu.inv₀ hp.ne').smul (D_contAt hu hy hx hp))
  have h₂ := (I (E:=E)).continuous.continuousAt.comp (hx.sub hy)
  exact h₁.clm_apply h₂

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

def heatD (f : E →ᵇ ℝ) (u : ℝ) (y : E) : E →L[ℝ] ℝ :=
  ∫ x, f x • D u y x

def heatDD (f : E →ᵇ ℝ) (u : ℝ) (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ∫ x, f x • DD u y x

private theorem K_heat_fun (f : E →ᵇ ℝ) {u : ℝ} (hu : 0 < u) :
    applyHeat f u = fun y => ∫ x, f x*K u y x := by
  ext y
  rw [applyHeat_eq_density f hu]
  congr 1
  ext x
  rw [K_eq_density,mul_comm]

private theorem kernel_integrable_slice (f : E →ᵇ ℝ) {u : ℝ} (hu : 0 < u) (y : E) :
    Integrable (fun x => f x*K u y x) volume ∧
    Integrable (fun x => f x • D u y x) volume ∧
    Integrable (fun x => f x • DD u y x) volume := by
  obtain ⟨B,hB,hBe⟩ := kernel_spatial_envelope hu le_rfl y
  have hK (x : E) := hBe u ⟨le_rfl,le_rfl⟩ y (Metric.mem_ball_self zero_lt_one) x
  have c₀ : Continuous (fun x => K u y x) := continuous_iff_continuousAt.mpr fun _ =>
    K_contAt continuousAt_const continuousAt_const continuousAt_id hu
  have c₁ : Continuous (fun x => D u y x) := continuous_iff_continuousAt.mpr fun _ =>
    D_contAt continuousAt_const continuousAt_const continuousAt_id hu
  have c₂ : Continuous (fun x => DD u y x) := continuous_iff_continuousAt.mpr fun _ =>
    DD_contAt continuousAt_const continuousAt_const continuousAt_id hu
  refine ⟨(hB.const_mul ‖f‖).mono' (f.continuous.mul c₀).aestronglyMeasurable ?_,
    (hB.const_mul ‖f‖).mono' (f.continuous.smul c₁).aestronglyMeasurable ?_,
    (hB.const_mul ‖f‖).mono' (f.continuous.smul c₂).aestronglyMeasurable ?_⟩
  · exact Filter.Eventually.of_forall fun x => (norm_mul (f x) _).le.trans
      (mul_le_mul (f.norm_coe_le_norm x) (hK x).1 (norm_nonneg _) (norm_nonneg _))
  · exact Filter.Eventually.of_forall fun x => (norm_smul (f x) _).le.trans
      (mul_le_mul (f.norm_coe_le_norm x) (hK x).2.1 (norm_nonneg _) (norm_nonneg _))
  · exact Filter.Eventually.of_forall fun x => (norm_smul (f x) _).le.trans
      (mul_le_mul (f.norm_coe_le_norm x) (hK x).2.2 (norm_nonneg _) (norm_nonneg _))

theorem applyHeat_hasFDerivAt (f : E →ᵇ ℝ) {u : ℝ} (hu : 0 < u) (y : E) :
    HasFDerivAt (applyHeat f u) (heatD f u y) y := by
  rw [K_heat_fun f hu]
  obtain ⟨B,hB,hBe⟩ := kernel_spatial_envelope hu le_rfl y
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun z x => f x • D u z x)
    (bound := fun x => ‖f‖*B x)
    (Metric.ball_mem_nhds y (by norm_num : 0 < (1:ℝ)))
    (Filter.Eventually.of_forall fun z => (kernel_integrable_slice f hu z).1.aestronglyMeasurable)
    (kernel_integrable_slice f hu y).1 (kernel_integrable_slice f hu y).2.1.aestronglyMeasurable
    ?_ (hB.const_mul ‖f‖) ?_
  · refine Filter.Eventually.of_forall fun x z hz => ?_
    rw [norm_smul]
    exact mul_le_mul (f.norm_coe_le_norm x) (hBe u ⟨le_rfl,le_rfl⟩ z hz x).2.1
      (norm_nonneg _) (norm_nonneg _)
  · exact Filter.Eventually.of_forall fun x z _ => (kernel_hasFDerivAt hu z x).const_mul (f x)

theorem heatD_hasFDerivAt (f : E →ᵇ ℝ) {u : ℝ} (hu : 0 < u) (y : E) :
    HasFDerivAt (heatD f u) (heatDD f u y) y := by
  obtain ⟨B,hB,hBe⟩ := kernel_spatial_envelope hu le_rfl y
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun z x => f x • DD u z x)
    (bound := fun x => ‖f‖*B x)
    (Metric.ball_mem_nhds y (by norm_num : 0 < (1:ℝ)))
    (Filter.Eventually.of_forall fun z => (kernel_integrable_slice f hu z).2.1.aestronglyMeasurable)
    (kernel_integrable_slice f hu y).2.1 (kernel_integrable_slice f hu y).2.2.aestronglyMeasurable
    ?_ (hB.const_mul ‖f‖) ?_
  · refine Filter.Eventually.of_forall fun x z hz => ?_
    rw [norm_smul]
    exact mul_le_mul (f.norm_coe_le_norm x) (hBe u ⟨le_rfl,le_rfl⟩ z hz x).2.2
      (norm_nonneg _) (norm_nonneg _)
  · exact Filter.Eventually.of_forall fun x z _ => (kernel_derivative_hasFDerivAt hu z x).const_smul (f x)

private theorem jets_contAt (f : E →ᵇ ℝ) (p : ℝ×E) (hp : 0 < p.1) :
    ContinuousAt (Function.uncurry (heatD f)) p ∧
    ContinuousAt (Function.uncurry (heatDD f)) p := by
  let a := p.1/2
  let b := 2*p.1
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ b := by dsimp [a,b]; linarith
  obtain ⟨B,hB,hBe⟩ := kernel_spatial_envelope ha hab p.2
  have hN : Icc a b ×ˢ Metric.ball p.2 1 ∈ 𝓝 p := by
    apply prod_mem_nhds
    · exact Icc_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith)
    · exact Metric.ball_mem_nhds _ zero_lt_one
  have hP (q : ℝ×E) (hq : q ∈ Icc a b ×ˢ Metric.ball p.2 1) : 0 < q.1 :=
    ha.trans_le hq.1.1
  constructor
  · apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f‖*B x)
    · exact Filter.mem_of_superset hN fun q hq =>
        (kernel_integrable_slice f (hP q hq) q.2).2.1.aestronglyMeasurable
    · refine Filter.mem_of_superset hN fun q hq => ?_
      change ∀ᵐ x ∂(volume : Measure E), ‖f x • D q.1 q.2 x‖ ≤ ‖f‖*B x
      refine Filter.Eventually.of_forall fun x => ?_
      rw [norm_smul]
      exact mul_le_mul (f.norm_coe_le_norm x) (hBe q.1 hq.1 q.2 hq.2 x).2.1
        (norm_nonneg _) (norm_nonneg _)
    · exact hB.const_mul ‖f‖
    · exact Filter.Eventually.of_forall fun x => (D_contAt continuous_fst.continuousAt
        continuous_snd.continuousAt continuousAt_const hp).tendsto.const_smul (f x)
  · apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f‖*B x)
    · exact Filter.mem_of_superset hN fun q hq =>
        (kernel_integrable_slice f (hP q hq) q.2).2.2.aestronglyMeasurable
    · refine Filter.mem_of_superset hN fun q hq => ?_
      change ∀ᵐ x ∂(volume : Measure E), ‖f x • DD q.1 q.2 x‖ ≤ ‖f‖*B x
      refine Filter.Eventually.of_forall fun x => ?_
      rw [norm_smul]
      exact mul_le_mul (f.norm_coe_le_norm x) (hBe q.1 hq.1 q.2 hq.2 x).2.2
        (norm_nonneg _) (norm_nonneg _)
    · exact hB.const_mul ‖f‖
    · exact Filter.Eventually.of_forall fun x => (DD_contAt continuous_fst.continuousAt
        continuous_snd.continuousAt continuousAt_const hp).tendsto.const_smul (f x)

theorem applyHeat_spatial_contDiff (f : E →ᵇ ℝ) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 2 (applyHeat f t) := by
  have hd : fderiv ℝ (applyHeat f t) = heatD f t := funext fun y => (applyHeat_hasFDerivAt f ht y).fderiv
  apply (contDiff_succ_iff_fderiv (n:=1)).mpr
  refine ⟨fun x => (applyHeat_hasFDerivAt f ht x).differentiableAt,by simp,?_⟩
  rw [hd,contDiff_one_iff_fderiv]
  refine ⟨fun x => (heatD_hasFDerivAt f ht x).differentiableAt,?_⟩
  rw [show fderiv ℝ (heatD f t) = heatDD f t from funext fun y => (heatD_hasFDerivAt f ht y).fderiv]
  exact continuous_iff_continuousAt.mpr fun y => (jets_contAt f (t,y) ht).2.comp
    ((continuous_const (y:=t)).prodMk continuous_id).continuousAt

theorem applyHeat_spatial_derivative_continuousAt (f : E →ᵇ ℝ) (p : ℝ×E) (hp : 0 < p.1) :
    ContinuousAt (fun q : ℝ×E => fderiv ℝ (applyHeat f q.1) q.2) p := by
  apply (jets_contAt f p hp).1.congr
  filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt hp] with q hq
  exact (applyHeat_hasFDerivAt f hq q.2).fderiv.symm


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem K_swap (t : ℝ) (x y : E) : K t x y = K t y x := by
  unfold K weight
  rw [norm_sub_rev x y]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem DD_diag_swap (u : ℝ) (x y e : E) : DD u x y e e = DD u y x e e := by
  have hxy : inner ℝ (x-y) e = -inner ℝ (y-x) e := by
    rw [← inner_neg_left]
    congr 1
    abel
  simp only [DD,I,add_apply,smul_apply,smul_eq_mul,neg_apply,ContinuousLinearMap.smulRight_apply,
    D,innerSL_apply_apply]
  rw [K_swap u x y,hxy]
  ring

private theorem kernel_laplacian_as_trace {u : ℝ} (hu : 0 < u) (x y : E) :
    (Δ (density (.dirac y) u)) x =
      ∑ i, DD u y x ((stdOrthonormalBasis ℝ E) i) ((stdOrthonormalBasis ℝ E) i) := by
  have heq : density (.dirac y) u = fun z => K u z y :=
    funext fun z => (K_eq_density u y z).symm.trans (K_swap u y z)
  have heqD : fderiv ℝ (fun z => K u z y) = fun z => D u z y :=
    funext fun z => (kernel_hasFDerivAt hu z y).fderiv
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (stdOrthonormalBasis ℝ E),heq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply,heqD,(kernel_derivative_hasFDerivAt hu x y).fderiv]
  exact DD_diag_swap u x y _

theorem applyHeat_laplacian_eq (f : E →ᵇ ℝ) {u : ℝ} (hu : 0 < u) (y : E) :
    (Δ (applyHeat f u)) y = ∫ x, (Δ (density (.dirac y) u)) x*f x := by
  let b := stdOrthonormalBasis ℝ E
  have heqD : fderiv ℝ (applyHeat f u) = heatD f u :=
    funext fun z => (applyHeat_hasFDerivAt f hu z).fderiv
  let F := fun x => f x • DD u y x
  have hF : Integrable F volume := (kernel_integrable_slice f hu y).2.2
  have hL (v : E) :
      (∫ x, DD u y x v v*f x) = heatDD f u y v v := by
    let L := (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)
    have h := L.integral_comp_comm hF
    change (∫ x, f x*DD u y x v v) = heatDD f u y v v at h
    simpa only [mul_comm (f _)] using h
  have hI (v : E) : Integrable (fun x => DD u y x v v*f x) volume := by
    let L := (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)
    have h := L.integrable_comp hF
    change Integrable (fun x => f x*DD u y x v v) volume at h
    simpa only [mul_comm (f _)] using h
  simp_rw [kernel_laplacian_as_trace hu,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hI (b i)),laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  exact Finset.sum_congr rfl fun i _ => by
    rw [iteratedFDeriv_two_apply,heqD,(heatD_hasFDerivAt f hu y).fderiv,hL]
    rfl

/-- Backward heat tests are genuinely heat-PDE solutions: for positive
variance, the time derivative is the spatial Laplacian divided by two. -/
theorem applyHeat_PDE (f : E →ᵇ ℝ) {u : ℝ} (hu : 0 < u) (y : E) :
    HasDerivAt (fun v => applyHeat f v y) ((Δ (applyHeat f u)) y/2) u := by
  rw [applyHeat_laplacian_eq f hu y]
  convert applyHeat_time_hasDerivAt f hu y using 1
  rw [← integral_div]
  congr 1
  ext x
  ring

end
end ColdStartV13.BoundedHeatPDE

#assert_standard_axioms ColdStartV13.BoundedHeatPDE.applyHeat_spatial_contDiff
#print axioms ColdStartV13.BoundedHeatPDE.applyHeat_spatial_contDiff
#assert_standard_axioms ColdStartV13.BoundedHeatPDE.applyHeat_PDE
#print axioms ColdStartV13.BoundedHeatPDE.applyHeat_PDE
