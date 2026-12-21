import ColdStartV13.PositiveQuantile
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Smooth dependence of a scalar transport fiber on its prefix

This is the implicit quantile step needed by triangular transport.
No uniform positive lower bound for the densities is required. -/
namespace ColdStartV13.ParametricQuantile

open Filter Set MeasureTheory
open ColdStartV13.PositiveQuantile
open scoped Topology

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

structure PositiveFiber (f : H → ℝ → ℝ) : Prop where
  integrable : ∀ h, Integrable (f h) volume
  continuous : ∀ h, Continuous (f h)
  positive : ∀ h x, 0 < f h x
  mass : ∀ h, ∫ x, f h x ∂volume = 1

def cum (f : H → ℝ → ℝ) (p : H × ℝ) := cumulative (f p.1) p.2

def fiberQuantile {f g : H → ℝ → ℝ} (hf : PositiveFiber f) (hg : PositiveFiber g)
    (p : H × ℝ) : ℝ :=
  rearrange (hf.integrable p.1) (hf.continuous p.1) (hf.positive p.1) (hf.mass p.1)
    (hg.integrable p.1) (hg.continuous p.1) (hg.positive p.1) (hg.mass p.1) p.2

omit [NormedAddCommGroup H] [NormedSpace ℝ H] in
theorem matching {f g : H → ℝ → ℝ} (hf : PositiveFiber f) (hg : PositiveFiber g)
    (p : H × ℝ) : cum g (p.1, fiberQuantile hf hg p) = cum f p :=
  rearrange_cumulative (hf.integrable p.1) (hf.continuous p.1) (hf.positive p.1) (hf.mass p.1)
    (hg.integrable p.1) (hg.continuous p.1) (hg.positive p.1) (hg.mass p.1) p.2

omit [NormedSpace ℝ H] in
theorem continuous_fiberQuantile {f g : H → ℝ → ℝ} (hf : PositiveFiber f)
    (hg : PositiveFiber g) (hF : Continuous (cum f)) (hG : Continuous (cum g)) :
    Continuous (fiberQuantile hf hg) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  rw [Metric.continuousAt_iff']
  intro ε hε
  let q := fiberQuantile hf hg p
  have hm (h : H) := cumulative_strictMono (hg.integrable h) (hg.continuous h) (hg.positive h)
  have h0 : cum g (p.1,q-ε) < cum f p := by
    rw [← matching hf hg p]
    exact hm p.1 (show q-ε < q by linarith)
  have h1 : cum f p < cum g (p.1,q+ε) := by
    rw [← matching hf hg p]
    exact hm p.1 (show q < q+ε by linarith)
  have hl := (hG.comp (continuous_fst.prodMk (continuous_const (y:=q-ε)))).continuousAt.eventually_lt
    hF.continuousAt h0
  have hr := hF.continuousAt.eventually_lt
    (hG.comp (continuous_fst.prodMk (continuous_const (y:=q+ε)))).continuousAt h1
  filter_upwards [hl,hr] with y hy₀ hy₁
  change cum g (y.1,q-ε) < cum f y at hy₀
  change cum f y < cum g (y.1,q+ε) at hy₁
  rw [← matching hf hg y] at hy₀ hy₁
  have hL := (hm y.1).lt_iff_lt.mp hy₀
  have hR := (hm y.1).lt_iff_lt.mp hy₁
  change q-ε < fiberQuantile hf hg y at hL
  change fiberQuantile hf hg y < q+ε at hR
  rw [Real.dist_eq,abs_lt]
  change -ε < fiberQuantile hf hg y-q ∧ fiberQuantile hf hg y-q < ε
  exact ⟨by linarith,by linarith⟩

theorem vertical_derivative {g : H → ℝ → ℝ} (hg : PositiveFiber g)
    (hG : Differentiable ℝ (cum g)) (p : H × ℝ) :
    fderiv ℝ (cum g) p (0,1) = g p.1 p.2 := by
  have hArg := (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have h := (hG p).hasFDerivAt.comp_hasDerivAt p.2 hArg
  change HasDerivAt (cumulative (g p.1)) (fderiv ℝ (cum g) p (0,1)) p.2 at h
  exact h.unique (cumulative_hasDerivAt (hg.integrable p.1) (hg.continuous p.1) p.2)

theorem contDiff_fiberQuantile {f g : H → ℝ → ℝ} (hf : PositiveFiber f)
    (hg : PositiveFiber g) (hF : ContDiff ℝ 1 (cum f)) (hG : ContDiff ℝ 1 (cum g)) :
    ContDiff ℝ 1 (fiberQuantile hf hg) := by
  let S : H × ℝ → H × ℝ := fun p => (p.1,fiberQuantile hf hg p)
  have hS : Continuous S := continuous_fst.prodMk
    (continuous_fiberQuantile hf hg hF.continuous hG.continuous)
  let F : H × ℝ → H × ℝ := fun p => (p.1,cum f p)
  let G : H × ℝ → H × ℝ := fun p => (p.1,cum g p)
  let π := ContinuousLinearMap.fst ℝ H ℝ
  let σ := ContinuousLinearMap.snd ℝ H ℝ
  let I := ContinuousLinearMap.inl ℝ H ℝ
  let dF := fun p => fderiv ℝ (cum f) p
  let dG := fun p => fderiv ℝ (cum g) (S p)
  let c := fun p => dG p (0,1)
  let A := fun p => π.prod (dG p)
  let B := fun p => π.prod ((c p)⁻¹ • (σ - (dG p).comp (I.comp π)))
  let C := fun p => π.prod (dF p)
  have hc (p : H × ℝ) : 0 < c p := by
    change 0 < fderiv ℝ (cum g) (S p) (0,1)
    rw [vertical_derivative hg hG.differentiable_one]
    exact hg.positive _ _
  have hLeft (p : H × ℝ) : Function.LeftInverse (B p) (A p) := by
    intro y
    have he : dG p (y.1,0)+ y.2*c p = dG p y := by
      rw [show y.2*c p = dG p (y.2 • (0,1)) from (map_smul (dG p) y.2 (0,1)).symm,← map_add]
      congr 1
      ext <;> simp
    apply Prod.ext
    · rfl
    · change (c p)⁻¹*(dG p y-dG p (y.1,0)) = y.2
      field_simp [(hc p).ne']
      linarith only [he]
  have hAt (p : H × ℝ) :
      HasFDerivAt S ((B p).comp (C p)) p := by
    apply HasFDerivAt.of_comp_of_leftInverse hS.continuousAt
      (f:=G) (h:=F) (f':=A p) (h':=C p)
    · exact π.hasFDerivAt.prodMk ((hG.differentiable_one (S p)).hasFDerivAt)
    · exact π.hasFDerivAt.prodMk ((hF.differentiable_one p).hasFDerivAt)
    · exact Eventually.of_forall fun y => Prod.ext rfl (matching hf hg y)
    · exact hLeft p
  have hdc : Continuous dG := (hG.continuous_fderiv (by norm_num)).comp hS
  have hc' : Continuous c := hdc.clm_apply continuous_const
  have hB : Continuous B := by
    change Continuous (fun p => ContinuousLinearMap.prodL ℝ
      (π,(c p)⁻¹ • (σ - (dG p).comp (I.comp π))))
    apply (ContinuousLinearMap.prodL ℝ).continuous.comp
    exact continuous_const.prodMk ((hc'.inv₀ fun p => (hc p).ne').smul
      (continuous_const.sub (hdc.clm_comp continuous_const)))
  have hC : Continuous C := (ContinuousLinearMap.prodL ℝ).continuous.comp
    (continuous_const.prodMk (hF.continuous_fderiv (by norm_num)))
  have hSD : ContDiff ℝ 1 S := contDiff_one_iff_hasFDerivAt.mpr
    ⟨fun p => (B p).comp (C p),hB.clm_comp hC,hAt⟩
  exact hSD.snd

end
end ColdStartV13.ParametricQuantile
