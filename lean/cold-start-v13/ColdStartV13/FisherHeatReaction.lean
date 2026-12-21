import ColdStartV13.FisherClock
import Mathlib.Analysis.Calculus.Deriv.Add
import AutoSamplingTheory.TechnicalLemmas.Analysis.Calculus.Laplacian

/-!
# Pointwise relative Fisher heat identity in orthonormal coordinates

This isolates the product/Bochner cancellation needed to verify the
relative Fisher differential inequality. It works with the genuine
first time derivatives when supplied. Establishing these derivatives,
the spatial jet identities and dominated integration for actual heat
densities remains separate.
-/

namespace ColdStartV13.FisherHeatReaction

noncomputable section

variable {ι : Type*} [Fintype ι]

def dot (a b : ι → ℝ) : ℝ := ∑ i, a i * b i

def act (M : ι → ι → ℝ) (a : ι → ℝ) : ι → ℝ :=
  fun i => ∑ j, M i j * a j

def hsEnergy (M : ι → ι → ℝ) : ℝ := ∑ i, ∑ j, (M i j)^2

private theorem act_add (M : ι → ι → ℝ) (a b : ι → ℝ) :
    act M (a+b) = act M a + act M b := by
  funext i
  simp only [act, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem dot_add_right (a b c : ι → ℝ) : dot a (b+c) = dot a b + dot a c := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem dot_smul_right (a b : ι → ℝ) (t : ℝ) : dot a (t • b) = t * dot a b := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem dot_smul_left (a b : ι → ℝ) (t : ℝ) : dot (t • a) b = t * dot a b := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem dot_act_comm (M : ι → ι → ℝ) (a b : ι → ℝ)
    (hM : ∀ i j, M i j = M j i) : dot a (act M b) = dot b (act M a) := by
  simp only [dot, act, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hM j i]
  ring

/-- With a=∇ℓ, b=∇log q, A=D²ℓ, B=D² log q, d=∇Δℓ,
p the density and dp=Δp, this is
∂ₜ(p‖∇ℓ‖²)=Δ(p‖∇ℓ‖²)/2 - p‖D²ℓ‖²_HS + 2p·D²(log q)[∇ℓ,∇ℓ].
The gradient, Laplacian and heat-gradient identities entering the
cancellation are listed in the statement. -/
theorem reaction_identity (p dp : ℝ) (a b d da gp gs : ι → ℝ) (A B : ι → ι → ℝ)
    (ds : ℝ) (hA : ∀ i j, A i j = A j i)
    (hda : da = (1/2 : ℝ) • d + act B a + act A (b+a))
    (hgp : gp = p • (b+a)) (hgs : gs = (2 : ℝ) • act A a)
    (hds : ds = 2*hsEnergy A+2*dot a d) :
    dp/2 * dot a a+2*p*dot a da =
      (p*ds+2*dot gp gs+dot a a*dp)/2 - p*hsEnergy A + 2*p*dot a (act B a) := by
  rw [hda,hgp,hgs,hds, dot_smul_left, dot_smul_right (b+a), ← dot_act_comm A a (b+a) hA,
    dot_add_right, dot_add_right, dot_smul_right]
  ring

theorem hsEnergy_nonneg (A : ι → ι → ℝ) : 0 ≤ hsEnergy A :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- The actual time derivative of the Fisher density, whenever the time
derivatives of the density and score and the spatial jet identities have
been produced. This uses no assumed derivative of the Fisher density. -/
theorem hasDerivAt_pointwise_fisher (p : ℝ → ℝ) (a : ℝ → ι → ℝ) (t dp : ℝ)
    (b d da gp gs : ι → ℝ) (A B : ι → ι → ℝ) (ds : ℝ)
    (hp : HasDerivAt p (dp/2) t) (ha : ∀ i, HasDerivAt (fun u => a u i) (da i) t)
    (hA : ∀ i j, A i j = A j i)
    (hda : da = (1/2 : ℝ) • d + act B (a t) + act A (b+a t))
    (hgp : gp = p t • (b+a t)) (hgs : gs = (2 : ℝ) • act A (a t))
    (hds : ds = 2*hsEnergy A+2*dot (a t) d) :
    HasDerivAt (fun u => p u * dot (a u) (a u))
      ((p t*ds+2*dot gp gs+dot (a t) (a t)*dp)/2 - p t*hsEnergy A +
        2*p t*dot (a t) (act B (a t))) t := by
  have hh : HasDerivAt (fun u => dot (a u) (a u)) (2*dot (a t) da) t := by
    unfold dot
    have h (i : ι) := (ha i).mul (ha i)
    convert HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i) using 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have he := reaction_identity (p t) dp (a t) b d da gp gs A B ds hA hda hgp hgs hds
  convert hp.mul hh using 1
  rw [← he]
  ring

open MeasureTheory InnerProductSpace Filter
open ColdStartV13.RelativeDeBruijn
open AutoSamplingTheory.TechnicalLemmas.Analysis.Calculus
open scoped Topology Laplacian

section Flux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem hasCompactSupport_directionDomain_right {f g : E → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) (v : E) : DirectionDomain volume f g v := by
  have hd (u : E → ℝ) (hu : ContDiff ℝ 1 u) : Continuous (directional u v) :=
    ((hu.fderiv_right (m:=0) (by norm_num)).continuous.clm_apply continuous_const)
  have hdg : ContDiff ℝ 1 (directional g v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hg.fderiv_right (m:=1) (by norm_num))
  have hs : HasCompactSupport (directional g v) := hc.fderiv_apply ℝ v
  exact ⟨((hd f hf).mul hdg.continuous).integrable_of_hasCompactSupport hs.mul_left,
    (hf.continuous.mul (hd _ hdg)).integrable_of_hasCompactSupport (hs.fderiv_apply ℝ v).mul_left,
    (hf.continuous.mul hdg.continuous).integrable_of_hasCompactSupport hs.mul_left⟩

open Lean Elab Term Meta in
local elab "heat_ibp%" : term => do
  let mod := `ColdStartV13.RelativeDeBruijn
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ `spatial_ibp))

private theorem swap_laplacian_cutoff {f g : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) :
    (∫ x, g x * Laplacian.laplacian f x) = ∫ x, f x * Laplacian.laplacian g x := by
  let b := stdOrthonormalBasis ℝ E
  have hl := (heat_ibp%) b (volume : Measure E)
    (hg.differentiable (by norm_num)) hf (fun i =>
      DirectionDomain.of_hasCompactSupport volume (hg.of_le (by norm_num)) hf hc (b i))
  have hr := (heat_ibp%) b (volume : Measure E)
    (hf.differentiable (by norm_num)) hg (fun i =>
      hasCompactSupport_directionDomain_right (hf.of_le (by norm_num)) hg hc (b i))
  rw [hl.2.2, hr.2.2]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The integrated Laplacian of a C² function vanishes whenever just the
function and the Laplacian itself are integrable. The radial cutoff proof
does not require global integrability or a pointwise vanishing condition
on the first derivative. In particular it applies to a Fisher density
once its Laplacian has been controlled. -/
theorem integral_laplacian_eq_zero [Nontrivial E] {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hfi : Integrable f (volume : Measure E))
    (hLi : Integrable (Laplacian.laplacian f) (volume : Measure E)) :
    (∫ x, Laplacian.laplacian f x) = 0 := by
  let R := fun n : ℕ => (n:ℝ)+1
  let χ := fun n : ℕ => (Cutoff.radialSmoothCutoff (R n) : E → ℝ)
  have hR (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  have hRt : Tendsto R atTop atTop :=
    tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop
  have hχ (n : ℕ) : ContDiff ℝ 2 (χ n) :=
    (Cutoff.radialSmoothCutoff_contDiff (hR n)).of_le (by simp)
  have hχs (n : ℕ) : HasCompactSupport (χ n) := Cutoff.radialSmoothCutoff_hasCompactSupport (hR n)
  have hχb (n : ℕ) (x : E) : |χ n x| ≤ 1 := by
    rw [abs_of_nonneg (Cutoff.radialSmoothCutoff_mem_Icc (R n) x).1]
    exact (Cutoff.radialSmoothCutoff_mem_Icc (R n) x).2
  have htχ (x : E) : Tendsto (fun n => χ n x) atTop (𝓝 1) :=
    (Cutoff.radialSmoothCutoff_tendsto_one x).comp hRt
  have hl : Tendsto (fun n => ∫ x, χ n x * Laplacian.laplacian f x)
      atTop (𝓝 (∫ x, Laplacian.laplacian f x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖Laplacian.laplacian f x‖)
    · exact fun n => (hχ n).continuous.aestronglyMeasurable.mul hLi.aestronglyMeasurable
    · exact hLi.norm
    · exact fun n => Eventually.of_forall fun x => by
        rw [norm_mul,Real.norm_eq_abs (χ n x)]
        exact (mul_le_mul_of_nonneg_right (hχb n x) (norm_nonneg _)).trans_eq (one_mul _)
    · exact Eventually.of_forall fun x => by
        simpa only [one_mul] using (htχ x).mul (tendsto_const_nhds (x:=Laplacian.laplacian f x))
  obtain ⟨C,hC,hbound⟩ :=
    AutoSamplingTheory.TechnicalLemmas.Analysis.Calculus.Laplacian.radialSmoothCutoff_laplacian_bound (E:=E)
  let K := (Module.finrank ℝ E : ℝ)*C
  have hbn (n : ℕ) (x : E) : ‖Laplacian.laplacian (χ n) x‖ ≤ K/(R n)^2 := by
    simpa only [K, χ, mul_div_assoc] using hbound (R n) (hR n) x
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) hC.le
  have hrL : Tendsto (fun n => K/(R n)^2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => div_nonneg hK (sq_nonneg _)) (fun n => ?_)
      (hRt.const_div_atTop K)
    apply div_le_div_of_nonneg_left hK (hR n)
    dsimp [R]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have htL (x : E) : Tendsto (fun n => Laplacian.laplacian (χ n) x) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => hbn n x) hrL)
  have hr : Tendsto (fun n => ∫ x, f x * Laplacian.laplacian (χ n) x) atTop (𝓝 0) := by
    have hdc := tendsto_integral_of_dominated_convergence (μ := (volume : Measure E))
      (F := fun n x => f x * Laplacian.laplacian (χ n) x) (f := fun _ => (0:ℝ))
      (fun x => K*‖f x‖)
      (fun n => hfi.aestronglyMeasurable.mul
        (AutoSamplingTheory.TechnicalLemmas.Analysis.Calculus.Laplacian.continuous_laplacian_of_contDiff_two
          (hχ n)).aestronglyMeasurable)
      (hfi.norm.const_mul K)
      (fun n => Eventually.of_forall fun x => by
        rw [norm_mul,mul_comm K]
        refine mul_le_mul_of_nonneg_left ((hbn n x).trans (div_le_self (by dsimp [K]; positivity) ?_))
          (norm_nonneg _)
        dsimp [R]
        nlinarith [Nat.cast_nonneg (α := ℝ) n])
      (Eventually.of_forall fun x => by
        simpa only [mul_zero] using (tendsto_const_nhds (x := f x)).mul (htL x))
    simpa only [integral_zero] using hdc
  have he (n : ℕ) : (∫ x, χ n x * Laplacian.laplacian f x) =
      ∫ x, f x * Laplacian.laplacian (χ n) x := swap_laplacian_cutoff hf (hχ n) (hχs n)
  exact tendsto_nhds_unique hl ((tendsto_congr he).2 hr)

end Flux

end
end ColdStartV13.FisherHeatReaction
