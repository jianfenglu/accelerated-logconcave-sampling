import ColdStartV13.FisherHeatPointwise
import ColdStartV13.HeatReferenceCurvature

/-!
# Positive-time relative Fisher dissipation for actual heat laws

Quartic integrability of the first and second jets, together with the
already differentiated Fisher integral, supplies integrability of the
entire Fisher Laplacian from the pointwise identity. The Haar boundary
term then vanishes without assuming that the gradient vanishes at
infinity.
-/

namespace ColdStartV13.FisherHeatEvolution

open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open ColdStartV13.HeatSpatialJets ColdStartV13.HeatCommutation
open ColdStartV13.RelativeDeBruijn ColdStartV13.FisherSpatialCalculus
open ColdStartV13.FisherHeatTime ColdStartV13.FisherHeatReaction
open ColdStartV13.FisherHeatPointwise
open scoped Topology Laplacian ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} [Fintype ι]

open Lean Elab Term Meta in
local elab "posterior_moments_checked%" : term => do
  let mod := `ColdStartV13.HeatTail
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ `posterior_moments))

open Lean Elab Term Meta in
local elab "posterior_second_checked%" : term => do
  let mod := `ColdStartV13.HeatTail
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ `posterior_inner_second_le))

open Lean Elab Term Meta in
local elab "posterior_var_checked%" : term => do
  let mod := `ColdStartV13.HeatTail
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ `posterior_shift_second))

open Lean Elab Term Meta in
local elab "tangent_window_checked%" : term => do
  let mod := `ColdStartV13.FisherHeatTime
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ `directionalFisherTangent_window))

open Lean Elab Term Meta in
local elab "score_window_checked%" : term => do
  let mod := `ColdStartV13.FisherHeatTime
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ `scoreDifference_window))

open Lean Elab Term Meta in
local elab "tangent_meas_checked%" : term => do
  let mod := `ColdStartV13.FisherHeatTime
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ `measurable_scoreTangent))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hess_directional_eq_fderiv {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x e g : E) :
    directional (directional f e) g x = fderiv ℝ (fderiv ℝ f) x g e := by
  have hd := (hf.fderiv_right (m:=1) (by norm_num)).differentiable_one x
  unfold directional
  exact congrFun (congrArg DFunLike.coe
    (((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x hd.hasFDerivAt).fderiv)) g

theorem logDensity_hessian_growth (p : Measure E) [IsProbabilityMeasure p]
    {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x e g : E, ‖e‖ = 1 → ‖g‖ = 1 →
      |directional (directional (logDensity p u) e) g x| ≤ C*growth2 x := by
  obtain ⟨M,hM,hMd⟩ := normalized_second_le_growth p hu (le_refl u)
  refine ⟨1/u+M/u^2,by positivity,fun x e g he hg => ?_⟩
  obtain ⟨hP,hX,_,hU⟩ := (posterior_moments_checked%) p hu x
  let P := posterior p u x
  let J := secondIntegral p u x/normalizer p u x
  have hJE : covarianceBilin P e e ≤ J := by
    have h := (posterior_second_checked%) p hu x e he
    rw [← (posterior_var_checked%) hX x e] at h
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans h
  have hJG : covarianceBilin P g g ≤ J := by
    have h := (posterior_second_checked%) p hu x g hg
    rw [← (posterior_var_checked%) hX x g] at h
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans h
  have hCp := covarianceBilin_self_nonneg (μ:=P) (e+g)
  have hCm := covarianceBilin_self_nonneg (μ:=P) (e-g)
  simp only [map_add,add_apply,covarianceBilin_comm (μ:=P) g e] at hCp
  simp only [map_sub,sub_apply,covarianceBilin_comm (μ:=P) g e] at hCm
  have habs : |covarianceBilin P g e| ≤ J := by
    rw [covarianceBilin_comm (μ:=P) g e,abs_le]
    constructor <;> linarith only [hCp,hCm,hJE,hJG]
  have hUe : logDensity p u = -potential p u :=
    funext fun _ => (neg_neg _).symm
  have hNeg : fderiv ℝ (-potential p u) = -fderiv ℝ (potential p u) :=
    funext fun y => fderiv_neg
  rw [hess_directional_eq_fderiv (logDensity_contDiff p hu 2),hUe,hNeg,
    fderiv_neg,neg_apply,neg_apply,hU]
  have hinner := abs_real_inner_le_norm g e
  rw [he,hg,one_mul] at hinner
  have hMd' := hMd u ⟨le_rfl,le_rfl⟩ x
  change J ≤ M*growth2 x at hMd'
  have hG : 1 ≤ growth2 x := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x))
  calc
    _ = |inner ℝ g e/u - covarianceBilin P g e/u^2| := abs_neg _
    _ ≤ |inner ℝ g e/u|+|covarianceBilin P g e/u^2| := abs_sub _ _
    _ ≤ 1/u+(M*growth2 x)/u^2 := by
      rw [abs_div,abs_of_pos hu,abs_div,abs_of_nonneg (sq_nonneg u)]
      exact add_le_add (div_le_div_of_nonneg_right hinner hu.le)
        (div_le_div_of_nonneg_right (habs.trans hMd') (sq_nonneg _))
    _ ≤ _ := by
      rw [add_mul]
      refine add_le_add ?_ (le_of_eq (by ring))
      exact le_mul_of_one_le_right (by positivity : 0 ≤ 1/u) hG

private theorem directionalFisherTangent_integrable (p q : Measure E) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] (hp : MemLp (fun x : E => x) 4 p)
    {u : ℝ} (hu : 0 < u) (e : E) (he : ‖e‖ = 1) :
    Integrable (fun x => directionalFisherTangent p q u x e) (volume : Measure E) := by
  obtain ⟨C,_,hC⟩ := (tangent_window_checked%) p q hu (le_refl u) e he
  have hg := (density_growth4_integrable p hp (show 0 < 2*u by positivity)).const_mul C
  have hD := (gaussian_density_contDiff_pos p hu).1.continuous.measurable
  have hΔ := (AutoSamplingTheory.TechnicalLemmas.Analysis.Calculus.Laplacian.continuous_laplacian_of_contDiff_two (gaussian_density_contDiff_pos p hu).1).measurable
  have hS : Measurable (fun x => scoreDifference p q u x e) := by
    have hh (m : Measure E) [IsProbabilityMeasure m] :
        Continuous (directional (logDensity m u) e) :=
      (directional_contDiff (n:=0) (logDensity_contDiff m hu 1) e).continuous
    exact ((hh p).sub (hh q)).measurable
  have hPt := (tangent_meas_checked%) p u e
  have hQt := (tangent_meas_checked%) q u e
  have hM : Measurable (fun x => directionalFisherTangent p q u x e) := by
    unfold directionalFisherTangent
    fun_prop
  refine hg.mono' hM.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs]
  exact ((hC u ⟨le_rfl,le_rfl⟩ y).1).trans_eq (by ring)


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_grad (basis : OrthonormalBasis ι ℝ E) {f : E → ℝ}
    (hf : ContDiff ℝ 1 f) (i : ι) :
    Continuous (fun y => gradComponents basis f y i) :=
  (directional_contDiff (n:=0) hf (basis i)).continuous

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_hess (basis : OrthonormalBasis ι ℝ E) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (i j : ι) :
    Continuous (fun y => hessComponents basis f y i j) :=
  (directional_contDiff (n:=0) (directional_contDiff (n:=1) hf (basis i)) (basis j)).continuous

def HessianEnergy (basis : OrthonormalBasis ι ℝ E) (p q : Measure E) (u : ℝ) (x : E) : ℝ :=
  density p u x*hsEnergy (hessComponents basis (logRelative p q u) x)

def CurvatureEnergy (basis : OrthonormalBasis ι ℝ E) (p q : Measure E) (u : ℝ) (x : E) : ℝ :=
  2*density p u x*dot (gradComponents basis (logRelative p q u) x)
    (act (hessComponents basis (logDensity q u) x) (gradComponents basis (logRelative p q u) x))

private theorem hessianEnergy_integrable (basis : OrthonormalBasis ι ℝ E)
    (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hp : MemLp (fun x : E => x) 4 p) {u : ℝ} (hu : 0 < u) :
    Integrable (HessianEnergy basis p q u) (volume : Measure E) := by
  obtain ⟨A,hA,hPa⟩ := logDensity_hessian_growth p hu
  obtain ⟨B,hB,hQb⟩ := logDensity_hessian_growth q hu
  have hi := density_growth4_integrable p hp hu
  have hL := logRelative_contDiff p q hu 2
  have hD := (gaussian_density_contDiff_pos p hu).1.continuous
  unfold HessianEnergy hsEnergy
  simp_rw [Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  refine (hi.const_mul ((A+B)^2)).mono'
    (hD.mul ((continuous_hess basis hL i j).pow 2)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have hPos := (gaussian_density_contDiff_pos p hu).2 x
  have he (k : ι) := basis.orthonormal.norm_eq_one k
  have hH₁ := hPa x (basis i) (basis j) (he i) (he j)
  have hH₂ := hQb x (basis i) (basis j) (he i) (he j)
  have hdiff : |hessComponents basis (logRelative p q u) x i j| ≤ (A+B)*growth2 x := by
    have hP := logDensity_contDiff p hu 2
    have hQ := logDensity_contDiff q hu 2
    change |directional (directional (fun x => logDensity p u x-logDensity q u x) (basis i))
      (basis j) x| ≤ _
    rw [directional_sub (hP.differentiable (by norm_num)) (hQ.differentiable (by norm_num)),
      directional_sub (directional_contDiff (n:=1) hP _).differentiable_one
        (directional_contDiff (n:=1) hQ _).differentiable_one, add_mul]
    exact (abs_sub _ _).trans (add_le_add hH₁ hH₂)
  have hs := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  rw [sq_abs,mul_pow] at hs
  rw [norm_mul,Real.norm_of_nonneg hPos.le,Real.norm_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hs hPos.le).trans_eq (by unfold growth2; ring)

private theorem curvatureEnergy_integrable (basis : OrthonormalBasis ι ℝ E)
    (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hp : MemLp (fun x : E => x) 4 p) {u : ℝ} (hu : 0 < u) :
    Integrable (CurvatureEnergy basis p q u) (volume : Measure E) := by
  obtain ⟨M,hM,hEq⟩ := logDensity_hessian_growth q hu
  have hi := density_growth4_integrable p hp hu
  have hL := (logRelative_contDiff p q hu 2).of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  have hQ := logDensity_contDiff q hu 2
  have hD := (gaussian_density_contDiff_pos p hu).1.continuous
  unfold CurvatureEnergy dot act
  simp_rw [Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  obtain ⟨C,hC,hCi⟩ := (score_window_checked%) p q hu (le_refl u) (basis i) (basis.orthonormal.norm_eq_one i)
  obtain ⟨D,hD',hDj⟩ := (score_window_checked%) p q hu (le_refl u) (basis j) (basis.orthonormal.norm_eq_one j)
  refine (hi.const_mul (2*C*M*D)).mono'
    (((hD.const_mul 2).mul ((continuous_grad basis hL i).mul
      ((continuous_hess basis hQ i j).mul (continuous_grad basis hL j)))).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  have hPos := (gaussian_density_contDiff_pos p hu).2 x
  have hg : 0 ≤ growth1 x := le_trans zero_le_one (le_add_of_nonneg_right (norm_nonneg _))
  have hHi := hEq x (basis i) (basis j) (basis.orthonormal.norm_eq_one i)
      (basis.orthonormal.norm_eq_one j)
  have ha (k : ι) : scoreDifference p q u x (basis k) = gradComponents basis (logRelative p q u) x k := by
    unfold scoreDifference gradComponents logRelative
    rw [directional_sub (logDensity_contDiff p hu 1).differentiable_one
      (logDensity_contDiff q hu 1).differentiable_one]
    rfl
  have h₁ := hCi u ⟨le_rfl,le_rfl⟩ x
  have h₂ := hDj u ⟨le_rfl,le_rfl⟩ x
  rw [ha] at h₁ h₂
  rw [norm_mul,norm_mul,norm_mul,norm_mul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),
    Real.norm_of_nonneg hPos.le]
  simp only [Real.norm_eq_abs]
  have hB := mul_le_mul hHi h₂ (abs_nonneg _) (by unfold growth2; positivity)
  have hCprod := mul_le_mul h₁ hB (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_left hCprod (show 0 ≤ 2*density p u x by positivity)).trans_eq
    (by unfold growth2; ring)

open Lean Elab Term Meta in
local elab "fisher_basis_norm%" : term => do
  let mod := `ColdStartV13.RelativeDeBruijn
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ `squared_sum_directions))

private theorem fisherDensity_integrable (basis : OrthonormalBasis ι ℝ E)
    (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hp : MemLp (fun x : E => x) 4 p) {u : ℝ} (hu : 0 < u) :
    Integrable (fun x => density p u x*squaredScore basis (logRelative p q u) x)
      (volume : Measure E) := by
  unfold squaredScore dot
  simp_rw [Finset.mul_sum,← pow_two]
  refine integrable_finsetSum _ fun i _ => ?_
  obtain ⟨A,hA,ha⟩ := (score_window_checked%) p q hu (le_refl u) (basis i)
    (basis.orthonormal.norm_eq_one i)
  have hCL := (logRelative_contDiff p q hu 1)
  have hCD := (gaussian_density_contDiff_pos p hu).1.continuous
  refine ((density_growth4_integrable p hp hu).const_mul (A^2)).mono'
    (hCD.mul ((continuous_grad basis hCL i).pow 2)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have hS := ha u ⟨le_rfl,le_rfl⟩ x
  have hScore : scoreDifference p q u x (basis i) =
      gradComponents basis (logRelative p q u) x i := by
    unfold scoreDifference gradComponents logRelative
    rw [directional_sub (logDensity_contDiff p hu 1).differentiable_one
      (logDensity_contDiff q hu 1).differentiable_one]
    rfl
  rw [hScore] at hS
  have hPos := (gaussian_density_contDiff_pos p hu).2 x
  have hg : 1 ≤ growth1 x := le_add_of_nonneg_right (norm_nonneg x)
  have hs := pow_le_pow_left₀ (abs_nonneg _) hS 2
  rw [sq_abs,mul_pow] at hs
  have hsg : (growth1 x)^2 ≤ (growth1 x)^4 := pow_le_pow_right₀ hg (by norm_num)
  rw [norm_mul,Real.norm_of_nonneg hPos.le,Real.norm_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left hsg (sq_nonneg A)))
    hPos.le).trans_eq (by ring)

theorem gaussian_relativeFisher_evolution [Nontrivial E] (basis : OrthonormalBasis ι ℝ E)
    (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hp : MemLp (fun x : E => x) 4 p) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (relativeFisher p q)
      (-(∫ x, HessianEnergy basis p q u x)+(∫ x, CurvatureEnergy basis p q u x)) u := by
  let F := fun x => density p u x*squaredScore basis (logRelative p q u) x
  let J := fun x => ∑ i, directionalFisherTangent p q u x (basis i)
  let L := HessianEnergy basis p q u
  let C := CurvatureEnergy basis p q u
  have h := gaussian_relativeFisher_hasDerivAt basis p q hp hu
  have hJi (i : ι) := directionalFisherTangent_integrable p q hp hu (basis i) (basis.orthonormal.norm_eq_one i)
  have hJ : Integrable J (volume : Measure E) := integrable_finsetSum _ fun i _ => hJi i
  have hL : Integrable L (volume : Measure E) := hessianEnergy_integrable basis p q hp hu
  have hC : Integrable C (volume : Measure E) := curvatureEnergy_integrable basis p q hp hu
  have he : J = fun y => Δ F y/2 - L y + C y :=
    funext fun y => directionalFisherTangent_sum_eq basis p q hu y
  have hΔ : Integrable (Δ F) (volume : Measure E) := by
    have hΔ' : Δ F = fun y => 2*(J y+L y-C y) := by rw [he]; funext y; ring
    rw [hΔ']
    exact ((hJ.add hL).sub hC).const_mul 2
  have hF : ContDiff ℝ 2 F :=
    (gaussian_density_contDiff_pos p hu).1.mul (squaredScore_contDiff (n:=2) basis
      (logRelative_contDiff p q hu 3))
  have hFi : Integrable F (volume : Measure E) := fisherDensity_integrable basis p q hp hu
  have hzero := integral_laplacian_eq_zero hF hFi hΔ
  convert h using 1
  rw [← integral_finsetSum _ (fun i _ => hJi i)]
  change -(∫ x, L x)+(∫ x,C x) = ∫ x,J x
  rw [he]
  have IΔ : Integrable (fun y => Δ F y/2) (volume : Measure E) := hΔ.div_const 2
  have IL : Integrable (fun y => Δ F y/2-L y) (volume : Measure E) := IΔ.sub hL
  rw [integral_add IL hC,integral_sub IΔ hL,integral_div,hzero,zero_div,zero_sub]


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hessian_coordinate_eval (basis : OrthonormalBasis ι ℝ E)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) (a : ι → ℝ) :
    dot a (act (hessComponents basis f x) a) =
      fderiv ℝ (fderiv ℝ f) x (∑ i, a i • basis i) (∑ i, a i • basis i) := by
  let H := fderiv ℝ (fderiv ℝ f) x
  have hs (i j : ι) : hessComponents basis f x i j = H (basis j) (basis i) :=
    hess_directional_eq_fderiv hf x (basis i) (basis j)
  simp only [dot,act,hs,Finset.mul_sum]
  change _ = H (∑ i, a i • basis i) (∑ i, a i • basis i)
  simp only [map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem coordinate_norm_sq (basis : OrthonormalBasis ι ℝ E) (a : ι → ℝ) :
    ‖∑ i, a i • basis i‖^2 = dot a a := by
  rw [← basis.sum_sq_inner_right]
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum]
  simp only [real_inner_smul_right]
  rw [Finset.sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq,basis.orthonormal.norm_eq_one,one_pow,mul_one,pow_two]
  · intro j _ hj
    rw [basis.orthonormal.2 (Ne.symm hj),mul_zero]
  · simp

theorem relativeFisher_le_of_curvature [Nontrivial E] (basis : OrthonormalBasis ι ℝ E)
    (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hp : MemLp (fun x : E => x) 4 p) {u c : ℝ} (hu : 0 < u)
    (hcurv : ∀ x v : E, fderiv ℝ (fderiv ℝ (logDensity q u)) x v v ≤ -c*‖v‖^2) :
    ∃ J : ℝ, HasDerivAt (relativeFisher p q) J u ∧
      J ≤ -(2*c)*relativeFisher p q u := by
  let L := HessianEnergy basis p q u
  let C := CurvatureEnergy basis p q u
  let F := fun x => density p u x*squaredScore basis (logRelative p q u) x
  have hd := gaussian_relativeFisher_evolution basis p q hp hu
  have hFi : Integrable F (volume : Measure E) := fisherDensity_integrable basis p q hp hu
  have hC : Integrable C (volume : Measure E) := curvatureEnergy_integrable basis p q hp hu
  have hfEq : (∫ x, F x) = relativeFisher p q u := by
    have hEq : F = fisherDensity (density p u) (density q u) := by
      funext x
      unfold F squaredScore dot gradComponents fisherDensity
      simp_rw [← pow_two]
      rw [(fisher_basis_norm%) basis]
      rfl
    rw [hEq,fisherDensity_integral_eq_heatLaw p q hu]
    rfl
  have hLe : ∀ x, C x ≤ -(2*c)*F x := by
    intro x
    let a := gradComponents basis (logRelative p q u) x
    let H := hessComponents basis (logDensity q u) x
    let v := ∑ i, a i • basis i
    have hi := hessian_coordinate_eval basis (logDensity_contDiff q hu 2) x a
    have hnorm := coordinate_norm_sq basis a
    have h := hcurv x v
    change fderiv ℝ (fderiv ℝ (logDensity q u)) x v v ≤ _ at h
    change dot a (act H a) = fderiv ℝ (fderiv ℝ (logDensity q u)) x v v at hi
    change ‖v‖^2 = dot a a at hnorm
    rw [← hi,hnorm] at h
    change 2*density p u x*dot a (act H a) ≤ -(2*c)*(density p u x*dot a a)
    exact (mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num)
      ((gaussian_density_contDiff_pos p hu).2 x).le)).trans_eq (by ring)
  have hCbound := integral_mono hC (hFi.const_mul (-(2*c))) hLe
  rw [integral_const_mul,hfEq] at hCbound
  refine ⟨_,hd,?_⟩
  have hLp : 0 ≤ ∫ x, L x := integral_nonneg fun x =>
    mul_nonneg ((gaussian_density_contDiff_pos p hu).2 x).le (hsEnergy_nonneg _)
  linarith only [hLp,hCbound]

theorem gaussian_relativeFisher_gibbs_differential [Nontrivial E]
    (basis : OrthonormalBasis ι ℝ E) (p : Measure E) [IsProbabilityMeasure p]
    (hp : MemLp (fun x : E => x) 4 p) {U : E → ℝ} {m L u : ℝ}
    (hm : 0 < m) (hmL : m ≤ L) (hu : 0 < u)
    (hsc : StrongConvexOn Set.univ m U) (hd : Differentiable ℝ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ L*‖x-y‖)
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E)) :
    ∃ J : ℝ, HasDerivAt (relativeFisher p (ColdStartV13.GibbsCurvature.gibbs U)) J u ∧
      J ≤ -(2*m)*relativeFisher p (ColdStartV13.GibbsCurvature.gibbs U) u/(1+m*u) := by
  let q := ColdStartV13.GibbsCurvature.gibbs U
  let : IsProbabilityMeasure q := ColdStartV13.GibbsCurvature.gibbs_probability hi
  obtain ⟨_,hq⟩ := ColdStartV13.HeatReferenceCurvature.heat_hessian_bounds hm hmL hu hsc hd hLip hi
  have hcurv (x v : E) :
      fderiv ℝ (fderiv ℝ (logDensity q u)) x v v ≤ -(m/(1+m*u))*‖v‖^2 := by
    have h := (hq x v).1
    have hNeg : fderiv ℝ (fun y => -Real.log (density q u y)) = -fderiv ℝ (logDensity q u) :=
      funext fun y => fderiv_fun_neg
    change m/(1+m*u)*‖v‖^2 ≤ fderiv ℝ (fderiv ℝ (fun y => -Real.log (density q u y))) x v v at h
    rw [hNeg,fderiv_neg,neg_apply,neg_apply] at h
    linarith
  obtain ⟨J,hJ,hbound⟩ := relativeFisher_le_of_curvature basis p q hp hu hcurv
  refine ⟨J,hJ,hbound.trans_eq ?_⟩
  ring

end
end ColdStartV13.FisherHeatEvolution
