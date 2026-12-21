import ColdStartV13.V0903TimeRoughNative
import ColdStartV13.V0903TimeRoughMoment
import ColdStartV13.V0903TimeBorelPhysical
import ColdStartV13.V0903ActualLengthDensity
import ColdStartV13.VisitPrecisionAverage

namespace ColdStartV13.V0903TimeUniformNormal
open Real MeasureTheory ProbabilityTheory ContinuousLinearMap Set Filter
open VisitArrayConditioning (Space)
open VisitNativeAncestralDensity (State vol)
open VisitTerminalRankLift (gain)
open V0903TimePhysicalKL (fullRead activeMap)
open V0903TimeScoreCoordinates (Domain mark gaussian)
open VisitComplementDensity (pairDensity stdDensity_contDiff stdDensity_pos)
open VisitPrecisionAverage (endPoint)
open VisitLengthDensity (lo hi)
open RelativeDeBruijn (densityLaw logRatio)
open scoped Topology
noncomputable section
variable {m d:ℕ}
local notation "X" => Space d
local notation "S" => State d (m+1)
local notation "Z" => (S×X)×X
local notation "Full" => (X×X)×X

theorem scalar {p:ℝ}(hp:10≤p):
    let β:=gain p
    let σ:=sqrt (1-β^2)
    0<β ∧ (1/2:ℝ)≤β ∧ β^2<1 ∧ (σ-σ⁻¹)^2≤1+p := by
  intro β σ
  have h:0<p:=by linarith
  have pos:0<β:=sqrt_pos.mpr (div_pos h (by linarith))
  have sq:β^2=p/(1+p):=sq_sqrt (div_nonneg h.le (by linarith))
  have sq1:β^2<1:=sq ▸ (div_lt_one (by linarith : 0<1+p)).2 (by linarith)
  have low:(1/4:ℝ)≤β^2:=by rw [sq];exact (le_div_iff₀ (by linarith)).2 (by linarith)
  have s0:0<σ:=sqrt_pos.mpr (by linarith)
  have s2:σ^2=1-β^2:=sq_sqrt (by linarith)
  have unit:σ^2*(1+p)=1:=by rw [s2,sq];field_simp [show 1+p≠0 by linarith];ring
  have inv:σ⁻¹^2=1+p:=by apply (mul_left_cancel₀ (pow_ne_zero 2 s0.ne')); rw [unit,←mul_pow,mul_inv_cancel₀ s0.ne',one_pow]
  have mul:σ*σ⁻¹=1:=mul_inv_cancel₀ s0.ne'
  refine ⟨pos,by nlinarith [sq_nonneg (β-(1/2:ℝ))],sq1,?_⟩
  rw [←inv];nlinarith [sq_nonneg β]

/-- One rough finite number bounds the full normal-score squares on the
closed length and precision windows. The proof intentionally uses the
original Gaussian envelopes and the actual source's explicit last-noise
score. This number is only a Fubini witness and is never billed. -/
theorem actual (L:ℝ)(μ:ℝ→Measure S)(f:ℝ→S→ℝ)(η:ℝ→Fin m→ℝ)(cη:Continuous η)(i:Fin m)
    (source:∀s∈Icc lo hi,∃B>0,∃r>0,∀ᶠt in 𝓝 s,μ t=densityLaw (vol d (m+1)) (f t) ∧ Measurable (f t) ∧
      ∀x,0≤f t x ∧ f t x≤B*exp (-r*‖x‖^2)):
    ∃B:ℝ,0≤B ∧ ∀s∈Icc lo hi,∀p∈Ioc (10:ℝ) (endPoint L),
    ∀{Y:Type}[NormedAddCommGroup Y][NormedSpace ℝ Y][FiniteDimensional ℝ Y][MeasurableSpace Y][BorelSpace Y]
      (ν:Measure (Y×X))[ν.IsAddHaarMeasure](D:Full→L[ℝ](Y×X)),(∀z,(D z).2=z.2) → (∀v,D ((0,0),v)=(0,v)) →
    ∀(a:Y→ℝ)(F:Y×X→ℝ),ContDiff ℝ 2 a → (∀x,0<a x) →
    let β:=gain p
    let γ:=stdGaussian X
    let P:=((μ s).prod γ).prod γ
    let T:=D.comp (fullRead (d:=d) (η s) i β)
    let g:=pairDensity (E:=X) a
    IsProbabilityMeasure (μ s) → μ s=densityLaw (vol d (m+1)) (f s) → ContDiff ℝ 2 (f s) → (∀x,0<f s x) →
    MemLp (_root_.id:S→S) 2 (μ s) → P.map T=densityLaw ν F → Domain («X»:=X) ν F g →
    (∫z,‖mark (logRatio F g) (inr ℝ Y X) (T z)‖^2 ∂P)≤B := by
  have gm:VisitTerminalBetaGaussianMassMeasure.HasGaussianMass (vol d (m+1)):=
    VisitTerminalBetaGaussianMassMeasure.prod _ _ VisitTerminalBetaGaussianMassMeasure.haar VisitTerminalBetaGaussianMassMeasure.haar
  obtain ⟨M,pm,cap⟩:=V0903TimeRoughMoment.actual (vol d (m+1)) gm μ f source
  obtain ⟨N,nb⟩:=isCompact_Icc.exists_bound_of_continuousOn ((V0903TimeBorelPhysical.reads (d:=d) η cη i).1.continuousOn:
    ContinuousOn (fun t=>activeMap (d:=d) (η t)) (Icc lo hi))
  let G:=∫x:X,‖x‖^2 ∂stdGaussian X
  have pG:0≤G:=integral_nonneg (fun _=>sq_nonneg _)
  refine ⟨2*(max 0 N)^2*M+2*(max 0 (1+endPoint L))*G,by positivity,?_⟩
  intro s hs p hp Y _ _ _ _ _ ν _ D ho col a F ca pa β γ P T g pr lf cf pf im law dom
  let :IsProbabilityMeasure (μ s):=pr
  obtain ⟨_,_,small,var⟩:=scalar hp.1.le
  have cg:ContDiff ℝ 2 g:=(ca.comp contDiff_fst).mul (stdDensity_contDiff.comp contDiff_snd)
  have h:=V0903TimeRoughNative.actual (μ s) (f s) lf cf pf im (η s) i small D
    (snd ℝ Y X) (inr ℝ Y X) ho col ν F g cg
    (fun y=>mul_pos (pa _) (stdDensity_pos _)) dom (fun y v=>gaussian a (ca.differentiable (by norm_num)) pa y v) law
  apply h.2.trans
  have u:‖activeMap (d:=d) (η s)‖≤max 0 N:=(nb s hs).trans (le_max_right _ _)
  have A:0≤∫x:S,‖x‖^2 ∂μ s:=integral_nonneg (fun _=>sq_nonneg _)
  exact add_le_add (mul_le_mul (calc
    2*β^2*‖activeMap (d:=d) (η s)‖^2≤(2*1)*‖activeMap (d:=d) (η s)‖^2:=by gcongr
    _≤2*(max 0 N)^2:=by rw [mul_one];gcongr) (cap s hs) A (by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (var.trans ((show 1+p≤1+endPoint L by linarith only [hp.2]).trans (le_max_right _ _))) (by norm_num)) pG)
end
end ColdStartV13.V0903TimeUniformNormal
#assert_standard_axioms ColdStartV13.V0903TimeUniformNormal.actual
