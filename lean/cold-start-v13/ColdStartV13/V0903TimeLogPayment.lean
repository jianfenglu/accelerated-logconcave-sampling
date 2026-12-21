import ColdStartV13.V0903TimeLogRead
import ColdStartV13.VisitTerminalBetaGaussianDominatedPolynomialL2
import ColdStartV13.VisitTerminalBetaEntropyAbsoluteDomain
import ColdStartV13.VisitTerminalBetaTameLogGradient

namespace ColdStartV13.V0903TimeLogPayment
open MeasureTheory Real
open VisitFiniteGaussianProjection (TameRatio)
open VisitTerminalBetaGaussianMassMeasure (HasGaussianMass)
open RelativeDeBruijn (densityLaw logRatio)
noncomputable section
variable {E Z:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]

/-- Square integrability of a single current on its original tape suffices
to test the signed entropy tangent against the true relative score.
All logarithm and score payments use the *observed* density with its
actual Gaussian envelopes; in particular no integrability is postulated
for a product of an arbitrary version of a conditional expectation. -/
theorem actual (m:Measure E) (gm:HasGaussianMass m) (P:Measure Z) (T W:Z→E) (mT:Measurable T)
    (mW:Measurable W) (lW:MemLp W 2 P) (p g j:E→ℝ) (cp:Continuous p) (cj:Continuous j)
    (hLaw:P.map T=densityLaw m p) (hg:TameRatio g 1) (cg:ContDiff ℝ 2 (log ∘ g))
    (cL:ContDiff ℝ 2 (log ∘ p))
    {C:ℝ} (hC:0≤C) (r:ℕ) (score:∀x,‖fderiv ℝ (log ∘ p) x‖≤C*(1+‖x‖)^r)
    {l u a b H:ℝ} (hl:0<l) (hu:0<u) (ha:0<a) (hb:0<b) (hH:0≤H)
    (env:∀x,l*exp (-b*‖x‖^2)≤p x ∧ p x≤u*exp (-a*‖x‖^2) ∧ ‖j x‖≤H*exp (-a*‖x‖^2))
    (weak:∀φ:E→ℝ,ContDiff ℝ 2 φ→HasCompactSupport φ→
      (∫x,φ x*j x ∂m)=(∫z,fderiv ℝ φ (T z) (W z) ∂P)) :
    (∫x,j x*logRatio p g x ∂m)=(∫z,fderiv ℝ (logRatio p g) (T z) (W z) ∂P) := by
  obtain ⟨pg,_,K,k,gscore⟩ := VisitTerminalBetaTameLogGradient.actual _ hg
  obtain ⟨cg₀,U,L,A,B,_,pU,pL,pA,pB,_,gu,gl,_⟩ := hg
  let R := logRatio p g
  have cR : ContDiff ℝ 2 R := cL.sub cg
  have pp (x:E) : 0<p x := (mul_pos hl (exp_pos _)).trans_le (env x).1
  have mb (F:E→ℝ) (mf:Measurable F) (n:ℕ) (v:ℝ) (hv:0≤v) (bd:∀x,‖F x‖≤v*(1+‖x‖)^n) :
      MemLp (fun z=>F (T z)) 2 P := by
    have H := VisitTerminalBetaGaussianDominatedPolynomialL2.actual m gm p cp.measurable
      (fun x=>(pp x).le) hu ha (fun x=>(env x).2.1) F n hv mf.aestronglyMeasurable mf.aestronglyMeasurable bd
    rw [←hLaw] at H
    exact H.comp_of_map mT.aemeasurable
  let c := |log l|+|log u|+|log L|+|log U|
  let t := b+a+B+A
  have hc:0≤c := by dsimp [c];positivity
  have hT:0≤t := by dsimp [t];positivity
  have log2 := mb R cR.continuous.measurable 2 (c+t) (add_nonneg hc hT) (by
    intro x
    have d := VisitTerminalBetaLogEnvelope.ratio hl hu pL pU hb.le ha.le pB.le pA.le
      (pp x) (pg x) (env x).1 (env x).2.1 (gl x) (gu x)
    change |log (p x)-log (g x)|≤c+t*‖x‖^2 at d
    rw [Real.norm_eq_abs]
    apply d.trans
    nlinarith only [norm_nonneg x,hc,hT,mul_nonneg hc (sq_nonneg ‖x‖),mul_nonneg hc (norm_nonneg x),
      mul_nonneg hT (norm_nonneg x)])
  have s2 := mb (fun x=>‖fderiv ℝ R x‖) (cR.continuous_fderiv (by norm_num)).norm.measurable
    (r+1) (C+K) (add_nonneg hC k) (by
      intro x
      rw [norm_of_nonneg (norm_nonneg _)]
      have du := (((cL.differentiable (by norm_num) x).hasFDerivAt).sub
        ((cg.differentiable (by norm_num) x).hasFDerivAt)).fderiv
      change fderiv ℝ R x=_ at du
      rw [du]
      have one : 1≤1+‖x‖ := by simp
      have d := (norm_sub_le _ _).trans (add_le_add (score x) (gscore x))
      refine d.trans ?_
      rw [add_mul]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (by omega : r≤r+1)) hC
      · exact mul_le_mul_of_nonneg_left (by simpa only [pow_one] using pow_le_pow_right₀ one (by omega : 1≤r+1)) k)
  obtain ⟨_,_,_,D,hD,dD⟩ := VisitTerminalBetaEntropyAbsoluteDomain.actual m gm (fun _=>p) (fun _=>j) g Set.univ
    (fun _ _=>cp) cg₀.continuous hl hu hH ha hb pL pU pA pB (fun _ _=>env) (fun x=>⟨gl x,gu x⟩)
  have hLj : Integrable (fun x=>R x*j x) m := hD.mono' ((cR.continuous.mul cj).aestronglyMeasurable)
    (ae_of_all _ fun x=>by simpa only [R,mul_comm] using dD x 0 (Set.mem_univ _))
  have hLW : Integrable (fun z=>‖R (T z)‖*‖W z‖) P := log2.norm.integrable_mul lW.norm
  have hF : Integrable (fun z=>fderiv ℝ R (T z) (W z)) P := by
    have hA : Continuous (fun z:(E→L[ℝ]ℝ)×E=>z.1 z.2) := continuous_fst.clm_apply continuous_snd
    exact (s2.integrable_mul lW.norm).mono'
      (hA.measurable.comp ((((cR.continuous_fderiv (by norm_num)).measurable.comp mT).prodMk mW))).aestronglyMeasurable
      (ae_of_all _ fun z=>(fderiv ℝ R (T z)).le_opNorm _)
  simpa only [R,mul_comm] using (V0903TimeLogRead.actual m P T W mT mW j R cj.measurable cR weak hLj hF hLW)
end
end ColdStartV13.V0903TimeLogPayment
#assert_standard_axioms ColdStartV13.V0903TimeLogPayment.actual
