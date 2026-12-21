import ColdStartV13.VisitTerminalBetaGaussianDominatedPolynomialL2
import ColdStartV13.StandardAxiomAudit
namespace ColdStartV13.V0903TimeRoughMoment
open MeasureTheory Real Filter Set
open RelativeDeBruijn (densityLaw)
open VisitTerminalBetaGaussianMassMeasure (HasGaussianMass)
open scoped Topology
noncomputable section
variable {X:Type*}[NormedAddCommGroup X][MeasurableSpace X][OpensMeasurableSpace X]

private theorem single (m:Measure X)(g:HasGaussianMass m)(f:X→ℝ)(mf:Measurable f)(pf:∀x,0≤f x)
    {U a:ℝ}(u:0<U)(pa:0<a)(bound:∀x,f x≤U*exp (-a*‖x‖^2))
    {K:ℝ}(_hp:0<K)(pay:∀r:ℝ,0≤r→(1+r)^2*exp (-a*r^2)≤K*exp (-(a/2)*r^2)):
    (∫x,‖x‖^2 ∂densityLaw m f)≤∫x,U*K*exp (-(a/2)*‖x‖^2) ∂m := by
  unfold densityLaw
  rw [integral_withDensity_eq_integral_toReal_smul mf.ennreal_ofReal (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  let H:=fun x:X=>U*K*exp (-(a/2)*‖x‖^2)
  have ih:Integrable H m:=(g (a/2) (by positivity)).const_mul _
  have est(x:X):f x*‖x‖^2≤H x:=by
    calc
      _≤(U*exp (-a*‖x‖^2))*(1+‖x‖)^2:=
        mul_le_mul (bound x) (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2) (sq_nonneg _) (by positivity)
      _=U*((1+‖x‖)^2*exp (-a*‖x‖^2)):=by ring
      _≤H x:=(mul_le_mul_of_nonneg_left (pay _ (norm_nonneg _)) u.le).trans_eq (by dsimp only [H];ring)
  have int:Integrable (fun x=>f x*‖x‖^2) m:=ih.mono' (mf.mul (measurable_norm.pow_const 2)).aestronglyMeasurable
    (ae_of_all _ fun x=>by rw [norm_of_nonneg (mul_nonneg (pf x) (sq_nonneg _))];exact est x)
  simpa only [ENNReal.toReal_ofReal (pf _),smul_eq_mul,H] using integral_mono int ih est

/-- Uniform second moment for the old full array on the closed clock
interval solely from the genuine local Gaussian envelopes. The bound is
only for Fubini, so it need not be represented by a manuscript budget. -/
theorem actual (m:Measure X)(g:HasGaussianMass m)(μ:ℝ→Measure X)(f:ℝ→X→ℝ)
    {a b:ℝ}(source:∀s∈Icc a b,∃U>0,∃r>0,∀ᶠt in 𝓝 s,μ t=densityLaw m (f t) ∧ Measurable (f t) ∧
      ∀x,0≤f t x ∧ f t x≤U*exp (-r*‖x‖^2)):
    ∃B:ℝ,0≤B ∧ ∀t∈Icc a b,(∫x,‖x‖^2 ∂μ t)≤B := by
  classical
  let I:=Icc a b
  let J:=fun t=>∫x,‖x‖^2 ∂μ t
  have localBound(s:I):∃M:ℝ,0≤M ∧ ∀ᶠt in 𝓝 s.val,J t≤M:=by
    obtain ⟨U,pu,r,pr,near⟩:=source s s.property
    obtain ⟨K,pk,pay⟩:=SourceGaussianTails.polynomial_absorbed_in_gaussian pr 2
    refine ⟨∫x:X,U*K*exp (-(r/2)*‖x‖^2) ∂m,integral_nonneg (fun _=>by positivity),?_⟩
    filter_upwards [near] with t ht
    dsimp only [J]
    rw [ht.1]
    exact single m g (f t) ht.2.1 (fun x=>(ht.2.2 x).1) pu pr (fun x=>(ht.2.2 x).2) pk pay
  choose C pC bd using localBound
  let U:=fun s:I=>{t:ℝ|J t≤C s}
  obtain ⟨l,cover⟩:=isCompact_Icc.elim_nhds_subcover' (fun r hr=>U ⟨r,hr⟩) (fun r hr=>bd ⟨r,hr⟩)
  refine ⟨∑r∈l,C r,Finset.sum_nonneg (fun r _=>pC r),?_⟩
  intro t ht
  obtain ⟨s,hs,ts⟩:=mem_iUnion₂.mp (cover ht)
  exact ts.trans (Finset.single_le_sum (fun r _=>pC r) hs)
end
end ColdStartV13.V0903TimeRoughMoment
#assert_standard_axioms ColdStartV13.V0903TimeRoughMoment.actual
