import ColdStartV13.VisitTerminalSameLawMarkQuotient
import ColdStartV13.VisitRetainedLikelihoodBridge
namespace ColdStartV13.VisitTerminalActualSidePrior
open Set MeasureTheory ProbabilityTheory Real ContinuousLinearMap
open ColdStartV13.VisitPositiveNormalizedFibre ColdStartV13.VisitFiniteGaussianProjection
open ColdStartV13.RelativeDeBruijn ColdStartV13.RetainedWarmLikelihood
open scoped ENNReal ProbabilityTheory
noncomputable section
set_option maxHeartbeats 800000
variable {X V:Type*}[NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X]
 [MeasurableSpace X][BorelSpace X][NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V]
 [MeasurableSpace V][BorelSpace V]

/-- Source prior for an actual fixed-N stratum. Disintegrate its genuine
Haar bank and map the resulting nuisance law by the original impulse row.
The selected version is pinned at every retained Y, not just a.e. -/
theorem actual (ρ:Measure (X×V))[IsProbabilityMeasure ρ]
    (p:X×V→ℝ)(hρ:ρ=densityLaw ((volume:Measure X).prod (volume:Measure V)) p)
    (ht:TameRatio p 1)(C:X×V→L[ℝ]X):
    let q:=ENNReal.ofReal ∘ p
    let τ:=fibre (volume:Measure V) q
    let κ:=((Kernel.id (α:=X)).prod τ).map C
    let m:=fun x:X=>∫k:V,p (x,k)
    IsMarkovKernel τ ∧ IsMarkovKernel κ ∧
    ρ=ρ.fst ⊗ₘ τ ∧ ρ.fst=densityLaw volume m ∧
    (∀x, κ x=(densityLaw volume (fun k:V=>p (x,k)/m x)).map (fun k=>C (x,k))):=by
  intro q τ κ m
  have hp(z:X×V):0<p z:=by
    obtain ⟨_,_,L,_,b,_,_,hL,_,_,_,_,hLo,_⟩:=ht
    exact lt_of_lt_of_le (by positivity) (hLo z)
  have hq:Measurable q:=ht.1.continuous.measurable.ennreal_ofReal
  have hm(x:X):mass volume q x=ENNReal.ofReal (m x):=
    (ofReal_integral_eq_lintegral_ofReal (VisitTerminalFixedSideKernel.slice p ht x).1
      (ae_of_all _ (fun k=>(hp (x,k)).le))).symm
  have hpM(x:X):0<m x:=(VisitTerminalFixedSideKernel.slice p ht x).2
  have h0(x:X):mass volume q x≠0:=by rw [hm];exact (ENNReal.ofReal_pos.mpr (hpM x)).ne'
  have hFin(x:X):mass volume q x≠∞:=by rw [hm];exact ENNReal.ofReal_ne_top
  have tMark:IsMarkovKernel τ:=fibre_markov _ _ hq h0 hFin
  let := tMark
  have kMark:IsMarkovKernel κ:=Kernel.IsMarkovKernel.map _ C.continuous.measurable
  have dEq:densityLaw (volume:Measure X) m=(volume:Measure X).withDensity (mass (volume:Measure V) q):=by
    unfold densityLaw
    congr 1
    funext x
    exact (hm x).symm
  have hc:ρ=densityLaw (volume:Measure X) m ⊗ₘ τ:=by
    rw [hρ,dEq]
    exact disintegration_identity _ _ q hq h0 hFin
  have hfst:ρ.fst=densityLaw (volume:Measure X) m:=by
    let : SFinite (densityLaw (volume:Measure X) m):=by unfold densityLaw;infer_instance
    rw [hc,Measure.fst_compProd]
  refine ⟨tMark,kMark,by rw [←hfst] at hc;exact hc,hfst,?_⟩
  intro x
  have hτ:τ x=densityLaw volume (fun k:V=>p (x,k)/m x):=by
    rw [show τ x=_ from fibre_apply _ q hq x,hm]
    unfold densityLaw
    congr 1
    funext k
    change (ENNReal.ofReal (m x))⁻¹*ENNReal.ofReal (p (x,k))=ENNReal.ofReal (p (x,k)/m x)
    rw [←ENNReal.ofReal_inv_of_pos (hpM x),←ENNReal.ofReal_mul (inv_nonneg.mpr (hpM x).le),div_eq_mul_inv,mul_comm]
  dsimp only [κ]
  rw [Kernel.map_apply _ C.continuous.measurable,Kernel.prod_apply,show (Kernel.id (α:=X)) x=Measure.dirac x by rfl,
    Measure.dirac_prod,Measure.map_map C.continuous.measurable measurable_prodMk_left,hτ]
  rfl
end
end ColdStartV13.VisitTerminalActualSidePrior
#print axioms ColdStartV13.VisitTerminalActualSidePrior.actual
namespace ColdStartV13.VisitTerminalWindowLogMatch
open Set Real MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.HeatEquation ColdStartV13.RelativeDeBruijn
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.VisitRetainedLikelihoodBridge
open ColdStartV13.VisitTerminalObservedImpulseEnvelope ColdStartV13.VisitComplementDensity
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 700000
variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
local notation "X" => ColdStartV13.GaussianSobolev.V I

/-- The actual retained log density is the log of the same Gaussian-shear
marginal plus the reference potential and a gain-only constant. The shape
of the conditional prior is explicit and no version of the score is presumed. -/
theorem actual (p:X×V→ℝ)(hp:Continuous p)(hp0:∀z,0<p z)
    (hi:∀x,Integrable (fun k:V=>p (x,k)) volume)
    (J:X→ℝ)(C:X×V→L[ℝ]X) (κ:Kernel X X)
    (hκ:∀x,κ x=(densityLaw volume (fun k:V=>p (x,k)/(∫u:V,p (x,u)))).map (fun k=>C (x,k)))
    {s:ℝ}(hs:s^2<1):
    let σ:=√(1-s^2)
    let hsσ:σ≠0:=(sqrt_pos.mpr (sub_pos.mpr hs)).ne'
    let T:=shear (s • C) σ hsσ
    let f:=fun o:X×X=>∫k:V,pairDensity p (T.symm (o,k))
    let A:=fun x=>J x+log (∫k:V,p (x,k))
    ∀x o, relativeJointLog κ A s x o =
      log (f (x,o))+J x+‖o‖^2/2+log (prefactor X (1-s^2)/(prefactor X 1)^2) := by
  intro σ hsσ T f A x o
  let w:=1-s^2
  let m:=∫k:V,p (x,k)
  let h:=fun k:V=>weight w o (s • C (x,k))
  let q:=fun k:V=>p (x,k)*h k
  let Z:=∫k:V,q k
  have hw:0<w:=sub_pos.mpr hs
  have hσ:0<σ:=sqrt_pos.mpr hw
  have hs2:σ^2=w:=sq_sqrt hw.le
  have hm:0<m:=integral_pos_of_integrable_nonneg_nonzero (x:=(0:V))
    (hp.comp (continuous_const.prodMk continuous_id)) (hi x) (fun k=>(hp0 _).le) (hp0 _).ne'
  have hh:Continuous h:=by unfold h weight;fun_prop
  have hb(k:V):h k≤1:=by
    dsimp [h,weight]
    apply exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hq:Continuous q:=(hp.comp (continuous_const.prodMk continuous_id)).mul hh
  have hiq:Integrable q volume:=(hi x).mono' hq.aestronglyMeasurable (ae_of_all _ (fun k=>by
    have hpos:0≤q k:=mul_nonneg (hp0 _).le (exp_nonneg _)
    rw [Real.norm_of_nonneg hpos]
    exact mul_le_of_le_one_right (hp0 _).le (hb k)))
  have hz:0<Z:=integral_pos_of_integrable_nonneg_nonzero (x:=(0:V)) hq hiq
    (fun k=>mul_nonneg (hp0 _).le (exp_nonneg _)) (mul_pos (hp0 _) (exp_pos _)).ne'
  have hP:0<prefactor X w:=by unfold prefactor;positivity
  have h1:0<prefactor X 1:=by unfold prefactor;positivity
  have hv:Continuous (fun z:X=>weight w o z):=by unfold weight;fun_prop
  have rn:normalizer (scaledPrior (κ x) s) w o=Z/m:=by
    unfold normalizer scaledPrior
    rw [hκ,Measure.map_map (by fun_prop : Measurable (fun a:X=>s • a)) (by fun_prop)]
    change (∫y:X,weight w o y ∂(densityLaw volume (fun k:V=>p (x,k)/m)).map (fun k:V=>s • C (x,k)))=Z/m
    rw [integral_map_of_stronglyMeasurable (by fun_prop : Measurable (fun k:V=>s • C (x,k))) hv.stronglyMeasurable]
    let q₀:=fun k:V=>ENNReal.ofReal (p (x,k)/m)
    change (∫k:V,h k ∂(volume:Measure V).withDensity q₀)=Z/m
    have hq₀:Measurable q₀:=((hp.measurable.comp
      ((measurable_const.prodMk measurable_id) : Measurable (fun k:V=>(x,k)))).div_const m).ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul (μ:=(volume:Measure V)) hq₀
      (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top)) h]
    rw [show Z/m=(∫k:V,q k)*m⁻¹ by exact div_eq_mul_inv _ _,←integral_mul_const]
    apply integral_congr_ae
    refine ae_of_all _ (fun k=>?_ )
    change (ENNReal.ofReal (p (x,k)/m)).toReal • h k=q k*m⁻¹
    rw [ENNReal.toReal_ofReal (div_nonneg (hp0 (x,k)).le hm.le)]
    change (p (x,k)/m)*h k=q k*m⁻¹
    dsimp [q]
    ring
  have hf:f (x,o)=prefactor X 1*Z:=by
    rw [←integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ (fun k=>?_ )
    change p (x,k)*VisitComplementDensity.stdDensity (σ⁻¹ • (o-s • C (x,k)))=
      prefactor X 1*(p (x,k)*weight w o (s • C (x,k)))
    have he:‖σ⁻¹ • (o-s • C (x,k))‖^2/2=‖s • C (x,k)-o‖^2/(2*w):=by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hσ.le),mul_pow,inv_pow,hs2,norm_sub_rev]
      field_simp [hw.ne']
    simp only [VisitComplementDensity.stdDensity,weight,prefactor,mul_one,neg_div,he]
    ring
  change J x+log m+(log (prefactor X w*normalizer (scaledPrior (κ x) s) w o)-log (prefactor X 1)+‖o‖^2/2)=_
  rw [rn,hf,log_mul hP.ne' (div_pos hz hm).ne',log_div hz.ne' hm.ne',
    log_mul h1.ne' hz.ne',log_div hP.ne' (pow_pos h1 2).ne',log_pow]
  ring
end
end ColdStartV13.VisitTerminalWindowLogMatch
#print axioms ColdStartV13.VisitTerminalWindowLogMatch.actual
