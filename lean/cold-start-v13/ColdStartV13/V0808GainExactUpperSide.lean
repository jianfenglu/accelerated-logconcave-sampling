import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainUpperScalarSpare
import ColdStartV13.V0808GainConditionalHaar
import ColdStartV13.VisitRetainedLikelihoodBridge
import ColdStartV13.V0808GainNativeCanonicalSplit

/-! The original conditional likelihood and the old projected
momentum on the same physical fixed side. The retained prior and
upper observed law are the genuine native ones. Only first-order
log calculus is used. -/

/-! Almost-everywhere uniqueness on the actual retained side upgrades
to the entire spare-erased subspace, not the whole ambient array. This
avoids any uncountable intersection of precision-dependent null sets. -/
namespace ColdStartV13.V0808GainExactUpperSide.Support
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.V0808GainConditionalHaar.SideReference ColdStartV13.V0808GainConditionalHaar.SideFibres
open ColdStartV13.V0808GainPhysicalSplitHaar ColdStartV13.V0808GainPhysicalSplitMass
open ColdStartV13.VisitNativeTraceRead ColdStartV13.V0808GainPhysicalSplitMap
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitComplementDensity ColdStartV13.RelativeDeBruijn
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.V0808GainSameLawFibre (mass mass_measurable)
noncomputable section
variable {d n : ℕ}

theorem actual (j : Fin n) (f : State d n→ℝ) (hF : Measurable f)
    (hpos : ∀z,0<f z) (ν : Measure (State d n))
    (hν : ν=(retainedBase j).withDensity (mass volume (spareDensity j f)))
    (g h : ArraySpace n d→ℝ) (hg : Continuous g) (hh : Continuous h)
    (he : ∀ᵐ a ∂(retainedSwap ν).fst, g a=h a) :
    ∀ a,readBlock j a=0→g a=h a := by
  let V := (volume : Measure (Space d))
  let m := mass V (spareDensity j f)
  have hM : Measurable m := mass_measurable V _ (spareDensity_measurable j f hF)
  have hm (z : State d n) : m z≠0 := by
    have hS : Measurable (fun w : Space d=>spareDensity j f (z,w)) :=
      (spareDensity_measurable j f hF).comp measurable_prodMk_left
    intro hz
    have hzero := (lintegral_eq_zero_iff (μ:=V) hS).1 hz
    obtain ⟨w,hw⟩ := hzero.exists
    exact (ENNReal.ofReal_pos.mpr (div_pos (hpos _) (sideScale_pos z))).ne' hw
  have hswap : (retainedSwap ν).fst=ν.map Prod.snd := by
    unfold retainedSwap Measure.fst
    rw [Measure.map_map measurable_fst MeasurableEquiv.prodComm.measurable]
    rfl
  have he' : ∀ᵐ y : State d n ∂ν,g y.2=h y.2 := by
    rw [hswap] at he
    exact (ae_map_iff measurable_snd.aemeasurable (measurableSet_eq_fun hg.measurable hh.measurable)).1 he
  have hu : ∀ᵐ y : State d n ∂retainedBase j,g y.2=h y.2 := by
    rw [hν] at he'
    have hA := (ae_withDensity_iff hM).1 he'
    exact hA.mono (fun y hy=>hy (hm y))
  rw [V0808GainConditionalHaar.PositionMarginal.retained_eq j] at hu
  have hside : ∀ᵐ a ∂baseSide j,g a=h a := (Measure.ae_ae_of_ae_prod hu).exists.choose_spec
  let J := lift (d:=d) (basis j)
  let U := remainder J
  let Γ := stdGaussian (ArraySpace n d)
  let : Γ.IsOpenPosMeasure := by
    change (stdGaussian (ArraySpace n d)).IsOpenPosMeasure
    rw [stdGaussian_eq_densityLaw]
    unfold densityLaw
    have hγ : ∀ᵐ u : ArraySpace n d ∂volume, ENNReal.ofReal (stdDensity u)≠0 :=
      ae_of_all _ (fun u=>(ENNReal.ofReal_pos.2 (stdDensity_pos u)).ne')
    exact (withDensity_absolutelyContinuous' stdDensity_contDiff.continuous.measurable.ennreal_ofReal.aemeasurable hγ).isOpenPosMeasure
  change ∀ᵐ a ∂Γ.map U,g a=h a at hside
  have hp : ∀ᵐ a ∂Γ,g (U a)=h (U a) :=
    (ae_map_iff U.continuous.measurable.aemeasurable (measurableSet_eq_fun hg.measurable hh.measurable)).1 hside
  have hEq : g ∘ U=h ∘ U :=
    Measure.eq_of_ae_eq (μ:=Γ) hp (hg.comp U.continuous) (hh.comp U.continuous)
  intro a ha
  have hU : U a=a := by
    change a-J (J.adjoint a)=a
    have hJa : J.adjoint a=0 := by
      rw [←read_adj] at ha
      exact ha
    rw [hJa,map_zero,sub_zero]
  simpa only [Function.comp_apply,hU] using congrFun hEq a

end
end ColdStartV13.V0808GainExactUpperSide.Support


/-! Continuity in the genuinely retained array of the finite side
normalizer and its heat numerator. A Gaussian scalar in the parameter
is factored out before dominated integration, so the argument is global. -/
namespace ColdStartV13.V0808GainExactUpperSide.ContinuousMass
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.V0808GainConditionalHaar.SideReference ColdStartV13.V0808GainConditionalHaar.SideConvolution
open ColdStartV13.V0808GainConditionalHaar.NativeConditional ColdStartV13.V0808GainConditionalHaar.RowMass
open ColdStartV13.V0808GainPhysicalSplitMass ColdStartV13.V0808GainSameLawFibreScale
open ColdStartV13.V0808GainConditionalHaar.SideReferenceExact (atom_norm_sq)
open ColdStartV13.V0808GainPhysicalSplitMap ColdStartV13.VisitNativeTraceRead
open ColdStartV13.HeatEquation (weight)
noncomputable section
variable {d n : ℕ}

theorem bound (j : Fin n) (a : ArraySpace n d) (z : Space d×Space d) :
    ‖z.1‖^2+‖z.2‖^2≤3*‖rejoin j (a,z)‖^2+2*‖a‖^2 := by
  let y := rejoin j (a,z)
  have hp : y.1=z.1 := by
    change z.1+0=z.1
    exact add_zero _
  have h₁ : ‖z.1‖≤‖y‖ := hp ▸ norm_fst_le y
  have he : y.2-a=(atom j z.2).2 := by
    change a+(atom j z.2).2-a=_
    abel
  have hn : ‖(atom j z.2).2‖=‖z.2‖ := by
    nlinarith [atom_norm_sq j z.2,norm_nonneg (atom j z.2).2,norm_nonneg z.2]
  have h₂ : ‖z.2‖≤‖y‖+‖a‖ := by
    have hy := norm_sub_le y.2 a
    rw [he,hn] at hy
    exact hy.trans (add_le_add (norm_snd_le y) le_rfl)
  have h₁' := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  have h₂' := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
  change ‖z.1‖^2+‖z.2‖^2≤3*‖y‖^2+2*‖a‖^2
  nlinarith [sq_nonneg (‖y‖-‖a‖)]

theorem scaled (j : Fin n) (f : State d n→ℝ)
    {C b : ℝ} (hC : 0≤C) (hb : 0≤b) (hf : ∀y,f y≤C*Real.exp (-b*‖y‖^2))
    (a : ArraySpace n d) (z : Space d×Space d) :
    Real.exp (-(b/2)*‖a‖^2)*f (rejoin j (a,z))≤
      C*(Real.exp (-(b/4)*‖z.1‖^2)*Real.exp (-(b/4)*‖z.2‖^2)) := by
  refine (mul_le_mul_of_nonneg_left (hf _) (Real.exp_nonneg _)).trans ?_
  rw [mul_comm (Real.exp (-(b/2)*‖a‖^2)),mul_assoc,←Real.exp_add,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
  nlinarith [mul_le_mul_of_nonneg_left (bound j a z) hb,
    mul_nonneg hb (sq_nonneg ‖rejoin j (a,z)‖)]

private theorem continuous_integral {E F : Type*} [TopologicalSpace E] [FirstCountableTopology E] [TopologicalSpace F]
    [MeasurableSpace F] [BorelSpace F] (μ : Measure F) (K : E×F→ℝ) (hK : Continuous K)
    (bound : F→ℝ) (hBound : Integrable bound μ) (h : ∀x y,‖K (x,y)‖≤bound y) :
    Continuous (fun x : E=>∫y,K (x,y) ∂μ) := by
  have hM (x : E) : AEStronglyMeasurable (fun y : F=>K (x,y)) μ :=
    (hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hD (x : E) : ∀ᵐ y ∂μ,‖K (x,y)‖≤bound y := ae_of_all _ (h x)
  have hC (y : F) : Continuous (fun x : E=>K (x,y)) :=
    hK.comp (continuous_id.prodMk continuous_const)
  exact MeasureTheory.continuous_of_dominated hM hD hBound (ae_of_all _ hC)

theorem mass (j : Fin n) (f : State d n→ℝ)
    (hF : Continuous f) (hP : ∀y,0<f y) {C b : ℝ} (hC : 0<C) (hb : 0<b)
    (hf : ∀y,f y≤C*Real.exp (-b*‖y‖^2)) :
    Continuous (fun a=>sideTotal j a f) := by
  let V := (volume : Measure (Space d))
  let D := fun w : Space d=>Real.exp (-(b/4)*‖w‖^2)
  let K := fun a : ArraySpace n d=>Real.exp (-(b/2)*‖a‖^2)
  have hD : Integrable D V := gauss_integrable (by positivity)
  have hI : Integrable (fun z : Space d×Space d=>C*(D z.1*D z.2)) (sideHaar d) :=
    (hD.mul_prod hD).const_mul C
  have hR : Continuous (fun z : ArraySpace n d×(Space d×Space d)=>rejoin j z) :=
    (filled_cont j).comp ((continuous_snd.fst.prodMk continuous_fst).prodMk continuous_snd.snd)
  have hK : Continuous K := by unfold K; fun_prop
  have hAll : Continuous (fun z : ArraySpace n d×(Space d×Space d)=>K z.1*f (rejoin j z)) :=
    (hK.comp continuous_fst).mul (hF.comp hR)
  have hT : Continuous (fun a : ArraySpace n d=>∫ z, K a*f (rejoin j (a,z)) ∂sideHaar d) := by
    refine continuous_integral (sideHaar d)
      (fun q : ArraySpace n d×(Space d×Space d)=>K q.1*f (rejoin j q))
      hAll (fun z=>C*(D z.1*D z.2)) hI ?_
    intro a z
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hP _).le)]
    exact scaled j f hC.le hb.le hf a z
  have he : (fun a : ArraySpace n d=>∫ z,K a*f (rejoin j (a,z)) ∂sideHaar d)=
      fun a=>K a*sideTotal j a f := by
    funext a
    rw [integral_const_mul]
    congr 1
    exact integral_prod _ (fibre_pair_integrable j a f hF hP hC hb hf)
  rw [he] at hT
  have h := hT.div hK (fun a=>(Real.exp_pos _).ne')
  change Continuous (fun a : ArraySpace n d=>K a*sideTotal j a f/K a) at h
  have hfun : (fun a : ArraySpace n d=>K a*sideTotal j a f/K a)=fun a=>sideTotal j a f := by
    funext a
    exact mul_div_cancel_left₀ _ (Real.exp_pos _).ne'
  rwa [hfun] at h

theorem heat (j : Fin n) (f : State d n→ℝ) (z : Space d×Space d)
    (hF : Continuous f) (hP : ∀y,0<f y) {C b β r : ℝ} (hC : 0<C) (hb : 0<b) (hr : 0<r)
    (hf : ∀y,f y≤C*Real.exp (-b*‖y‖^2)) :
    Continuous (fun a=>heatSide j a f β r z) := by
  let V := (volume : Measure (Space d))
  let D := fun w : Space d=>Real.exp (-(b/4)*‖w‖^2)
  let K := fun a : ArraySpace n d=>Real.exp (-(b/2)*‖a‖^2)
  let W := fun w : Space d=>weight r z.2 (β • w)
  let L := fun w : Space d=>C*D z.1*D w
  have hI : Integrable L V := (gauss_integrable (d:=d) (b:=b/4) (by positivity)).const_mul _
  have hR : Continuous (fun q : ArraySpace n d×Space d=>rejoin j (q.1,(z.1,q.2))) :=
    (filled_cont j).comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  have hK : Continuous K := by unfold K; fun_prop
  have hW : Continuous W := by unfold W weight; fun_prop
  have hAll : Continuous (fun q : ArraySpace n d×Space d=>K q.1*(f (rejoin j (q.1,(z.1,q.2)))*W q.2)) :=
    (hK.comp continuous_fst).mul ((hF.comp hR).mul (hW.comp continuous_snd))
  have hT : Continuous (fun a : ArraySpace n d=>∫ w, K a*(f (rejoin j (a,(z.1,w)))*W w) ∂V) := by
    refine continuous_integral V
      (fun q : ArraySpace n d×Space d=>K q.1*(f (rejoin j (q.1,(z.1,q.2)))*W q.2))
      hAll L hI ?_
    intro a w
    have hw0 : 0≤W w := Real.exp_nonneg _
    have hw1 : W w≤1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (mul_nonneg (hP _).le hw0))]
    calc
      _ ≤ K a*f (rejoin j (a,(z.1,w))) :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hP _).le hw1) (Real.exp_nonneg _)
      _ ≤ L w := by
        rw [show L w=C*(D z.1*D w) by unfold L; ring]
        exact scaled j f hC.le hb.le hf a (z.1,w)
  have he : (fun a : ArraySpace n d=>∫ w, K a*(f (rejoin j (a,(z.1,w)))*W w) ∂V)=
      fun a=>K a*heatSide j a f β r z := by
    funext a
    rw [integral_const_mul]
    rfl
  rw [he] at hT
  have h := hT.div hK (fun a=>(Real.exp_pos _).ne')
  change Continuous (fun a : ArraySpace n d=>K a*heatSide j a f β r z/K a) at h
  have hfun : (fun a : ArraySpace n d=>K a*heatSide j a f β r z/K a)=fun a=>heatSide j a f β r z := by
    funext a
    exact mul_div_cancel_left₀ _ (Real.exp_pos _).ne'
  rwa [hfun] at h

end
end ColdStartV13.V0808GainExactUpperSide.ContinuousMass


namespace ColdStartV13.V0808GainUpperSideThinMap
open Set Filter MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.V0808GainConditionalHaar.SideReference
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitArrayConditioning ColdStartV13.V0808GainPhysicalSplitMap
noncomputable section
set_option maxHeartbeats 1150000
variable {d n : ℕ}
def fibreMap (j : Fin n) (a : ArraySpace n d) (w : Space d×Space d) :=
  rejoin j (a,w)

def fibreLinear (j : Fin n) : (Space d×Space d)→L[ℝ]State d n :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.snd ℝ _ _).comp ((atom j).comp (ContinuousLinearMap.snd ℝ _ _)))

theorem fibreMap_derivative (j : Fin n) (a : ArraySpace n d) (w : Space d×Space d) :
    HasFDerivAt (fibreMap j a) (fibreLinear j) w := by
  have e : fibreMap j a=(fun y=>fibreLinear j y+((0:Space d),a)) := by
    funext y
    apply Prod.ext
    · rfl
    · change a+(atom j y.2).2=(atom j y.2).2+a
      exact add_comm _ _
  rw [e]
  exact (fibreLinear j).hasFDerivAt.add_const _

end
end ColdStartV13.V0808GainUpperSideThinMap

namespace ColdStartV13.V0808GainUpperSideThinLog
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.V0808GainUpperSideThinMap ColdStartV13.V0808GainConditionalHaar.SideReferenceExact ColdStartV13.V0808GainConditionalHaar.SideReference
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitNativeTranslatedReference ColdStartV13.VisitComplementDensity ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.HeatEquation ColdStartV13.FisherHeatPointwise
noncomputable section
set_option maxHeartbeats 1100000
variable {d n : ℕ}

def sidePotential (P : Measure (Space d)) (r : ℝ) (D : ArraySpace n d→L[ℝ]Space d)
    (a : ArraySpace n d) (x : Space d) :=
  -Real.log (density P r (x+D a))

theorem sidePotential_C2 (P : Measure (Space d)) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : ArraySpace n d→L[ℝ]Space d) (a : ArraySpace n d) :
    ContDiff ℝ 2 (sidePotential P r D a) :=
  ((logDensity_contDiff P hr 2).comp (contDiff_id.add contDiff_const)).neg

def conditionalLog (P : Measure (Space d)) (r : ℝ) (D : ArraySpace n d→L[ℝ]Space d)
    (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ) (M : ℝ) (z : Space d×Space d) :=
  Real.log ((f (fibreMap j a z)/M) /
    (Real.exp (-sidePotential P r D a z.1)*stdDensity z.2))

/-- The true side-conditioned likelihood differs from the literal
native log-ratio only by a constant depending on the fixed side.
Its reference is exactly exp(-J_a(X)) times stationary Gaussian spare. -/
theorem log_eq (P : Measure (Space d)) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : ArraySpace n d→L[ℝ]Space d) (j : Fin n) (hD : ∀s,D (atom j s).2=0)
    (a : ArraySpace n d) (ha : readBlock j a=0)
    (f : State d n→ℝ) (hf : ∀ y,0<f y) {M : ℝ} (hM : 0<M) :
    let L := fun z=>Real.log (f z/ref P r D z)
    let c := stdDensity a/stdDensity (0:Space d)
    conditionalLog P r D j a f M = fun z=>L (fibreMap j a z)+Real.log (c/M) := by
  intro L c
  funext z
  have hDens : 0<density P r (z.1+D a) := (gaussian_density_contDiff_pos P hr).2 _
  have hZ : 0<density P r (z.1+D a)*stdDensity z.2 := mul_pos hDens (stdDensity_pos _)
  have hc : 0<c := div_pos (stdDensity_pos _) (stdDensity_pos _)
  change Real.log ((f (fibreMap j a z)/M)/(Real.exp (-(-Real.log (density P r (z.1+D a))))*stdDensity z.2)) =
    Real.log (f (fibreMap j a z)/ref P r D (fibreMap j a z))+Real.log (c/M)
  rw [neg_neg,Real.exp_log hDens,show ref P r D (fibreMap j a z)=c*(density P r (z.1+D a)*stdDensity z.2) from
    actual_reference P r D j hD a ha z,
    ←Real.log_mul (div_pos (hf _) (mul_pos hc hZ)).ne' (div_pos hc hM).ne']
  congr 1
  field_simp [hZ.ne',hc.ne',hM.ne']

theorem derivative (P : Measure (Space d)) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : ArraySpace n d→L[ℝ]Space d) (j : Fin n) (hD : ∀s,D (atom j s).2=0)
    (a : ArraySpace n d) (ha : readBlock j a=0)
    (f : State d n→ℝ) (hf : ∀ y,0<f y) {M : ℝ} (hM : 0<M)
    (z v : Space d×Space d) :
    let L := fun y=>Real.log (f y/ref P r D y)
    DifferentiableAt ℝ L (fibreMap j a z) →
    fderiv ℝ (conditionalLog P r D j a f M) z v =
      fderiv ℝ L (fibreMap j a z) (fibreLinear j v) := by
  intro L hL
  rw [log_eq P hr D j hD a ha f hf hM]
  exact congrArg (fun A : (Space d×Space d)→L[ℝ]ℝ=>A v)
    (((hL.hasFDerivAt.comp z (fibreMap_derivative j a z)).add_const _).fderiv)
end
end ColdStartV13.V0808GainUpperSideThinLog

namespace ColdStartV13.V0808GainUpperSideThinDensityId
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.RelativeDeBruijn
open ColdStartV13.V0808GainUpperSideThinLog ColdStartV13.V0808GainUpperSideThinMap
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitComplementDensity ColdStartV13.VisitNativeTraceRead
noncomputable section
set_option maxHeartbeats 850000

theorem continuous_density_unique {E : Type*} [TopologicalSpace E] [T2Space E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [SigmaFinite μ] [μ.IsOpenPosMeasure]
    (f g : E→ℝ) (hf : Continuous f) (hg : Continuous g)
    (hf₀ : ∀x,0≤f x) (hg₀ : ∀x,0≤g x)
    (h : densityLaw μ f=densityLaw μ g) : f=g := by
  have he := (withDensity_eq_iff_of_sigmaFinite (μ:=μ)
    hf.measurable.ennreal_ofReal.aemeasurable hg.measurable.ennreal_ofReal.aemeasurable).mp h
  apply Measure.eq_of_ae_eq (μ:=μ) _ hf hg
  filter_upwards [he] with x hx
  have hr := congrArg ENNReal.toReal hx
  exact (ENNReal.toReal_ofReal (hf₀ x)).symm.trans (hr.trans (ENNReal.toReal_ofReal (hg₀ x)))

/-- Pointwise identification of the canonical side log with the native log.
Measurable source disintegration supplies the genuine equality of laws;
continuity of the canonical reattenuated density upgrades it everywhere
before taking X or spare derivatives. -/
theorem identify {d n : ℕ} (P : Measure (Space d)) {r : ℝ}
    (D : ArraySpace n d→L[ℝ]Space d) (j : Fin n) (a : ArraySpace n d)
    (f : State d n→ℝ) (hf : Continuous f) (hF : ∀z,0<f z) {M : ℝ} (hM : 0<M)
    (U : Space d×Space d→ℝ) :
    let q := fun z : Space d×Space d=>f (fibreMap j a z)/M
    let γ := fun z : Space d×Space d=>Real.exp (-sidePotential P r D a z.1)*stdDensity z.2
    Continuous (fun z=>γ z*Real.exp (U z)) →
    densityLaw ((volume : Measure (Space d)).prod volume) q =
      densityLaw ((volume : Measure (Space d)).prod volume) (fun z=>γ z*Real.exp (U z)) →
    U = conditionalLog P r D j a f M := by
  intro q γ hG hLaw
  have hQ : Continuous q := (hf.comp ((continuous_iff_continuousAt).2
    (fun z=>(fibreMap_derivative j a z).continuousAt))).div_const _
  have hP (z : Space d×Space d) : 0<γ z := mul_pos (Real.exp_pos _) (stdDensity_pos _)
  have hE := continuous_density_unique ((volume : Measure (Space d)).prod volume)
    q (fun z=>γ z*Real.exp (U z)) hQ hG
    (fun z=>(div_pos (hF _) hM).le) (fun z=>(mul_pos (hP z) (Real.exp_pos _)).le) hLaw
  funext z
  change U z=Real.log (q z/γ z)
  rw [congrFun hE z,mul_div_cancel_left₀ (Real.exp (U z)) (hP z).ne',Real.log_exp]
end
end ColdStartV13.V0808GainUpperSideThinDensityId


/-! Identifies the finite-precision canonical conditional likelihood with the actual native raw density on each fixed retained array. This uses the named canonical Haar/disintegration bundle; it does not assert the quantitative mixed price. -/

namespace ColdStartV13.V0808GainUpperSideThinRelativeDensity
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.V0808GainConditionalHaar.ObservedSide ColdStartV13.V0808GainConditionalHaar.RowMass ColdStartV13.V0808GainConditionalHaar.SideConvolution
open ColdStartV13.V0808GainConditionalHaar.CanonicalFibre ColdStartV13.V0808GainUpperSideThinLog
open ColdStartV13.VisitRetainedLikelihoodBridge ColdStartV13.RetainedWarmLikelihood
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitComplementDensity
open ColdStartV13.HeatEquation
noncomputable section
set_option maxHeartbeats 1100000
variable {d n : ℕ}

theorem ell_times_std (P : Measure (Space d)) [IsProbabilityMeasure P]
    {β : ℝ} (hβ : β^2<1) (z : Space d) :
    stdDensity z*Real.exp (ell P β z)=density (scaledPrior P β) (1-β^2) z := by
  let V := scaledPrior P β
  have hs : Measurable (fun y : Space d=>β • y) := by fun_prop
  let : IsProbabilityMeasure V := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 inferInstance
  have hD : 0<density V (1-β^2) z := (gaussian_density_contDiff_pos V (sub_pos.mpr hβ)).2 _
  have hW : 0<prefactor (Space d) 1 := by unfold prefactor; positivity
  have hG : stdDensity z=prefactor (Space d) 1*Real.exp (-‖z‖^2/2) := by
    simp [stdDensity,prefactor]
  rw [hG,ell,Real.exp_add,Real.exp_sub,Real.exp_log hD,Real.exp_log hW]
  rw [show prefactor (Space d) 1*Real.exp (-‖z‖^2/2)*
      (density V (1-β^2) z/prefactor (Space d) 1*Real.exp (‖z‖^2/2)) =
      (prefactor (Space d) 1*(density V (1-β^2) z/prefactor (Space d) 1))*
      (Real.exp (-‖z‖^2/2)*Real.exp (‖z‖^2/2)) by ring]
  rw [←Real.exp_add,show -(‖z‖^2)/2+‖z‖^2/2=0 by ring,Real.exp_zero,mul_one,mul_div_cancel₀ _ hW.ne']

def positionOffset (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ) (M : ℝ) (J : Space d→ℝ) (x : Space d) :=
  Real.log (rowMass j a f x/M)+J x

/-- The exact #89 canonical score likelihood is the same branch-native
fibre likelihood, with its naturally selected beta=1 spare kernel and
position marginal. Its apparent arbitrary conditional version is removed. -/
theorem actual_density_formula (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ)
    (hf : Continuous f) (hP : ∀x,0<f x) {C b M : ℝ} (hC : 0<C) (hb : 0<b)
    (h : ∀x,f x≤C*Real.exp (-b*‖x‖^2)) (hM : 0<M) {β : ℝ} (hβ : β^2<1)
    (J : Space d→ℝ) (z : Space d×Space d) :
    let Q := (canonicalSpare j f).comap (fun x : Space d=>(x,a)) (measurable_id.prodMk measurable_const)
    let A := positionOffset j a f M J
    Real.exp (-J z.1)*(stdDensity z.2*Real.exp (relativeJointLog Q A β z.1 z.2)) =
      prefactor (Space d) (1-β^2)*heatSide j a f β (1-β^2) z/M := by
  intro Q A
  let : IsMarkovKernel (canonicalSpare j f) := canonicalSpare_markov j f hf.measurable hP hC hb h
  let : IsMarkovKernel Q := by unfold Q; infer_instance
  have hR := rowMass_pos j a f hf hP hC hb h z.1
  have hA : Real.exp (A z.1)=(rowMass j a f z.1/M)*Real.exp (J z.1) := by
    unfold A positionOffset
    rw [Real.exp_add,Real.exp_log (div_pos hR hM)]
  unfold relativeJointLog
  rw [Real.exp_add,hA,show Q z.1=canonicalSpare j f (z.1,a) from rfl]
  rw [show Real.exp (-J z.1)*
      (stdDensity z.2*(rowMass j a f z.1/M*Real.exp (J z.1)*
        Real.exp (ell (canonicalSpare j f (z.1,a)) β z.2))) =
      (Real.exp (-J z.1)*Real.exp (J z.1))*
        (rowMass j a f z.1/M*(stdDensity z.2*Real.exp (ell (canonicalSpare j f (z.1,a)) β z.2))) by ring]
  rw [←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul,
    ell_times_std (canonicalSpare j f (z.1,a)) hβ,
    densityValue j a f hf hP hC hb h z.1 hβ]
  field_simp [hR.ne',hM.ne']
end
end ColdStartV13.V0808GainUpperSideThinRelativeDensity

namespace ColdStartV13.V0808GainUpperSideThinVersion
open Set Filter MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory
open ColdStartV13.V0808GainConditionalHaar.CanonicalFibre ColdStartV13.V0808GainConditionalHaar.SideObservation
open ColdStartV13.V0808GainPhysicalSplitMap ColdStartV13.V0808GainConditionalHaar.SideMap ColdStartV13.V0808GainConditionalHaar.SideFibres
open ColdStartV13.V0808GainConditionalHaar.KernelSection ColdStartV13.V0808GainPhysicalSplitHaar
open ColdStartV13.V0808GainUpperSideThinLog ColdStartV13.V0808GainUpperSideThinDensityId
open ColdStartV13.V0808GainConditionalHaar.PositionKernel ColdStartV13.V0808GainConditionalHaar.NativeConditional
open ColdStartV13.V0808GainUpperSideThinRelativeDensity ColdStartV13.V0808GainConditionalHaar.ObservedJoint
open ColdStartV13.V0808GainConditionalHaar.SideConvolution ColdStartV13.V0808GainConditionalHaar.RowMass
open ColdStartV13.VisitRetainedLikelihoodBridge ColdStartV13.V0808GainSameLawFibre
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitNativeTraceRead
open ColdStartV13.HeatEquation ColdStartV13.RelativeDeBruijn
open ColdStartV13.V0808GainConditionalHaar.SideReference (rejoin)
open ColdStartV13.VisitComplementDensity (stdDensity)
noncomputable section
set_option maxHeartbeats 1500000
variable {d n : ℕ}

theorem observe_section {γ : Type*} [MeasurableSpace γ] (K : Kernel (γ×Space d) (Space d)) [IsMarkovKernel K]
    (a : γ) (β : ℝ) :
    (observeKernel K β).comap (Prod.mk a) measurable_prodMk_left =
      observeKernel (K.comap (Prod.mk a) measurable_prodMk_left) β := by
  ext x s hs
  rw [Kernel.comap_apply,observeKernel_apply,observeKernel_apply,Kernel.comap_apply]

/-- For almost every true retained array side, the canonical likelihood
used by the one-observation theorem is pointwise the native conditional
log-ratio. In particular it is not an arbitrary version of a conditional
density used outside its measurable domain. -/
theorem actual (ν : Measure (State d n)) [IsProbabilityMeasure ν] (j : Fin n)
    (f₁ fβ : State d n→ℝ) (hf₁ : Continuous f₁) (hfβ : Continuous fβ)
    (hP₁ : ∀z,0<f₁ z) (hPβ : ∀z,0<fβ z)
    {C₁ Cβ b₁ bβ : ℝ} (hC₁ : 0<C₁) (hCβ : 0<Cβ) (hb₁ : 0<b₁) (hbβ : 0<bβ)
    (h₁ : ∀z,f₁ z≤C₁*Real.exp (-b₁*‖z‖^2)) (hβG : ∀z,fβ z≤Cβ*Real.exp (-bβ*‖z‖^2))
    (hν : ν=(retainedBase j).withDensity (mass volume (spareDensity j f₁))) {β : ℝ} (hβ : β^2<1)
    (hNative : (densityLaw (vol d n) fβ).map (split j)=ν ⊗ₘ observeKernel (canonicalSpare j f₁) β)
    (P : Measure (Space d)) (r : ℝ) (D : ArraySpace n d→L[ℝ]Space d) :
    let R := retainedSwap ν
    letI := retainedSwap_prob ν
    ∀ᵐ a ∂R.fst,
      let J := sidePotential P r D a
      let A := positionOffset j a f₁ (sideTotal j a f₁) J
      let Q := (canonicalSpare j f₁).comap (fun x=>(x,a)) (measurable_id.prodMk measurable_const)
      Function.uncurry (relativeJointLog Q A β) =
        conditionalLog P r D j a fβ (sideTotal j a fβ) := by
  intro R
  let : IsProbabilityMeasure R := retainedSwap_prob ν
  let P₁ := canonicalSpare j f₁
  let : IsMarkovKernel P₁ := canonicalSpare_markov j f₁ hf₁.measurable hP₁ hC₁ hb₁ h₁
  let κ := sideSpareKernel P₁
  let : IsMarkovKernel κ := sideSpareKernel_markov P₁
  let : IsMarkovKernel (observeKernel κ β) := observeKernel_markov κ β
  let Kβ := R.condKernel ⊗ₖ observeKernel κ β
  have hKLaw : ((densityLaw (vol d n) fβ).map (split j)).map side=R.fst ⊗ₘ Kβ :=
    (congrArg (Measure.map side) hNative).trans (V0808GainConditionalHaar.SideObservation.side ν P₁ β)
  have hX := V0808GainConditionalHaar.PositionKernel.actual ν j f₁ hf₁ hP₁ hC₁ hb₁ h₁ hν
  have hF := V0808GainConditionalHaar.NativeConditional.actual j fβ hfβ hPβ hCβ hbβ hβG R.fst Kβ hKLaw
  filter_upwards [hX,hF] with a hXa hFa
  intro J A Q
  have hM₁ : 0<sideTotal j a f₁ := sideTotal_pos j a f₁ hf₁ hP₁ hC₁ hb₁ h₁
  have hMβ : 0<sideTotal j a fβ := sideTotal_pos j a fβ hfβ hPβ hCβ hbβ hβG
  have he : Kβ a=R.condKernel a ⊗ₘ observeKernel Q β := by
    change (R.condKernel ⊗ₖ observeKernel κ β) a=_
    rw [compProd_section,observe_section]
    rfl
  have hJoint := V0808GainConditionalHaar.ObservedJoint.joint j a f₁ hf₁ hP₁ hC₁ hb₁ h₁ hM₁ hβ
  have hNative' : densityLaw (sideHaar d) (fun z=>fβ (rejoin j (a,z))/sideTotal j a fβ) =
      densityLaw (sideHaar d) (fun z=>prefactor (Space d) (1-β^2) * heatSide j a f₁ β (1-β^2) z/sideTotal j a f₁) := by
    rw [←hFa,he,hXa]
    exact hJoint
  have hForm (z : Space d×Space d) := actual_density_formula j a f₁ hf₁ hP₁ hC₁ hb₁ h₁ hM₁ hβ J z
  have hC : Continuous (fun z : Space d×Space d=>
      (Real.exp (-J z.1)*stdDensity z.2)*Real.exp (relativeJointLog Q A β z.1 z.2)) := by
    have he : (fun z : Space d×Space d=>
      (Real.exp (-J z.1)*stdDensity z.2)*Real.exp (relativeJointLog Q A β z.1 z.2)) =
      (fun z=>prefactor (Space d) (1-β^2)*heatSide j a f₁ β (1-β^2) z/sideTotal j a f₁) :=
      funext (fun z=>(mul_assoc _ _ _).trans (hForm z))
    rw [he]
    exact (continuous_const.mul (continuous_heatSide j a f₁ hf₁ hP₁ hC₁ hb₁ (sub_pos.mpr hβ) h₁ β)).div_const _
  refine identify P (r:=r) D j a fβ hfβ hPβ hMβ (Function.uncurry (relativeJointLog Q A β)) hC ?_
  have he : (fun z : Space d×Space d=>
      (Real.exp (-J z.1)*stdDensity z.2)*Real.exp (relativeJointLog Q A β z.1 z.2)) =
      (fun z=>prefactor (Space d) (1-β^2)*heatSide j a f₁ β (1-β^2) z/sideTotal j a f₁) :=
    funext (fun z=>(mul_assoc _ _ _).trans (hForm z))
  change densityLaw (sideHaar d) (fun z=>fβ (rejoin j (a,z))/sideTotal j a fβ) =
    densityLaw (sideHaar d) (fun z : Space d×Space d=>
      (Real.exp (-J z.1)*stdDensity z.2)*Real.exp (relativeJointLog Q A β z.1 z.2))
  exact hNative'.trans ((congrArg (densityLaw (sideHaar d)) he).symm)
end
end ColdStartV13.V0808GainUpperSideThinVersion


/-! Native side likelihood equality on the whole actual erased subspace.
Since this set is independent of precision, no choice of a common
version of a disintegrated kernel is imposed as an additional premise. -/
namespace ColdStartV13.V0808GainUpperSideThinEverySide
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.V0808GainPhysicalSplitHaar ColdStartV13.V0808GainPhysicalSplitMass
open ColdStartV13.V0808GainConditionalHaar.CanonicalFibre ColdStartV13.V0808GainConditionalHaar.SideObservation
open ColdStartV13.V0808GainPhysicalSplitMap (split)
open ColdStartV13.V0808GainConditionalHaar.SideFibres (retainedSwap)
open ColdStartV13.V0808GainUpperSideThinLog (sidePotential conditionalLog)
open ColdStartV13.V0808GainUpperSideThinMap (fibreMap)
open ColdStartV13.VisitRetainedLikelihoodBridge (relativeJointLog)
open ColdStartV13.V0808GainUpperSideThinRelativeDensity (positionOffset actual_density_formula)
open ColdStartV13.V0808GainConditionalHaar.SideConvolution (heatSide)
open ColdStartV13.V0808GainConditionalHaar.NativeConditional (sideTotal sideTotal_pos)
open ColdStartV13.V0808GainConditionalHaar.SideReference (rejoin)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos)
open ColdStartV13.V0808GainPhysicalSplitMap (filled_cont)
open ColdStartV13.V0808GainSameLawFibre (mass)
open ColdStartV13.HeatEquation (prefactor)
open ColdStartV13.RelativeDeBruijn (densityLaw)
noncomputable section
variable {d n : ℕ}

theorem actual (ν : Measure (State d n)) [IsProbabilityMeasure ν] (j : Fin n)
    (f₁ fβ : State d n→ℝ) (hf₁ : Continuous f₁) (hfβ : Continuous fβ)
    (hP₁ : ∀z,0<f₁ z) (hPβ : ∀z,0<fβ z)
    {C₁ Cβ b₁ bβ : ℝ} (hC₁ : 0<C₁) (hCβ : 0<Cβ) (hb₁ : 0<b₁) (hbβ : 0<bβ)
    (h₁ : ∀z,f₁ z≤C₁*Real.exp (-b₁*‖z‖^2)) (hβG : ∀z,fβ z≤Cβ*Real.exp (-bβ*‖z‖^2))
    (hν : ν=(retainedBase j).withDensity (mass volume (spareDensity j f₁))) {β : ℝ} (hβ : β^2<1)
    (hNative : (densityLaw (vol d n) fβ).map (split j)=ν ⊗ₘ observeKernel (canonicalSpare j f₁) β)
    (P : Measure (Space d)) (r : ℝ) (D : ArraySpace n d→L[ℝ]Space d) :
    ∀ a, readBlock j a=0 →
      let J := sidePotential P r D a
      let A := positionOffset j a f₁ (sideTotal j a f₁) J
      let Q := (canonicalSpare j f₁).comap (fun x=>(x,a)) (measurable_id.prodMk measurable_const)
      Function.uncurry (relativeJointLog Q A β) =
        conditionalLog P r D j a fβ (sideTotal j a fβ) := by
  have hi := V0808GainUpperSideThinVersion.actual ν j f₁ fβ hf₁ hfβ hP₁ hPβ
    hC₁ hCβ hb₁ hbβ h₁ hβG hν hβ hNative P r D
  let κ := prefactor (Space d) (1-β^2)
  let m := fun a=>sideTotal j a f₁
  let mβ := fun a=>sideTotal j a fβ
  have hm (a : ArraySpace n d) : 0<m a := sideTotal_pos j a f₁ hf₁ hP₁ hC₁ hb₁ h₁
  have hmβ (a : ArraySpace n d) : 0<mβ a := sideTotal_pos j a fβ hfβ hPβ hCβ hbβ hβG
  have hh (z : Space d×Space d) :
      ∀ᵐ a ∂(retainedSwap ν).fst,
        κ*heatSide j a f₁ β (1-β^2) z/m a=fβ (rejoin j (a,z))/mβ a := by
    filter_upwards [hi] with a ha
    let J := sidePotential P r D a
    let A := positionOffset j a f₁ (sideTotal j a f₁) J
    let Q := (canonicalSpare j f₁).comap (fun x=>(x,a)) (measurable_id.prodMk measurable_const)
    let c := Real.exp (-J z.1)*stdDensity z.2
    have hc : 0<c := mul_pos (Real.exp_pos _) (stdDensity_pos _)
    have he := congrFun ha z
    change relativeJointLog Q A β z.1 z.2=Real.log ((fβ (rejoin j (a,z))/mβ a)/c) at he
    have hD := actual_density_formula j a f₁ hf₁ hP₁ hC₁ hb₁ h₁ (hm a) hβ J z
    change Real.exp (-J z.1)*(stdDensity z.2*Real.exp (relativeJointLog Q A β z.1 z.2)) =
      κ*heatSide j a f₁ β (1-β^2) z/m a at hD
    rw [←mul_assoc,he,Real.exp_log (div_pos (div_pos (hPβ _) (hmβ a)) hc)] at hD
    change c*(fβ (rejoin j (a,z))/mβ a/c)=_ at hD
    rw [mul_div_cancel₀ _ hc.ne'] at hD
    exact hD.symm
  intro a ha J A Q
  funext z
  have hL : Continuous (fun a=>κ*heatSide j a f₁ β (1-β^2) z/m a) :=
    (continuous_const.mul (V0808GainExactUpperSide.ContinuousMass.heat j f₁ z hf₁ hP₁ hC₁ hb₁ (sub_pos.mpr hβ) h₁)).div
      (V0808GainExactUpperSide.ContinuousMass.mass j f₁ hf₁ hP₁ hC₁ hb₁ h₁) (fun a=>(hm a).ne')
  have hR : Continuous (fun a=>fβ (rejoin j (a,z))/mβ a) := by
    have hArgs : Continuous (fun a : ArraySpace n d=>((z.1,a),z.2)) :=
      (continuous_const.prodMk continuous_id).prodMk continuous_const
    have hR : Continuous (fun a=>rejoin j (a,z)) := (filled_cont j).comp hArgs
    exact (hfβ.comp hR).div (V0808GainExactUpperSide.ContinuousMass.mass j fβ hfβ hPβ hCβ hbβ hβG)
      (fun a=>(hmβ a).ne')
  have hEq := V0808GainExactUpperSide.Support.actual j f₁ hf₁.measurable hP₁ ν hν _ _ hL hR (hh z) a ha
  have he := actual_density_formula j a f₁ hf₁ hP₁ hC₁ hb₁ h₁ (hm a) hβ J z
  let c := Real.exp (-J z.1)*stdDensity z.2
  have hc : 0<c := mul_pos (Real.exp_pos _) (stdDensity_pos _)
  change Real.exp (-J z.1)*(stdDensity z.2*Real.exp (relativeJointLog Q A β z.1 z.2)) =
    κ*heatSide j a f₁ β (1-β^2) z/m a at he
  rw [←mul_assoc,hEq] at he
  change c*Real.exp (relativeJointLog Q A β z.1 z.2)=fβ (rejoin j (a,z))/mβ a at he
  change relativeJointLog Q A β z.1 z.2=Real.log ((fβ (rejoin j (a,z))/mβ a)/c)
  rw [←he,mul_div_cancel_left₀ _ hc.ne',Real.log_exp]

end
end ColdStartV13.V0808GainUpperSideThinEverySide


namespace ColdStartV13.V0808GainExactUpperSide
open Set MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace Gradient
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitNativeTraceRead (atom peek)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.V0808GainConditionalHaar.SideObservation (observeKernel)
open ColdStartV13.V0808GainPhysicalSplitMap (split)
open ColdStartV13.V0808GainPhysicalSplitHaar (retainedBase spareDensity)
open ColdStartV13.V0808GainConditionalHaar.CanonicalFibre (canonicalSpare)
open ColdStartV13.V0808GainSameLawFibre (mass)
open ColdStartV13.V0808GainUpperSideThinLog (sidePotential conditionalLog)
open ColdStartV13.V0808GainUpperSideThinMap (fibreMap)
open ColdStartV13.V0808GainUpperSideThinRelativeDensity (positionOffset)
open ColdStartV13.V0808GainConditionalHaar.NativeConditional (sideTotal sideTotal_pos)
open ColdStartV13.VisitRetainedLikelihoodBridge (relativeJointLog)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.VisitComplementDensity (stdDensity)
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.RelativeDeBruijn (densityLaw)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => State d n

set_option maxHeartbeats 600000 in
theorem actual (ν : Measure S) [IsProbabilityMeasure ν] (j : Fin n)
    (f₁ : S→ℝ) (hT₁ : TameRatio f₁ 1)
    (hν : ν=(retainedBase j).withDensity (mass volume (spareDensity j f₁)))
    (E : S≃S) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hRead : ∀y,peek j (E y)=peek j y)
    (hShift : ∀y o,E (y+atom j o)=E y+atom j o)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hK : ∀z,0<k z) (b : Fin n→ℝ)
    (hTf : TameRatio (obs E (raw k b)) 1) {g p : ℝ} (hg : g^2<1)
    (hβ : precisionGain p≠0)
    (hNative : (densityLaw (vol d n) (obs E (raw k b))).map (split j)=
      ν ⊗ₘ observeKernel (canonicalSpare j f₁) g)
    (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r) (D : A→L[ℝ]X)
    (hD : ∀u,D (atom j u).2=0) (a : A) (ha : readBlock j a=0) :
    let f := obs E (raw k b)
    let J := sidePotential P r D a
    let B := positionOffset j a f₁ (sideTotal j a f₁) J
    let Q := (canonicalSpare j f₁).comap (fun x : X=>(x,a)) (measurable_id.prodMk measurable_const)
    let L := Function.uncurry (relativeJointLog Q B g)
    L=conditionalLog P r D j a f (sideTotal j a f) ∧
    ∀ q : X×X,momScore L q=
      (precisionGain p*b j) • observedMark k p b E (fibreMap j a q) := by
  intro f J B Q L
  obtain ⟨hf₁,C₁,A₁,b₁,_,_,hC₁,hA₁,hb₁,_,_,hu₁,hl₁,_⟩ := hT₁
  obtain ⟨hF,Cp,Ap,bp,_,_,hCp,hAp,hbp,_,_,hup,hlp,_⟩ := hTf
  have hP₁ (y : S) : 0<f₁ y := (mul_pos hA₁ (Real.exp_pos _)).trans_le (hl₁ y)
  have hP (y : S) : 0<f y := (mul_pos hAp (Real.exp_pos _)).trans_le (hlp y)
  have he : L=conditionalLog P r D j a f (sideTotal j a f) :=
    V0808GainUpperSideThinEverySide.actual ν j f₁ f hf₁.continuous hF.continuous
      hP₁ hP hC₁ hCp hb₁ hbp hu₁ hup hν hg hNative P r D a ha
  have hM := sideTotal_pos j a f hF.continuous hP hCp hbp hup
  let c := Real.log ((stdDensity a/stdDensity (0:X))/sideTotal j a f)
  have hExact : L=(fun q : X×X=>
      Real.log (f ((q.1,a)+atom j q.2)/ref P r D ((q.1,a)+atom j q.2))+c) :=
    he.trans (V0808GainUpperSideThinLog.log_eq P hr D j hD a ha f hP hM)
  refine ⟨he,?_⟩
  exact V0808GainUpperScalarSpare.pointwise P hr D E hE hI j hD hRead hShift a k hk hK b p hβ L c hExact

end
end ColdStartV13.V0808GainExactUpperSide
#assert_standard_axioms ColdStartV13.V0808GainExactUpperSide.actual
#print axioms ColdStartV13.V0808GainExactUpperSide.actual


namespace ColdStartV13.V0808GainExactUpperSide
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (atom peek)
open ColdStartV13.ComparisonPhysicalDraws (readBlock frozenImpulse)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitStackPriceCalculus (Priced)
open ColdStartV13.VisitPhysicalSourceKernels (sourceSparePrior)
open ColdStartV13.VisitMomentumRegression (absoluteGain)
open ColdStartV13.VisitSparePrecisionSpeed (spare_observation_bounds)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonMomentStep (beforeNoiseLaw)
open ColdStartV13.V0808CanonicalOldLikelihood (canonical)
open ColdStartV13.V0808GainNativeSplitOrigin (unitRaw)
open ColdStartV13.V0808GainNativeSplitOrigin.Split (lawSource lawSource_prob contraction)
open ColdStartV13.V0808GainConditionalHaar.CanonicalFibre (canonicalSpare)
open ColdStartV13.V0808GainConditionalHaar.NativeConditional (sideTotal)
open ColdStartV13.V0808GainUpperSideThinMap (fibreMap)
open ColdStartV13.V0808GainUpperSideThinLog (sidePotential conditionalLog)
open ColdStartV13.V0808GainUpperSideThinRelativeDensity (positionOffset)
open ColdStartV13.VisitRetainedLikelihoodBridge (relativeJointLog)
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.VisitSparePhysical (precisionGain)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
noncomputable section
set_option maxHeartbeats 1250000
variable {d grid rows H h : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "N" => (VisitActualTraceSlots.physicalCount grid h+VisitStackAuxiliaryFullLabels.size grid h)
local notation "A" => ArraySpace (N+1) d
local notation "S" => State d (N+1)

/-- Exact original high-side conditional likelihood and momentum mark
for every admitted finite high precision, on every physically erased
retained side. The one unit density and prior are the ones selected
by the actual native split, independently of this high precision. -/
theorem scheduled (F : Frame rows q L X) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (step : ℕ) (hg : 1≤grid)
    (ζ : Reduction grid H) (hH : H=h+1) {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    (E : S≃S) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hPF : Priced E) (hPI : Priced E.symm)
    (hRead : ∀y,peek (Fin.last N) (E y)=peek (Fin.last N) y)
    (hShift : ∀y u,E (y+atom (Fin.last N) u)=E y+atom (Fin.last N) u)
    (P₀ : Measure X) [IsProbabilityMeasure P₀] {r : ℝ} (hr : 0<r)
    (D : A→L[ℝ]X) (hD : ∀u,D (atom (Fin.last N) u).2=0) :
    let Λ := phaseLaw F depth ξ history (step+1)
    let η := physicalCoeffs (hH ▸ ζ : Reduction grid (h+1)) s
    let c := ∑i,(η i)^2
    let ρ := Λ.map Prod.swap
    let M := lawSource id η E ρ (stdGaussian A)
    let j := Fin.last N
    let ℓ := length (history step).1 (history step).2
    let P := beforeNoiseLaw (phaseLaw F depth ξ history step) (baseLaw rows (depth+1) d) ℓ
      (frozenImpulse F depth (history step).1 (history step).2)
    let k := canonical P ℓ ξ
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (step+1)).1
    letI : IsProbabilityMeasure ρ :=
      (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
    letI : IsProbabilityMeasure M := lawSource_prob id measurable_id η E hE.continuous ρ (stdGaussian A)
    ∃ f₁ : S→ℝ, (unitRaw ρ η).map E=densityLaw (vol d (N+1)) f₁ ∧
      ContDiff ℝ 2 f₁ ∧ TameRatio f₁ 1 ∧
      let Q := canonicalSpare j f₁
      IsMarkovKernel Q ∧
      (∀ᵐ a ∂M.fst,Q a=sourceSparePrior M.condKernel (fun _=>c) (contraction η ∘ E.symm) a) ∧
      ∀p≥10,
        let b := column (hH ▸ ζ : Reduction grid (h+1)) s p
        let f := obs E (raw (k p) b)
        observed Λ ζ s p hH E=densityLaw (vol d (N+1)) f ∧
        ∀ a : A, readBlock j a=0 →
          let J := sidePotential P₀ r D a
          let B := positionOffset j a f₁ (sideTotal j a f₁) J
          let κ := Q.comap (fun x : X=>(x,a)) (measurable_id.prodMk measurable_const)
          let U := Function.uncurry (relativeJointLog κ B (absoluteGain c p))
          U=conditionalLog P₀ r D j a f (sideTotal j a f) ∧
          ∀ z : X×X,momScore U z=(precisionGain p*b j) •
            observedMark (k p) p b E (fibreMap j a z) := by
  intro Λ η c ρ M j ℓ P k
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (step+1)).1
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure M := lawSource_prob id measurable_id η E hE.continuous ρ (stdGaussian A)
  obtain ⟨hc₀,hc₁,f₁,hU,hF₁,hT₁,hQ,hν,hPrior,hFinite⟩ :=
    V0808GainNativeCanonicalSplit.actual F depth hξ history step hg ζ hH hs E hE hI hPF hPI hRead hShift
  refine ⟨f₁,hU,hF₁,hT₁,hQ,hPrior,?_⟩
  intro p hp b f
  obtain ⟨hObs,_,hT,hNative⟩ := hFinite p hp
  refine ⟨hObs,fun a ha=>?_⟩
  obtain ⟨hk,hPos,_⟩ := (V0808CanonicalOldLikelihood.actual F depth hξ history step).2 p hp
  have hGain := (spare_observation_bounds hc₀ hc₁ hp).2.2.1
  change 1/(2*p)≤1-(absoluteGain c p)^2 at hGain
  have hG : (absoluteGain c p)^2<1 := by
    have hPosInv : 0<(1:ℝ)/(2*p) := by positivity
    linarith
  exact actual M.fst j f₁ hT₁ hν E hE hI hRead hShift (k p) hk hPos b hT hG
    (precisionGain_bounds hp).1.ne' hNative P₀ hr D hD a ha

end
end ColdStartV13.V0808GainExactUpperSide
#assert_standard_axioms ColdStartV13.V0808GainExactUpperSide.scheduled
#print axioms ColdStartV13.V0808GainExactUpperSide.scheduled
