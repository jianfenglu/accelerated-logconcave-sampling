import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialHeldSideCore
import ColdStartV13.HeatEquation
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

set_option maxHeartbeats 1500000

namespace ColdStartV13.V0808InitialHeldSideFactor
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.V0808InitialHeldSideHaar (face literal_face)
open ColdStartV13.V0808InitialHeldSideAE (split side)
noncomputable section

theorem map_retained {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace E]
    (ν : Measure A) [IsFiniteMeasure ν] (K : Kernel A E) [IsMarkovKernel K] (e : A≃ᵐ B) :
    (ν ⊗ₘ K).map (Prod.map e id)=ν.map e ⊗ₘ (K.comap e.symm e.symm.measurable) := by
  apply Measure.ext_of_lintegral
  intro g hg
  have h1 : Measurable (Prod.map e id : A×E→B×E) := e.measurable.prodMap measurable_id
  have h2 : Measurable (fun y : B=>∫⁻ z,g (y,z) ∂K (e.symm y)) := by
    exact hg.lintegral_kernel_prod_right' (κ:=K.comap e.symm e.symm.measurable)
  rw [lintegral_map hg h1]
  change (∫⁻ a : A×E, (g ∘ Prod.map e id) a ∂ν ⊗ₘ K)=_
  rw [Measure.lintegral_compProd (hg.comp h1),
    Measure.lintegral_compProd hg,show (fun y : B=>∫⁻ z,g (y,z) ∂(K.comap e.symm e.symm.measurable) y)=
      (fun y : B=>∫⁻ z,g (y,z) ∂K (e.symm y)) from rfl,lintegral_map h2 e.measurable]
  simp only [Prod.map_apply,id_eq,MeasurableEquiv.symm_apply_apply,Function.comp_apply]

variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "M" => (X×A)

def retainedSwap (ν : Measure M) : Measure (A×X) :=
  ν.map MeasurableEquiv.prodComm

theorem retainedSwap_prob (ν : Measure M) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (retainedSwap ν) :=
  (Measure.isProbabilityMeasure_map_iff MeasurableEquiv.prodComm.measurable.aemeasurable).2 inferInstance

def swapSpare (K : Kernel M X) : Kernel (A×X) X := K.comap Prod.swap measurable_swap

instance swapSpare_markov (K : Kernel M X) [IsMarkovKernel K] :
    IsMarkovKernel (swapSpare K) := by unfold swapSpare; infer_instance

theorem actual (j : Fin n) (Γ ν : Measure M) [IsProbabilityMeasure ν]
    (K : Kernel M X) [IsMarkovKernel K] (h : Γ.map (split j)=ν ⊗ₘ K) :
    let R := retainedSwap ν
    letI := retainedSwap_prob ν
    Γ.map (face j)=R.fst ⊗ₘ (R.condKernel ⊗ₖ swapSpare K) := by
  intro R
  let : IsProbabilityMeasure R := retainedSwap_prob ν
  let e : M ≃ᵐ A×X := MeasurableEquiv.prodComm
  let S := swapSpare K
  let B : (A×X)×X≃ᵐ A×(X×X) := MeasurableEquiv.prodAssoc
  have hE : (ν ⊗ₘ K).map (Prod.map e id)=R ⊗ₘ S := map_retained ν K e
  have mSplit : Measurable (split (d:=d) j) := by
    unfold split V0808InitialHeldSideAE.eraseArray V0808InitialHeldSideAE.spare
    exact (measurable_fst.prodMk (measurable_snd.sub
      ((V0808InitialHeldSideHaar.rootLift j).continuous.measurable.comp
        ((ComparisonPhysicalDraws.readBlock j).continuous.measurable.comp measurable_snd)))).prodMk
      ((ComparisonPhysicalDraws.readBlock j).continuous.measurable.comp measurable_snd)
  have hSide : face j=(B ∘ Prod.map e id) ∘ split j := funext (literal_face j)
  rw [hSide,←Measure.map_map (B.measurable.comp (e.measurable.prodMap measurable_id)) mSplit,h,
    ←Measure.map_map B.measurable (e.measurable.prodMap measurable_id),hE]
  conv_lhs => rw [←R.disintegrate R.condKernel]
  exact Measure.compProd_assoc'

end
end ColdStartV13.V0808InitialHeldSideFactor

namespace ColdStartV13.V0808InitialHeldSideDensity
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos stdDensity_contDiff)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.V0808InitialHeldSideHaar (face restore base base_prob)
open ColdStartV13.V0808InitialThinNormalizedFibre (mass actual_kernel)
open ColdStartV13.V0808InitialThinFibreScale (cancel_factor)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "Z" => (X×X)

theorem actual (j : Fin n) (f : (X×A)→ℝ) (hf : Measurable f) (hP : ∀z,0<f z)
    (hInt : ∀ a : A, Integrable (fun z : Z=>f (restore j (a,z))) ((volume : Measure X).prod volume))
    (hB : ∀ a : A, 0<∫ z : Z,f (restore j (a,z)) ∂((volume : Measure X).prod volume))
    (ν : Measure A) [IsProbabilityMeasure ν] (K : Kernel A Z) [IsMarkovKernel K]
    (hLaw : (densityLaw ((volume : Measure X).prod volume) f).map (face j)=ν ⊗ₘ K) :
    let γ := (volume : Measure X).prod (volume : Measure X)
    let B := fun a : A=>∫ z : Z,f (restore j (a,z)) ∂γ
    ∀ᵐ a ∂ν,K a=densityLaw γ (fun z=>f (restore j (a,z))/B a) := by
  intro γ B
  let τ := base (d:=d) j
  let : IsProbabilityMeasure τ := base_prob j
  let q := fun y : A×Z=>ENNReal.ofReal (f (restore j y))
  let c := fun a : A=>ENNReal.ofReal ((stdDensity a/stdDensity (0:X))⁻¹)
  let g := fun y : A×Z=>ENNReal.ofReal (f (restore j y)/(stdDensity y.1/stdDensity (0:X)))
  have mq : Measurable q := (hf.comp (V0808InitialHeldSideHaar.restore_meas j)).ennreal_ofReal
  have mg : Measurable g := ((hf.comp (V0808InitialHeldSideHaar.restore_meas j)).div
    ((stdDensity_contDiff.continuous.measurable.comp measurable_fst).div_const _)).ennreal_ofReal
  have hcP (a : A) : 0<(stdDensity a/stdDensity (0:X))⁻¹ := inv_pos.2 (div_pos (stdDensity_pos _) (stdDensity_pos _))
  have hc (a : A) : c a≠0 := (ENNReal.ofReal_pos.mpr (hcP a)).ne'
  have hcF (a : A) : c a≠⊤ := ENNReal.ofReal_ne_top
  have hFac (a : A) (z : Z) : g (a,z)=c a*q (a,z) := by
    unfold g c q
    rw [←ENNReal.ofReal_mul (hcP a).le,div_eq_mul_inv,mul_comm]
  have hMass (a : A) : mass γ q a=ENNReal.ofReal (B a) :=
    (ofReal_integral_eq_lintegral_ofReal (hInt a) (ae_of_all _ fun z=>(hP _).le)).symm
  have h0 (a : A) : mass γ q a≠0 := by rw [hMass]; exact (ENNReal.ofReal_pos.mpr (hB a)).ne'
  have hFin (a : A) : mass γ q a≠⊤ := by rw [hMass]; exact ENNReal.ofReal_ne_top
  have hgMass (a : A) : mass γ g a=c a*mass γ q a := by
    unfold mass
    simp_rw [hFac a]
    exact lintegral_const_mul _ (mq.comp measurable_prodMk_left)
  have hLaw' : ν ⊗ₘ K=(τ.prod γ).withDensity g :=
    hLaw.symm.trans (V0808InitialHeldSideHaar.actual j f hf)
  have hNat := (actual_kernel τ γ g mg
    (fun a=>by rw [hgMass]; exact mul_ne_zero (hc a) (h0 a))
    (fun a=>by rw [hgMass]; exact ENNReal.mul_ne_top (hcF a) (hFin a)) ν K hLaw').2
  filter_upwards [hNat] with a ha
  rw [ha,hgMass a]
  unfold densityLaw
  congr 1
  funext z
  rw [hFac a, cancel_factor (hc a) (hcF a) (h0 a) (hFin a),hMass a]
  change (ENNReal.ofReal (B a))⁻¹*ENNReal.ofReal (f (restore j (a,z))) =
    ENNReal.ofReal (f (restore j (a,z))/B a)
  rw [←ENNReal.ofReal_inv_of_pos (hB a),
    ←ENNReal.ofReal_mul (inv_nonneg.2 (hB a).le),div_eq_mul_inv,mul_comm]

end
end ColdStartV13.V0808InitialHeldSideDensity

namespace ColdStartV13.V0808InitialHeldSideMass
open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift_isometry)
open ColdStartV13.VisitSparePhysical (basis_unit)
open ColdStartV13.V0808InitialHeldSideHaar (restore rootLift)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "Z" => (X×X)

private theorem gauss_integrable {s : ℝ} (hs : 0<s) :
    Integrable (fun u : X=>Real.exp (-s*‖u‖^2)) (volume : Measure X) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b:=(s:ℂ)) (by simpa using hs) 0 (0:X)
  have hr := Complex.reCLM.integrable_comp h
  simpa only [ContinuousLinearMap.coe_comp,Function.comp_apply,Complex.reCLM_apply,
    zero_mul,add_zero,←Complex.ofReal_pow,←Complex.ofReal_neg,←Complex.ofReal_mul,Complex.exp_ofReal_re] using hr

theorem actual (j : Fin n) (f : (X×A)→ℝ) (hf : Continuous f) (hP : ∀z,0<f z)
    {C b : ℝ} (hC : 0<C) (hb : 0<b) (h : ∀z,f z≤C*Real.exp (-b*‖z‖^2)) (a : A) :
    let γ := (volume : Measure X).prod (volume : Measure X)
    let F := fun z : Z=>f (restore j (a,z))
    Integrable F γ ∧ 0<∫ z,F z ∂γ := by
  intro γ F
  let L := rootLift (d:=d) j
  let q := fun z : X=>Real.exp (-(b/4)*‖z‖^2)
  let C₀ := C*Real.exp (b/2*‖a‖^2)
  have hL : L.adjoint.comp L=ContinuousLinearMap.id ℝ X := lift_isometry _ (basis_unit j)
  have hNorm (z : X) : ‖L z‖=‖z‖ := by
    have hz : L.adjoint (L z)=z := DFunLike.congr_fun hL z
    have hn : ‖L z‖^2=‖z‖^2 := by
      rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,←L.adjoint_inner_right,hz]
    nlinarith [norm_nonneg (L z),norm_nonneg z,sq_nonneg (‖L z‖-‖z‖)]
  have mF : Continuous F :=
    hf.comp (continuous_fst.prodMk (continuous_const.add (L.continuous.comp continuous_snd)))
  have hq : Integrable q (volume : Measure X) := gauss_integrable (by positivity)
  have hi : Integrable F γ := by
    refine ((hq.mul_prod hq).const_mul C₀).mono' mF.stronglyMeasurable.aestronglyMeasurable
      (ae_of_all _ fun z=>?_ )
    let Y := restore j (a,z)
    have hX : ‖z.1‖≤‖Y‖ := norm_fst_le Y
    have hA : ‖z.2‖≤‖Y‖+‖a‖ := by
      have hN := norm_sub_le Y.2 a
      have he : Y.2-a=L z.2 := by change a+L z.2-a=_; abel
      rw [he,hNorm] at hN
      exact hN.trans (add_le_add (norm_snd_le Y) le_rfl)
    have hAsq := pow_le_pow_left₀ (norm_nonneg z.2) hA 2
    have hXsq := pow_le_pow_left₀ (norm_nonneg z.1) hX 2
    have hSq : ‖z.1‖^2+‖z.2‖^2≤4*‖Y‖^2+2*‖a‖^2 := by
      nlinarith [sq_nonneg (‖Y‖-‖a‖),sq_nonneg ‖Y‖]
    rw [Real.norm_of_nonneg (hP Y).le]
    refine (h Y).trans ?_
    change C*Real.exp (-b*‖Y‖^2)≤
      (C*Real.exp (b/2*‖a‖^2))*(Real.exp (-(b/4)*‖z.1‖^2)*Real.exp (-(b/4)*‖z.2‖^2))
    rw [mul_assoc,←Real.exp_add,←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hC.le
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hSq hb.le])
  exact ⟨hi,integral_pos_of_integrable_nonneg_nonzero (x:=(0:Z)) mF hi
    (fun z=>(hP _).le) (hP _).ne'⟩

end
end ColdStartV13.V0808InitialHeldSideMass

namespace ColdStartV13.V0808InitialHeldHeatSide
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift_isometry)
open ColdStartV13.VisitSparePhysical (basis_unit)
open ColdStartV13.V0808InitialHeldSideHaar (restore rootLift)
open ColdStartV13.HeatEquation (weight)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d

def heat (j : Fin n) (a : A) (f : (X×A)→ℝ) (β r : ℝ) (z : X×X) :=
  ∫ s,f (restore j (a,(z.1,s)))*weight r z.2 (β • s)

theorem continuous (j : Fin n) (a : A) (f : (X×A)→ℝ) (hf : Continuous f) (hp : ∀z,0<f z)
    {C b r : ℝ} (hC : 0<C) (hb : 0<b) (hr : 0<r)
    (hG : ∀z,f z≤C*Real.exp (-b*‖z‖^2)) (β : ℝ) :
    Continuous (heat j a f β r) := by
  let L := rootLift (d:=d) j
  let C₀ := C*Real.exp (b*‖a‖^2)
  have hL : L.adjoint.comp L=ContinuousLinearMap.id ℝ X := lift_isometry _ (basis_unit j)
  have hN (s : X) : ‖L s‖=‖s‖ := by
    have hs : L.adjoint (L s)=s := DFunLike.congr_fun hL s
    have hq : ‖L s‖^2=‖s‖^2 := by
      rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,←L.adjoint_inner_right,hs]
    nlinarith [norm_nonneg (L s),norm_nonneg s,sq_nonneg (‖L s‖-‖s‖)]
  have hGaus : Integrable (fun s : X=>Real.exp (-(b/2)*‖s‖^2)) volume := by
    have hb' : 0<b/2 := by positivity
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
      (b:=((b/2:ℝ):ℂ)) (by simpa using hb') 0 (0:X)
    have hR := Complex.reCLM.integrable_comp h
    simpa only [ContinuousLinearMap.coe_comp,Function.comp_apply,Complex.reCLM_apply,
      zero_mul,add_zero,←Complex.ofReal_pow,←Complex.ofReal_neg,←Complex.ofReal_mul,Complex.exp_ofReal_re] using hR
  unfold heat
  refine continuous_of_dominated ?_ ?_ (hGaus.const_mul C₀) ?_
  · intro z
    apply Continuous.aestronglyMeasurable
    exact (hf.comp (continuous_const.prodMk (continuous_const.add L.continuous))).mul (by unfold weight; fun_prop)
  · intro z
    refine ae_of_all _ fun s=>?_
    let Y := restore j (a,(z.1,s))
    have hs : ‖s‖≤‖Y‖+‖a‖ := by
      have he := norm_sub_le Y.2 a
      have hEq : Y.2-a=L s := by change a+L s-a=_; abel
      rw [hEq,hN] at he
      exact he.trans (add_le_add (norm_snd_le Y) le_rfl)
    have hs₂ : ‖s‖^2≤2*(‖Y‖^2+‖a‖^2) := by
      have hh := pow_le_pow_left₀ (norm_nonneg s) hs 2
      nlinarith [sq_nonneg (‖Y‖-‖a‖)]
    have hw₀ : 0≤weight r z.2 (β • s) := Real.exp_nonneg _
    have hw₁ : weight r z.2 (β • s)≤1 := by
      unfold weight
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    change ‖f Y*weight r z.2 (β • s)‖≤C₀*Real.exp (-(b/2)*‖s‖^2)
    rw [Real.norm_of_nonneg (mul_nonneg (hp Y).le hw₀)]
    refine (mul_le_of_le_one_right (hp Y).le hw₁).trans ((hG Y).trans ?_)
    unfold C₀
    rw [mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hs₂ hb.le])) hC.le
  · refine ae_of_all _ fun s=>?_
    have hW : Continuous (fun z : X×X=>weight r z.2 (β • s)) := by unfold weight; fun_prop
    have hF' : Continuous (fun z : X×X=>f (restore j (a,(z.1,s)))) :=
      hf.comp (continuous_fst.prodMk (continuous_const : Continuous (fun _ : X×X=>a+L s)))
    exact hF'.mul hW

end
end ColdStartV13.V0808InitialHeldHeatSide

namespace ColdStartV13.V0808InitialCanonicalUpperContinuous
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.V0808InitialHeldSideHaar (restore)
open ColdStartV13.V0808InitialHeldHeatSide (heat)
open ColdStartV13.RetainedWarmLikelihood (scaledPrior ell)
open ColdStartV13.HeatEquation (density weight prefactor normalizer gaussian_density_contDiff_pos)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos)
open ColdStartV13.RelativeDeBruijn (densityLaw)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "Z" => (X×X)

def row (j : Fin n) (a : A) (f : (X×A)→ℝ) (x : X) :=
  ∫ w : X,f (restore j (a,(x,w)))

private theorem integral_density {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (g : E→ℝ) (hg : Measurable g) (hg₀ : ∀x,0≤g x) (w : E→ℝ) :
    (∫ x,w x ∂densityLaw μ g)=∫ x,g x*w x ∂μ := by
  change (∫ x,w x ∂μ.withDensity (fun a=>(Real.toNNReal (g a):ℝ≥0∞)))=_
  rw [integral_withDensity_eq_integral_smul hg.real_toNNReal w]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change (g x).toNNReal • w x=g x*w x
    rw [NNReal.smul_def,Real.coe_toNNReal _ (hg₀ x),smul_eq_mul]

private theorem ell_times_std (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hβ : β^2<1) (y : X) :
    stdDensity y*Real.exp (ell μ β y)=density (scaledPrior μ β) (1-β^2) y := by
  let S := scaledPrior μ β
  have hm : Measurable (fun y : X=>β • y) := by fun_prop
  let : IsProbabilityMeasure S := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hD : 0<density S (1-β^2) y := (gaussian_density_contDiff_pos S (sub_pos.mpr hβ)).2 _
  have hW : 0<prefactor X 1 := by unfold prefactor; positivity
  have hG : stdDensity y=prefactor X 1*Real.exp (-‖y‖^2/2) := by simp [stdDensity,prefactor]
  rw [hG,ell,Real.exp_add,Real.exp_sub,Real.exp_log hD,Real.exp_log hW]
  rw [show prefactor X 1*Real.exp (-‖y‖^2/2)*
      (density S (1-β^2) y/prefactor X 1*Real.exp (‖y‖^2/2))=
      (prefactor X 1*(density S (1-β^2) y/prefactor X 1))*
        (Real.exp (-‖y‖^2/2)*Real.exp (‖y‖^2/2)) by ring]
  rw [←Real.exp_add,show -(‖y‖^2)/2+‖y‖^2/2=0 by ring,Real.exp_zero,mul_one,mul_div_cancel₀ _ hW.ne']

theorem actual (j : Fin n) (a : A) (f : (X×A)→ℝ) (hf : Continuous f) (hp : ∀y,0<f y)
    {C b : ℝ} (hC : 0<C) (hb : 0<b) (hG : ∀y,f y≤C*Real.exp (-b*‖y‖^2))
    (κ : Kernel X X) [IsMarkovKernel κ] {β B : ℝ} (hβ : β^2<1) (hB : 0<B)
    (hRow : ∀x,0<row j a f x)
    (hκ : ∀x,κ x=densityLaw volume (fun s=>f (restore j (a,(x,s)))/row j a f x))
    (J : X→ℝ) :
    let A₀ := fun x=>Real.log (row j a f x/B)+J x
    let U := fun z : Z=>A₀ z.1+ell (κ z.1) β z.2
    let γ := fun z : Z=>Real.exp (-J z.1)*stdDensity z.2
    Continuous (fun z=>γ z*Real.exp (U z)) ∧
      Continuous (row j a f) ∧ Continuous (fun z : Z=>ell (κ z.1) β z.2) := by
  intro A₀ U γ
  let r := 1-β^2
  let m := row j a f
  let g := fun z : Z=>prefactor X r*heat j a f β r z/m z.1
  have hHeat := V0808InitialHeldHeatSide.continuous j a f hf hp hC hb (sub_pos.mpr hβ) hG β
  have hm : Continuous m := by
    have h := (V0808InitialHeldHeatSide.continuous j a f hf hp hC hb zero_lt_one hG 0).comp
      (continuous_id.prodMk continuous_const : Continuous (fun x : X=>(x,(0:X))))
    have he : m=(fun x=>heat j a f 0 1 (x,0)) := by
      funext x
      simp [m,row,heat,weight]
    rw [he]
    exact h
  have hDes (z : Z) : density (scaledPrior (κ z.1) β) r z.2=g z := by
    let q := fun s : X=>f (restore j (a,(z.1,s)))/m z.1
    have mq : Measurable q := (hf.comp (continuous_const.prodMk
      (continuous_const.add (V0808InitialHeldSideHaar.rootLift j).continuous))).measurable.div_const _
    have hq (s : X) : 0≤q s := (div_pos (hp _) (hRow z.1)).le
    unfold density normalizer scaledPrior
    rw [integral_map (show Measurable (fun s : X=>β • s) by fun_prop).aemeasurable
        (show Measurable (weight r z.2) by unfold weight; fun_prop).aestronglyMeasurable,
      hκ z.1,integral_density volume q mq hq]
    have e : (fun s : X=>q s*weight r z.2 (β • s))=
      (fun s : X=>f (restore j (a,(z.1,s)))*weight r z.2 (β • s)/m z.1) := by
      funext s
      dsimp only [q]
      ring
    rw [e,integral_div]
    change _=prefactor X r*(∫ s : X,f (restore j (a,(z.1,s)))*weight r z.2 (β • s))/m z.1
    ring
  have hγ (z : Z) : γ z*Real.exp (U z)=prefactor X r*heat j a f β r z/B := by
    dsimp only [γ,U,A₀]
    rw [Real.exp_add,Real.exp_add,Real.exp_log (div_pos (hRow z.1) hB)]
    calc
      _ = (Real.exp (-J z.1)*Real.exp (J z.1))*
        (m z.1/B*(stdDensity z.2*Real.exp (ell (κ z.1) β z.2))) := by ring
      _ = _ := by
        rw [←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul,
          ell_times_std (κ z.1) hβ z.2,hDes]
        dsimp only [g]
        have hm0 : m z.1≠0 := (hRow z.1).ne'
        field_simp [hm0,hB.ne']
  refine ⟨?_,hm,?_⟩
  · rw [show (fun z=>γ z*Real.exp (U z))=
      (fun z=>prefactor X r*heat j a f β r z/B) from funext hγ]
    exact (continuous_const.mul hHeat).div_const _
  · have hCg : Continuous g := (continuous_const.mul hHeat).div (hm.comp continuous_fst)
      (fun z=>(hRow z.1).ne')
    have hgP (z : Z) : 0<g z := by
      rw [←hDes]
      let S := scaledPrior (κ z.1) β
      let : IsProbabilityMeasure S := (Measure.isProbabilityMeasure_map_iff
        (show AEMeasurable (fun s : X=>β • s) (κ z.1) by fun_prop)).2 inferInstance
      exact (gaussian_density_contDiff_pos S (sub_pos.mpr hβ)).2 _
    have hL : (fun z : Z=>ell (κ z.1) β z.2)=
        (fun z=>Real.log (g z)-Real.log (prefactor X 1)+‖z.2‖^2/2) := by
      funext z
      rw [ell,show density (scaledPrior (κ z.1) β) (1-β^2) z.2=g z from hDes z]
    rw [hL]
    exact ((hCg.log (fun z=>(hgP z).ne')).sub continuous_const).add
      ((continuous_snd.norm.pow 2).div_const _)

end
end ColdStartV13.V0808InitialCanonicalUpperContinuous

namespace ColdStartV13.V0808InitialHeldSideDerived
export ColdStartV13.V0808InitialHeldSideDensity (actual)
namespace Factor
export ColdStartV13.V0808InitialHeldSideFactor (actual)
end Factor
namespace Mass
export ColdStartV13.V0808InitialHeldSideMass (actual)
end Mass
namespace Heat
export ColdStartV13.V0808InitialHeldHeatSide (continuous)
end Heat
namespace Upper
export ColdStartV13.V0808InitialCanonicalUpperContinuous (actual)
end Upper
end ColdStartV13.V0808InitialHeldSideDerived

#assert_standard_axioms ColdStartV13.V0808InitialHeldSideFactor.actual
#print axioms ColdStartV13.V0808InitialHeldSideFactor.actual
#assert_standard_axioms ColdStartV13.V0808InitialHeldSideDensity.actual
#print axioms ColdStartV13.V0808InitialHeldSideDensity.actual
#assert_standard_axioms ColdStartV13.V0808InitialHeldSideMass.actual
#print axioms ColdStartV13.V0808InitialHeldSideMass.actual
#assert_standard_axioms ColdStartV13.V0808InitialHeldHeatSide.continuous
#print axioms ColdStartV13.V0808InitialHeldHeatSide.continuous
#assert_standard_axioms ColdStartV13.V0808InitialCanonicalUpperContinuous.actual
#print axioms ColdStartV13.V0808InitialCanonicalUpperContinuous.actual
