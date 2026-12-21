import ColdStartV13.VisitActualSpareDisintegration
import ColdStartV13.VisitNativeSideFibres
import ColdStartV13.VisitNativeTranslatedReference
import ColdStartV13.VisitNativeUnitSparePrior
import ColdStartV13.VisitNativeUnitTameDensity
import ColdStartV13.VisitPositiveFibreScoreUniqueness
import ColdStartV13.VisitSideGaussianReference
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.Kernel.Disintegration.Unique
namespace ColdStartV13.VisitSideReferenceExact
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.VisitSideGaussianReference ColdStartV13.VisitNativeTranslatedReference ColdStartV13.VisitRetainedGaussianSplit
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitGainNativeSpare ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitComplementDensity ColdStartV13.ComparisonPhysicalDraws ColdStartV13.HeatEquation
noncomputable section
set_option maxHeartbeats 1100000

theorem atom_norm_sq {d n : ℕ} (j : Fin n) (s : Space d) : ‖(atom j s).2‖^2=‖s‖^2 := by
  let J := lift (d:=d) (basis j)
  have hJ := lift_isometry (d:=d) (basis j) (basis_unit j)
  have hs : J.adjoint (J s)=s := DFunLike.congr_fun hJ s
  change ‖J s‖^2=‖s‖^2
  rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,
    ←J.adjoint_inner_right,hs]

theorem orthogonal {d n : ℕ} (j : Fin n) (a : ArraySpace n d) (ha : readBlock j a=0) (s : Space d) :
    ‖a+(atom j s).2‖^2=‖a‖^2+‖s‖^2 := by
  have h : ⟪a,(atom j s).2⟫_ℝ=0 := by
    rw [show ⟪a,(atom j s).2⟫_ℝ=⟪peek j ((0:Space d),a),s⟫_ℝ from inner_atom j ((0:Space d),a) s]
    change ⟪readBlock j a,s⟫_ℝ=0
    rw [ha,inner_zero_left]
  have h' : ⟪(atom j s).2,a⟫_ℝ=0 := (real_inner_comm a (atom j s).2).trans h
  rw [←real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_add_right,
    h,h',add_zero,zero_add,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,atom_norm_sq]

theorem stdDensity_zero_factor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (z : E) :
    stdDensity z=stdDensity (0:E)*Real.exp (-‖z‖^2/2) := by
  unfold stdDensity
  simp

theorem density_factor {d n : ℕ} (j : Fin n) (a : ArraySpace n d) (ha : readBlock j a=0) (s : Space d) :
    stdDensity (a+(atom j s).2)=
      (stdDensity a/stdDensity (0:Space d))*stdDensity s := by
  have H :
    stdDensity (a+(atom j s).2)=stdDensity a*Real.exp (-‖s‖^2/2) := by
    rw [stdDensity_zero_factor (a+(atom j s).2),stdDensity_zero_factor a,orthogonal j a ha]
    rw [show -(‖a‖^2+‖s‖^2)/2=(-‖a‖^2/2)+(-‖s‖^2/2) by ring,Real.exp_add,mul_assoc]
  rw [H,stdDensity_zero_factor s,←mul_assoc,div_mul_cancel₀ _ (stdDensity_pos (0:Space d)).ne']

theorem side_supported {d n : ℕ} (j : Fin n) :
    ∀ᵐ a ∂baseSide (d:=d) j, readBlock j a=0 := by
  let J := lift (d:=d) (basis j)
  have hJ := lift_isometry (d:=d) (basis j) (basis_unit j)
  have h : ∀ a : ArraySpace n d, readBlock j (remainder J a)=0 := by
    intro a
    rw [←read_adj,read_remainder_zero J hJ]
  unfold baseSide
  exact (ae_map_iff (remainder J).continuous.measurable.aemeasurable
    (measurableSet_eq_fun (readBlock j).continuous.measurable measurable_const)).2 (ae_of_all _ h)

theorem actual_reference {d n : ℕ} (P : Measure (Space d)) (r : ℝ)
    (D : ArraySpace n d→L[ℝ]Space d) (j : Fin n) (hD : ∀u,D (atom j u).2=0)
    (a : ArraySpace n d) (ha : readBlock j a=0) (z : Space d×Space d) :
    ref P r D (rejoin j (a,z)) =
      (stdDensity a/stdDensity (0:Space d))*(density P r (z.1+D a)*stdDensity z.2) := by
  change density P r (z.1+0+D (a+(atom j z.2).2))*stdDensity (a+(atom j z.2).2)=_
  rw [add_zero,map_add,hD,add_zero,density_factor j a ha]
  ring
end
end ColdStartV13.VisitSideReferenceExact
#print axioms ColdStartV13.VisitSideReferenceExact.actual_reference

namespace ColdStartV13.VisitSideGaussianReference
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitNativeAncestralDensity
noncomputable section
instance baseSide_prob {d n : ℕ} (j : Fin n) : IsProbabilityMeasure (baseSide (d:=d) j) := by
  unfold baseSide
  exact (Measure.isProbabilityMeasure_map_iff (remainder (lift (d:=d) (basis j))).continuous.measurable.aemeasurable).2 inferInstance
end
end ColdStartV13.VisitSideGaussianReference

namespace ColdStartV13.VisitRetainedDensitySplit
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitNativeRetainedAffine ColdStartV13.VisitActualRetainedSource ColdStartV13.VisitRetainedGaussianSplit
open ColdStartV13.VisitSideGaussianReference ColdStartV13.VisitSideReferenceExact ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitComplementDensity ColdStartV13.RelativeDeBruijn
noncomputable section
set_option maxHeartbeats 1300000

def retainedBase {d n : ℕ} (j : Fin n) : Measure (State d n) :=
  ((stdGaussian (Space d)).prod (stdGaussian (ArraySpace n d))).map (erase j)

instance retainedBase_probability {d n : ℕ} (j : Fin n) :
    IsProbabilityMeasure (retainedBase (d:=d) j) :=
  (Measure.isProbabilityMeasure_map_iff (erase_cont (d:=d) j).measurable.aemeasurable).2 inferInstance

theorem retained_peek_zero {d n : ℕ} (j : Fin n) :
    ∀ᵐ R ∂(retainedBase (d:=d) j), peek j R=0 := by
  unfold retainedBase
  apply (ae_map_iff (erase_cont (d:=d) j).measurable.aemeasurable
    (measurableSet_eq_fun (peek j).continuous.measurable measurable_const)).2
  exact ae_of_all _ (fun z=>by unfold erase; rw [map_sub,peek_atom,ite_eq_left rfl,sub_self])

def sideScale {d n : ℕ} (R : State d n) : ℝ :=
  stdDensity R.1*(stdDensity R.2/stdDensity (0:Space d))

theorem sideScale_pos {d n : ℕ} (R : State d n) : 0<sideScale R :=
  mul_pos (stdDensity_pos _) (div_pos (stdDensity_pos _) (stdDensity_pos _))

theorem sideScale_measurable {d n : ℕ} : Measurable (sideScale (d:=d) (n:=n)) := by
  unfold sideScale
  exact (stdDensity_contDiff.continuous.measurable.comp measurable_fst).mul
    ((stdDensity_contDiff.continuous.measurable.comp measurable_snd).div_const _)

def spareDensity {d n : ℕ} (j : Fin n) (f : State d n→ℝ) (z : State d n×Space d) : ℝ≥0∞ :=
  ENNReal.ofReal (f (filled j z)/sideScale z.1)

theorem spareDensity_measurable {d n : ℕ} (j : Fin n) (f : State d n→ℝ) (hf : Measurable f) :
    Measurable (spareDensity j f) :=
  ENNReal.measurable_ofReal.comp ((hf.comp (filled_cont j).measurable).div
    (sideScale_measurable.comp measurable_fst))

/-- Exact split law under Lebesgue spare reference and genuine erased
Gaussian retained reference. The retained-only weight is explicit. -/
theorem split_density {d n : ℕ} (j : Fin n) (f : State d n→ℝ) (hf : Measurable f) :
    (densityLaw (vol d n) f).map (split j) =
      ((retainedBase j).prod (volume : Measure (Space d))).withDensity (spareDensity j f) := by
  let Γ := (stdGaussian (Space d)).prod (stdGaussian (ArraySpace n d))
  let γ := stdGaussian (Space d)
  let μ := retainedBase (d:=d) j
  let h := fun x : State d n=>ENNReal.ofReal (f x/(stdDensity x.1*stdDensity x.2))
  have hM : Measurable h := ENNReal.measurable_ofReal.comp (hf.div
    ((stdDensity_contDiff.continuous.measurable.comp measurable_fst).mul
      (stdDensity_contDiff.continuous.measurable.comp measurable_snd)))
  have hS := (split_cont (d:=d) j).measurable
  have hB := (filled_cont (d:=d) j).measurable
  change ((vol d n).withDensity (ENNReal.ofReal ∘ f)).map (split j) =_
  rw [reference_density f hf,map_density_leftInverse Γ (split j) (filled j) hS hB (filled_split j) h hM,
    gaussian_factor]
  change (μ.prod γ).withDensity (h ∘ filled j)=_
  rw [show γ=(volume : Measure (Space d)).withDensity (fun s : Space d=>ENNReal.ofReal (stdDensity s)) from stdGaussian_eq_densityLaw,
    prod_withDensity_right (μ:=μ) (ν:=(volume : Measure (Space d)))
      (g:=fun s : Space d=>ENNReal.ofReal (stdDensity s)) (stdDensity_contDiff.continuous.measurable.ennreal_ofReal),
    ←withDensity_mul _ (f:=fun z : State d n×Space d=>ENNReal.ofReal (stdDensity z.2))
      (stdDensity_contDiff.continuous.measurable.ennreal_ofReal.comp measurable_snd) (hM.comp hB)]
  apply withDensity_congr_ae
  have hP : ∀ᵐ z ∂μ.prod (volume : Measure (Space d)),peek j z.1=0 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun ((peek j).continuous.measurable.comp measurable_fst) measurable_const)).2
      ((retained_peek_zero j).mono fun R hR=>ae_of_all _ fun _=>hR)
  filter_upwards [hP] with z hz
  have hz' : readBlock j z.1.2=0 := hz
  have hE : (filled j z).1=z.1.1 := by change z.1.1+0=z.1.1; rw [add_zero]
  have hA : stdDensity (filled j z).2=(stdDensity z.1.2/stdDensity (0:Space d))*stdDensity z.2 :=
    density_factor j z.1.2 hz' z.2
  change ENNReal.ofReal (stdDensity z.2)*h (filled j z)=spareDensity j f z
  unfold h spareDensity sideScale
  rw [hE,hA,←ENNReal.ofReal_mul (stdDensity_pos z.2).le]
  congr 1
  field_simp [(stdDensity_pos z.2).ne',(stdDensity_pos z.1.1).ne',
    (stdDensity_pos z.1.2).ne',(stdDensity_pos (0:Space d)).ne']
end
end ColdStartV13.VisitRetainedDensitySplit
#print axioms ColdStartV13.VisitRetainedDensitySplit.split_density

namespace ColdStartV13.VisitPositiveNormalizedFibre
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 950000
variable {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]

def mass (γ : Measure E) (f : A×E→ℝ≥0∞) (a : A) :=
  ∫⁻ y,f (a,y) ∂γ

def fibre (γ : Measure E) [SFinite γ] (f : A×E→ℝ≥0∞) : Kernel A E :=
  (Kernel.const A γ).withDensity (fun a y=>(mass γ f a)⁻¹*f (a,y))

theorem mass_measurable (γ : Measure E) [SFinite γ] (f : A×E→ℝ≥0∞) (hf : Measurable f) :
    Measurable (mass γ f) := hf.lintegral_prod_right'

theorem fibre_measurable (γ : Measure E) [SFinite γ] (f : A×E→ℝ≥0∞) (hf : Measurable f) :
    Measurable (Function.uncurry (fun a y=>(mass γ f a)⁻¹*f (a,y))) :=
  ((mass_measurable γ f hf).inv.comp measurable_fst).mul hf

theorem fibre_apply (γ : Measure E) [SFinite γ] (f : A×E→ℝ≥0∞) (hf : Measurable f) (a : A) :
    fibre γ f a=γ.withDensity (fun y=>(mass γ f a)⁻¹*f (a,y)) := by
  unfold fibre
  rw [Kernel.withDensity_apply _ (fibre_measurable γ f hf),Kernel.const_apply]

theorem fibre_markov (γ : Measure E) [SFinite γ] (f : A×E→ℝ≥0∞) (hf : Measurable f)
    (h0 : ∀ a,mass γ f a≠0) (hFin : ∀ a,mass γ f a≠⊤) :
    IsMarkovKernel (fibre γ f) := by
  refine ⟨fun a=>⟨?_⟩⟩
  rw [fibre_apply γ f hf,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hmA : Measurable (fun x : E=>f (a,x)) := hf.comp measurable_prodMk_left
  calc
    _ = (mass γ f a)⁻¹*mass γ f a := lintegral_const_mul _ hmA
    _ = 1 := ENNReal.inv_mul_cancel (h0 a) (hFin a)

theorem disintegration_identity (μ : Measure A) [SFinite μ] (γ : Measure E) [SFinite γ]
    (f : A×E→ℝ≥0∞) (hf : Measurable f) (h0 : ∀ a,mass γ f a≠0) (hFin : ∀ a,mass γ f a≠⊤) :
    (μ.prod γ).withDensity f=(μ.withDensity (mass γ f)) ⊗ₘ fibre γ f := by
  let : IsMarkovKernel (fibre γ f) := fibre_markov γ f hf h0 hFin
  let : IsSFiniteKernel ((Kernel.const A γ).withDensity (fun a y=>(mass γ f a)⁻¹*f (a,y))) := by
    change IsSFiniteKernel (fibre γ f)
    infer_instance
  have h := Measure.withDensity_compProd_withDensity (μ:=μ) (κ:=Kernel.const A γ)
    (mass_measurable γ f hf) (fibre_measurable γ f hf)
  rw [Measure.compProd_const] at h
  refine Eq.trans ?_ h.symm
  congr 1
  funext z
  rw [←mul_assoc,ENNReal.mul_inv_cancel (h0 z.1) (hFin z.1),one_mul]

/-- Exact fibre density of an actual disintegrated physical side law.
The conditional normalization is retained-only, hence disappears from
every X and spare derivative of the logarithmic density. -/
theorem actual_kernel [StandardBorelSpace E] [Nonempty E]
    (μ : Measure A) [SFinite μ] (γ : Measure E) [SFinite γ]
    (f : A×E→ℝ≥0∞) (hf : Measurable f) (h0 : ∀ a,mass γ f a≠0) (hFin : ∀ a,mass γ f a≠⊤)
    (ν : Measure A) [IsProbabilityMeasure ν] (K : Kernel A E) [IsMarkovKernel K]
    (h : ν ⊗ₘ K = (μ.prod γ).withDensity f) :
    ν=μ.withDensity (mass γ f) ∧ ∀ᵐ a ∂ν,
      K a=γ.withDensity (fun y=>(mass γ f a)⁻¹*f (a,y)) := by
  let J := fibre γ f
  let : IsMarkovKernel J := fibre_markov γ f hf h0 hFin
  have hE : ν ⊗ₘ K = (μ.withDensity (mass γ f)) ⊗ₘ J := h.trans (disintegration_identity μ γ f hf h0 hFin)
  let σ := μ.withDensity (mass γ f)
  have hs : σ = ν := by
    have h' := congrArg Measure.fst hE.symm
    have hsFinite : SFinite σ := by infer_instance
    simpa only [Measure.fst_compProd] using h'
  change ν=σ ∧ _
  refine ⟨hs.symm,?_⟩
  change ν ⊗ₘ K = σ ⊗ₘ J at hE
  rw [hs] at hE
  have h1 := ProbabilityTheory.condKernel_compProd ν K
  have hE2 : ν ⊗ₘ K = (ν ⊗ₘ K).fst ⊗ₘ J := by simpa only [Measure.fst_compProd] using hE
  have h2 : ∀ᵐ a ∂ν, J a = (ν ⊗ₘ K).condKernel a := by
    simpa only [Measure.fst_compProd] using (ProbabilityTheory.eq_condKernel_of_measure_eq_compProd J hE2)
  filter_upwards [h1,h2] with a hKa hJa
  exact hKa.symm.trans (hJa.symm.trans (fibre_apply γ f hf a))
end
end ColdStartV13.VisitPositiveNormalizedFibre
#print axioms ColdStartV13.VisitPositiveNormalizedFibre.actual_kernel

namespace ColdStartV13.VisitCanonicalFibreScale
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.VisitPositiveNormalizedFibre
noncomputable section
set_option maxHeartbeats 600000

theorem cancel_factor {a z : ℝ≥0∞} (ha : a≠0) (hA : a≠⊤) (hz : z≠0) (hZ : z≠⊤) (f : ℝ≥0∞) :
    (a*z)⁻¹*(a*f)=z⁻¹*f := by
  have he : a*f=(a*z)*(z⁻¹*f) := by
    rw [mul_assoc a z,←mul_assoc z,ENNReal.mul_inv_cancel hz hZ,one_mul]
  conv_lhs => rw [he,←mul_assoc,ENNReal.inv_mul_cancel (mul_ne_zero ha hz) (ENNReal.mul_ne_top hA hZ),one_mul]

/-- A positive finite density factor depending solely on retained data
does not alter the genuine normalized spare kernel. -/
theorem factor {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (γ : Measure E) [SFinite γ] (f g : A×E→ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (a : A) (c : ℝ≥0∞) (hc : c≠0) (hC : c≠⊤)
    (h0 : mass γ f a≠0) (hFin : mass γ f a≠⊤)
    (h : ∀ y,g (a,y)=c*f (a,y)) :
    fibre γ g a = fibre γ f a := by
  have hM : mass γ g a=c*mass γ f a := by
    unfold mass
    simp_rw [h]
    exact lintegral_const_mul _ (hf.comp measurable_prodMk_left)
  rw [fibre_apply γ g hg a,fibre_apply γ f hf a,hM]
  congr 1
  funext y
  rw [h,cancel_factor hc hC h0 hFin]
end
end ColdStartV13.VisitCanonicalFibreScale
#print axioms ColdStartV13.VisitCanonicalFibreScale.factor

namespace ColdStartV13.VisitNativeFibreMass
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitRetainedGaussianSplit ColdStartV13.VisitSideReferenceExact ColdStartV13.VisitRetainedDensitySplit
open ColdStartV13.VisitPositiveNormalizedFibre ColdStartV13.VisitCanonicalFibreScale
noncomputable section
set_option maxHeartbeats 1150000

theorem gauss_integrable {d : ℕ} {b : ℝ} (hb : 0<b) :
    Integrable (fun s : Space d=>Real.exp (-b*‖s‖^2)) (volume : Measure (Space d)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b:=(b:ℂ)) (by simpa using hb) 0 (0:Space d)
  have hr := Complex.reCLM.integrable_comp h
  simpa only [ContinuousLinearMap.coe_comp,Function.comp_apply,Complex.reCLM_apply,
    zero_mul,add_zero,←Complex.ofReal_pow,←Complex.ofReal_neg,←Complex.ofReal_mul,Complex.exp_ofReal_re] using hr

theorem fibre_integrable {d n : ℕ} (j : Fin n) (f : State d n→ℝ) (hf : Measurable f) (hP : ∀x,0<f x)
    {C b : ℝ} (hC : 0<C) (hb : 0<b) (h : ∀x,f x≤C*Real.exp (-b*‖x‖^2)) (R : State d n) :
    Integrable (fun s=>f (filled j (R,s))) (volume : Measure (Space d)) := by
  let A := C*Real.exp (b*‖R.2‖^2)
  refine ((gauss_integrable (d:=d) (b:=b/2) (by positivity)).const_mul A).mono'
    ((hf.comp ((filled_cont j).comp (continuous_const.prodMk continuous_id)).measurable).aestronglyMeasurable)
    (ae_of_all _ fun s=>?_ )
  rw [Real.norm_of_nonneg (hP _).le]
  have hn : ‖(atom j s).2‖=‖s‖ := by
    nlinarith [atom_norm_sq j s,norm_nonneg (atom j s).2,norm_nonneg s,
      sq_nonneg (‖(atom j s).2‖-‖s‖)]
  have hs : ‖s‖≤‖filled j (R,s)‖+‖R.2‖ := by
    have hnorm := norm_sub_le (filled j (R,s)).2 R.2
    have hE : (filled j (R,s)).2 - R.2=(atom j s).2 := by
      change R.2+(atom j s).2-R.2=_
      abel
    rw [hE,hn] at hnorm
    exact hnorm.trans (add_le_add (norm_snd_le (filled j (R,s))) le_rfl)
  have hs₂ : ‖s‖^2≤2*(‖filled j (R,s)‖^2+‖R.2‖^2) := by
    have hsq := pow_le_pow_left₀ (norm_nonneg s) hs 2
    nlinarith [sq_nonneg (‖filled j (R,s)‖-‖R.2‖)]
  refine (h _).trans ?_
  change C*Real.exp (-b*‖filled j (R,s)‖^2) ≤ A*Real.exp (-(b/2)*‖s‖^2)
  unfold A
  rw [mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hs₂ hb.le]

theorem density_masses {d n : ℕ} (j : Fin n) (f : State d n→ℝ) (hf : Measurable f) (hP : ∀x,0<f x)
    {C b : ℝ} (hC : 0<C) (hb : 0<b) (h : ∀x,f x≤C*Real.exp (-b*‖x‖^2)) (R : State d n) :
    let q := fun z : State d n×Space d=>ENNReal.ofReal (f (filled j z))
    mass volume q R≠0 ∧ mass volume q R≠⊤ := by
  intro q
  have hM : Measurable (fun s=>q (R,s)) :=
    ENNReal.measurable_ofReal.comp (hf.comp ((filled_cont j).measurable.comp measurable_prodMk_left))
  refine ⟨?_,?_⟩
  · intro hz
    have he := (lintegral_eq_zero_iff (μ:=(volume : Measure (Space d))) hM).1 hz
    obtain ⟨s,hs⟩ := he.exists
    exact (ENNReal.ofReal_pos.mpr (hP (filled j (R,s)))).ne' hs
  · have hI := (fibre_integrable j f hf hP hC hb h R).hasFiniteIntegral.ne
    simp_rw [Real.enorm_eq_ofReal (hP _).le] at hI
    exact hI

end
end ColdStartV13.VisitNativeFibreMass
#print axioms ColdStartV13.VisitNativeFibreMass.density_masses

namespace ColdStartV13.VisitCanonicalLatentObservation
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitPhysicalSourceKernels ColdStartV13.VisitParametricRetainedMap
open ColdStartV13.VisitMomentumRegression ColdStartV13.RetainedWarmLikelihood ColdStartV13.VisitNativeSideFibres
open scoped MeasureTheory ProbabilityTheory
noncomputable section
set_option maxHeartbeats 800000
variable {A : Type*} [MeasurableSpace A] {d : ℕ}

def observeKernel (P : Kernel A (Space d)) (β : ℝ) : Kernel A (Space d) :=
  retainingMap (P.prod (Kernel.const A (stdGaussian (Space d))))
    (fun z : A×(Space d×Space d)=>β • z.2.1+Real.sqrt (1-β^2) • z.2.2)

theorem observeKernel_apply (P : Kernel A (Space d)) [IsMarkovKernel P] (β : ℝ) (a : A) :
    observeKernel P β a=retainedLaw (P a) β := by
  have hm : Measurable (fun z : A×(Space d×Space d)=>β • z.2.1+Real.sqrt (1-β^2) • z.2.2) := by fun_prop
  rw [observeKernel,retainingMap_apply _ hm,Kernel.prod_apply,Kernel.const_apply]
  rfl

theorem observeKernel_markov (P : Kernel A (Space d)) [IsMarkovKernel P] (β : ℝ) :
    IsMarkovKernel (observeKernel P β) := by
  unfold observeKernel
  exact retainingMap_markov _ (by fun_prop)

theorem actual_transport (ν : Measure A) [IsProbabilityMeasure ν]
    (K : Kernel A (Space d)) [IsMarkovKernel K] {c : ℝ} (hc : c<1) (m : A→Space d) (hm : Measurable m)
    (P : Kernel A (Space d)) [IsMarkovKernel P]
    (hP : ∀ᵐ a ∂ν, P a=sourceSparePrior K (fun _=>c) m a) (p : ℝ) :
    ν ⊗ₘ sourceSpareKernel K (fun _=>c) m p = ν ⊗ₘ observeKernel P (absoluteGain c p) := by
  let : IsMarkovKernel (sourceSpareKernel K (fun _=>c) m p) := sourceSpareKernel_markov K measurable_const hm p
  let : IsMarkovKernel (observeKernel P (absoluteGain c p)) := observeKernel_markov P _
  let : IsMarkovKernel (sourceSparePrior K (fun _=>c) m) := sourceSparePrior_markov K measurable_const hm
  apply Measure.compProd_congr
  filter_upwards [hP] with a ha
  rw [sourceSpareKernel_apply K (c:=fun _=>c) measurable_const hm p a hc,
    observeKernel_apply,physical_law_is_absolute_observation,ha]
  rfl

theorem side {n : ℕ} (ν : Measure (State d n)) [IsProbabilityMeasure ν]
    (P : Kernel (State d n) (Space d)) [IsMarkovKernel P] (β : ℝ) :
    let R := retainedSwap ν
    letI := retainedSwap_prob ν
    let Q := sideSpareKernel P
    letI := sideSpareKernel_markov P
    (ν ⊗ₘ observeKernel P β).map VisitNativeSideCoupling.side =
      R.fst ⊗ₘ (R.condKernel ⊗ₖ observeKernel Q β) := by
  intro R Q
  let : IsProbabilityMeasure R := retainedSwap_prob ν
  let : IsMarkovKernel Q := sideSpareKernel_markov P
  let : IsMarkovKernel (observeKernel P β) := observeKernel_markov P β
  let : IsMarkovKernel (observeKernel Q β) := observeKernel_markov Q β
  have he : sideSpareKernel (observeKernel P β)=observeKernel Q β := by
    ext a s hs
    have h := observeKernel_apply P β (Prod.swap a)
    rw [show sideSpareKernel (observeKernel P β) a = observeKernel P β (Prod.swap a) from rfl,
      h,observeKernel_apply]
    rfl
  rw [actual_factor ν (observeKernel P β),he]
end
end ColdStartV13.VisitCanonicalLatentObservation
#print axioms ColdStartV13.VisitCanonicalLatentObservation.actual_transport
#print axioms ColdStartV13.VisitCanonicalLatentObservation.side

namespace ColdStartV13.VisitNativeCanonicalFibre
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory
open ColdStartV13.VisitNativeFibreMass ColdStartV13.VisitNativeUnitSparePrior ColdStartV13.VisitNativeUnitTameDensity
open ColdStartV13.VisitCanonicalLatentObservation ColdStartV13.VisitRetainedDensitySplit ColdStartV13.VisitCanonicalFibreScale
open ColdStartV13.VisitPositiveNormalizedFibre ColdStartV13.VisitRetainedGaussianSplit ColdStartV13.VisitActualRetainedSource
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitFiniteGaussianProjection
open ColdStartV13.VisitGaussianChartTransport ColdStartV13.VisitStackPriceCalculus ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.VisitPhysicalSourceKernels ColdStartV13.VisitMomentumRegression
open ColdStartV13.VisitController ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree
noncomputable section
set_option maxHeartbeats 1550000

def canonicalSpare {d n : ℕ} (j : Fin n) (f : State d n→ℝ) : Kernel (State d n) (Space d) :=
  fibre volume (fun z=>ENNReal.ofReal (f (filled j z)))

theorem canonicalSpare_markov {d n : ℕ} (j : Fin n) (f : State d n→ℝ)
    (hf : Measurable f) (hP : ∀x,0<f x) {C b : ℝ} (hC : 0<C) (hb : 0<b)
    (h : ∀x,f x≤C*Real.exp (-b*‖x‖^2)) :
    IsMarkovKernel (canonicalSpare j f) := by
  have hQ : Measurable (fun z : State d n×Space d=>ENNReal.ofReal (f (filled j z))) :=
    (hf.comp (filled_cont j).measurable).ennreal_ofReal
  exact fibre_markov volume _ hQ
    (fun a=>(density_masses j f hf hP hC hb h a).1) (fun a=>(density_masses j f hf hP hC hb h a).2)

theorem normalized {d n : ℕ} (ν : Measure (State d n)) [IsProbabilityMeasure ν]
    (J : Kernel (State d n) (Space d)) [IsMarkovKernel J]
    (j : Fin n) (f : State d n→ℝ) (hf : Measurable f) (hP : ∀x,0<f x)
    {C b : ℝ} (hC : 0<C) (hb : 0<b) (h : ∀x,f x≤C*Real.exp (-b*‖x‖^2))
    (hLaw : (densityLaw (vol d n) f).map (split j)=ν ⊗ₘ J) :
    ν=(retainedBase j).withDensity (mass volume (spareDensity j f)) ∧
      ∀ᵐ R ∂ν,J R=canonicalSpare j f R := by
  let γ := (volume : Measure (Space d))
  let q := fun z : State d n×Space d=>ENNReal.ofReal (f (filled j z))
  let g := spareDensity j f
  let μ := retainedBase (d:=d) j
  let c := fun R : State d n=>ENNReal.ofReal ((sideScale R)⁻¹)
  have hc (R : State d n) : c R≠0 := (ENNReal.ofReal_pos.2 (inv_pos.2 (sideScale_pos R))).ne'
  have hC' (R : State d n) : c R≠⊤ := ENNReal.ofReal_ne_top
  have hq : Measurable q := (hf.comp (filled_cont j).measurable).ennreal_ofReal
  have hg : Measurable g := spareDensity_measurable j f hf
  have hFactor (R : State d n) (y : Space d) : g (R,y)=c R*q (R,y) := by
    change ENNReal.ofReal (f (filled j (R,y))/sideScale R)=ENNReal.ofReal ((sideScale R)⁻¹)*ENNReal.ofReal (f (filled j (R,y)))
    rw [←ENNReal.ofReal_mul (inv_nonneg.2 (sideScale_pos R).le),div_eq_mul_inv,mul_comm]
  have hMass (R : State d n) : mass γ g R=c R*mass γ q R := by
    unfold mass
    simp_rw [hFactor R]
    exact lintegral_const_mul _ (hq.comp measurable_prodMk_left)
  have h0 (R : State d n) : mass γ g R≠0 := by
    rw [hMass]
    exact mul_ne_zero (hc R) (density_masses j f hf hP hC hb h R).1
  have hFin (R : State d n) : mass γ g R≠⊤ := by
    rw [hMass]
    exact ENNReal.mul_ne_top (hC' R) (density_masses j f hf hP hC hb h R).2
  have h' := actual_kernel μ γ g hg h0 hFin ν J
    (hLaw.symm.trans (VisitRetainedDensitySplit.split_density j f hf))
  refine ⟨h'.1,?_⟩
  filter_upwards [h'.2] with R hR
  change J R=fibre γ q R
  rw [hR,←fibre_apply γ g hg R]
  exact factor γ q g hq hg R (c R) (hc R) (hC' R)
    (density_masses j f hf hP hC hb h R).1 (density_masses j f hf hP hC hb h R).2 (hFactor R)

/-- One actual beta=1 tame conditional density canonically selects the
spare prior for every admitted lower precision of the literal chart. -/
theorem actual {grid rows d : ℕ} {q L : ℝ} (F : Frame rows q L (Space d)) (depth : ℕ) {ξ : ℝ}
    (hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (hg : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ) (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1)
    (C : State d ((paddedRows grid H nw g₁ g₂).length+1)≃State d ((paddedRows grid H nw g₁ g₂).length+1))
    (hC : ContDiff ℝ 3 C) (hI : ContDiff ℝ 3 C.symm) (hPC : Priced C) (hPI : Priced C.symm)
    (hs : ∀ x,peek (Fin.last _) (C x)=peek (Fin.last _) x)
    (ht : ∀ x u,C (x+atom (Fin.last _) u)=C x+atom (Fin.last _) u) :
    let n := (paddedRows grid H nw g₁ g₂).length
    let j := Fin.last n
    let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let c := ∑i,(η i)^2
    ∃ f : State d (n+1)→ℝ, ∃ ν : Measure (State d (n+1)),
      IsProbabilityMeasure ν ∧ IsMarkovKernel (canonicalSpare j f) ∧
      (inputLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ).map C = densityLaw (vol d (n+1)) f ∧
      ContDiff ℝ 2 f ∧ TameRatio f 1 ∧
      ν=(retainedBase j).withDensity (mass volume (spareDensity j f)) ∧
      ∀ {p : ℝ}, 10≤p →
        ((rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p).map C).map (split j) =
          ν ⊗ₘ observeKernel (canonicalSpare j f) (absoluteGain c p) := by
  intro n j η c
  have hRaw := raw F depth hξ history jstep H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁
  obtain ⟨f,hF,hCf,hTf⟩ := observed _ C hC hI hPC hPI hRaw
  obtain ⟨ν,K,hν,hK,hUnit,hFinite⟩ := VisitNativeUnitSparePrior.actual F depth ξ history jstep H nw time hg
    g₁ g₂ paths ζ hζ₀ hζ₁ C hC.continuous hI.continuous hs ht
  let : IsProbabilityMeasure ν := hν
  let : IsMarkovKernel K := hK
  have hc₁ : c<1 := by
    have hh : c≤1/128 := (reduced_mass _ ζ hζ₀ hζ₁).trans (paddedCoeff_mass grid H nw hg g₁ g₂)
    linarith
  let m := contraction η ∘ C.symm
  have hm : Measurable m := (contraction η).continuous.measurable.comp hI.continuous.measurable
  let T := sourceSparePrior K (fun _=>c) m
  let : IsMarkovKernel T := sourceSparePrior_markov K measurable_const hm
  have hTf' := hTf
  obtain ⟨_,A,L,b,d',D',hA,hL,hb,hd',_,hUpper,hLower,_⟩ := hTf
  have hP (y : State d (n+1)) : 0<f y := (mul_pos hL (Real.exp_pos _)).trans_le (hLower y)
  have hM := canonicalSpare_markov j f hCf.continuous.measurable hP hA hb hUpper
  let : IsMarkovKernel (canonicalSpare j f) := hM
  have hD : (densityLaw (vol d (n+1)) f).map (split j)=ν ⊗ₘ T := by
    rw [←hF]
    exact hUnit
  have he := normalized ν T j f hCf.continuous.measurable hP hA hb hUpper hD
  refine ⟨f,ν,hν,hM,hF,hCf,hTf',he.1,?_⟩
  intro p hp
  exact (hFinite hp).trans (actual_transport ν K hc₁ m hm (canonicalSpare j f) (he.2.mono (fun _ h=>h.symm)) p)

end
end ColdStartV13.VisitNativeCanonicalFibre
#print axioms ColdStartV13.VisitNativeCanonicalFibre.normalized

#print axioms ColdStartV13.VisitNativeCanonicalFibre.actual

namespace ColdStartV13.VisitNativeSidePositionMarginal
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.VisitNativeCanonicalFibre ColdStartV13.VisitPositiveNormalizedFibre
open ColdStartV13.VisitNativeSideFibres ColdStartV13.VisitRetainedDensitySplit
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitNativeRetainedAffine ColdStartV13.VisitSideGaussianReference
open ColdStartV13.VisitRetainedGaussianSplit ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical
open ColdStartV13.RelativeDeBruijn
noncomputable section
set_option maxHeartbeats 1150000
variable {d n : ℕ}
def sourceRowMass (j : Fin n) (f : State d n→ℝ) (R : State d n) : ℝ≥0∞ :=
  mass volume (fun z=>ENNReal.ofReal (f (filled j z))) R

def positionLikelihood (j : Fin n) (f : State d n→ℝ) (z : ArraySpace n d×Space d) : ℝ≥0∞ :=
  ENNReal.ofReal ((stdDensity z.1/stdDensity (0:Space d))⁻¹) * sourceRowMass j f (z.2,z.1)

theorem retained_eq {d n : ℕ} (j : Fin n) :
    retainedBase (d:=d) j=(stdGaussian (Space d)).prod (baseSide (d:=d) j) := by
  let μ := stdGaussian (ArraySpace n d)
  let U := remainder (lift (d:=d) (basis j))
  change ((stdGaussian (Space d)).prod μ).map (erase j) =
    (stdGaussian (Space d)).prod (μ.map U)
  rw [show erase (d:=d) j=Prod.map id U from funext (erase_as_rem j),
    ←Measure.map_prod_map _ _ measurable_id U.continuous.measurable,Measure.map_id]

theorem marginal {d n : ℕ} (j : Fin n) (f : State d n→ℝ) (hf : Measurable f)
    (ν : Measure (State d n)) (hν : ν=(retainedBase j).withDensity (mass volume (spareDensity j f))) :
    retainedSwap ν =
      ((baseSide j).prod (volume : Measure (Space d))).withDensity (positionLikelihood j f) := by
  let S := MeasurableEquiv.prodComm (α:=Space d) (β:=ArraySpace n d)
  let G := mass (volume : Measure (Space d)) (spareDensity j f)
  have hG : Measurable G := mass_measurable volume _ (spareDensity_measurable j f hf)
  change ν.map S=_
  rw [hν,map_density_leftInverse _ S S.symm S.measurable S.symm.measurable S.left_inv G hG,retained_eq,
    show (((stdGaussian (Space d)).prod (baseSide j)).map S)=(baseSide j).prod (stdGaussian (Space d)) from
      Measure.prod_swap,
    stdGaussian_eq_densityLaw]
  change (((baseSide j).prod ((volume : Measure (Space d)).withDensity (fun s : Space d=>ENNReal.ofReal (stdDensity s)))).withDensity
    (G ∘ S.symm))=_
  rw [prod_withDensity_right (g:=fun s : Space d=>ENNReal.ofReal (stdDensity s)) (stdDensity_contDiff.continuous.measurable.ennreal_ofReal),
    ←withDensity_mul _ (f:=fun z : ArraySpace n d×Space d=>ENNReal.ofReal (stdDensity z.2))
      (stdDensity_contDiff.continuous.measurable.ennreal_ofReal.comp measurable_snd)
      (hG.comp S.symm.measurable)]
  congr 1
  funext z
  change ENNReal.ofReal (stdDensity z.2)*G (z.2,z.1)=positionLikelihood j f z
  have hM : G (z.2,z.1)=ENNReal.ofReal ((sideScale (z.2,z.1))⁻¹)*sourceRowMass j f (z.2,z.1) := by
    unfold G mass sourceRowMass spareDensity
    simp_rw [div_eq_mul_inv,mul_comm (f (filled j _)),ENNReal.ofReal_mul (inv_nonneg.2 (sideScale_pos _).le)]
    exact lintegral_const_mul _ ((hf.comp ((filled_cont j).measurable.comp measurable_prodMk_left)).ennreal_ofReal)
  rw [hM,←mul_assoc,←ENNReal.ofReal_mul (stdDensity_pos z.2).le]
  unfold sideScale positionLikelihood
  congr 2
  field_simp [(stdDensity_pos z.1).ne',(stdDensity_pos z.2).ne',(stdDensity_pos (0:Space d)).ne']
end
end ColdStartV13.VisitNativeSidePositionMarginal
#print axioms ColdStartV13.VisitNativeSidePositionMarginal.marginal

namespace ColdStartV13.VisitActualNativeSideHaar
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.VisitNativeSideCoupling ColdStartV13.VisitSideGaussianReference ColdStartV13.VisitRetainedDensitySplit ColdStartV13.VisitRetainedGaussianSplit
open ColdStartV13.VisitNativeSidePositionMarginal ColdStartV13.VisitActualRetainedSource
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitComplementDensity ColdStartV13.RelativeDeBruijn
noncomputable section
set_option maxHeartbeats 1300000

def unside {d n : ℕ} (z : ArraySpace n d×(Space d×Space d)) : State d n×Space d :=
  ((z.2.1,z.1),z.2.2)

theorem unside_measurable {d n : ℕ} : Measurable (unside (d:=d) (n:=n)) := by unfold unside; fun_prop

theorem side_base {d n : ℕ} (j : Fin n) :
    let γ := stdGaussian (Space d)
    let V := (volume : Measure (Space d))
    (((retainedBase j).prod V).map side) = (baseSide j).prod (γ.prod V) := by
  intro γ V
  let τ := baseSide (d:=d) j
  let U : (ArraySpace n d×Space d)×Space d≃ᵐ ArraySpace n d×(Space d×Space d) :=
    MeasurableEquiv.prodAssoc
  let e : Space d×ArraySpace n d≃ᵐ ArraySpace n d×Space d := MeasurableEquiv.prodComm
  rw [retained_eq,show side (d:=d) (n:=n)=U ∘ Prod.map e id from rfl,
    ←Measure.map_map U.measurable (e.measurable.prodMap measurable_id),
    ←Measure.map_prod_map _ V e.measurable measurable_id,Measure.map_id]
  change ((((γ.prod τ).map Prod.swap).prod V).map U) = _
  rw [Measure.prod_swap]
  exact (measurePreserving_prodAssoc τ γ V).map_eq

/-- Splitting the retained array side from (X,spare) gives its actual
positive Haar density, up to a purely side-dependent Gaussian weight.
This normalization will cancel in the true conditional law. -/
theorem actual {d n : ℕ} (j : Fin n) (f : State d n→ℝ) (hf : Measurable f) :
    let V := (volume : Measure (Space d))
    let g := fun z : ArraySpace n d×(Space d×Space d)=>
      ENNReal.ofReal (f (rejoin j z)/(stdDensity z.1/stdDensity (0:Space d)))
    (((densityLaw (vol d n) f).map (split j)).map side) =
      ((baseSide j).prod (V.prod V)).withDensity g := by
  intro V g
  let τ := baseSide (d:=d) j
  let γ := stdGaussian (Space d)
  let μ := (retainedBase (d:=d) j).prod V
  let G := spareDensity j f
  have hG : Measurable G := spareDensity_measurable j f hf
  have hW : Measurable (fun s : Space d=>ENNReal.ofReal (stdDensity s)) :=
    stdDensity_contDiff.continuous.measurable.ennreal_ofReal
  rw [VisitRetainedDensitySplit.split_density j f hf,
    map_density_leftInverse μ side unside side_measurable unside_measurable (fun _=>rfl) G hG,
    side_base]
  change (τ.prod (γ.prod V)).withDensity (G ∘ unside) = _
  rw [show γ=V.withDensity (fun s=>ENNReal.ofReal (stdDensity s)) from stdGaussian_eq_densityLaw,
    prod_withDensity_left (f:=fun s : Space d=>ENNReal.ofReal (stdDensity s)) hW,
    prod_withDensity_right (g:=fun z : Space d×Space d=>ENNReal.ofReal (stdDensity z.1)) (hW.comp measurable_fst),
    ←withDensity_mul _ (f:=fun z : ArraySpace n d×(Space d×Space d)=>ENNReal.ofReal (stdDensity z.2.1))
      ((hW.comp measurable_fst).comp measurable_snd) (hG.comp unside_measurable)]
  congr 1
  funext z
  let b := stdDensity z.1/stdDensity (0:Space d)
  have hb : 0<b := div_pos (stdDensity_pos _) (stdDensity_pos _)
  change ENNReal.ofReal (stdDensity z.2.1) *
    ENNReal.ofReal (f (rejoin j z)/(stdDensity z.2.1*b)) = ENNReal.ofReal (f (rejoin j z)/b)
  rw [←ENNReal.ofReal_mul (stdDensity_pos z.2.1).le]
  congr 1
  field_simp [(stdDensity_pos z.2.1).ne',hb.ne']
end
end ColdStartV13.VisitActualNativeSideHaar
#print axioms ColdStartV13.VisitActualNativeSideHaar.actual

namespace ColdStartV13.VisitCanonicalSideConvolution
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitNativeFibreMass ColdStartV13.VisitSideReferenceExact ColdStartV13.VisitRetainedGaussianSplit
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeTraceRead
open ColdStartV13.HeatEquation
noncomputable section
set_option maxHeartbeats 1000000
variable {d n : ℕ}

def heatSide (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ) (β r : ℝ)
    (xy : Space d×Space d) :=
  ∫ s,f (filled j ((xy.1,a),s))*weight r xy.2 (β • s)

/-- An everywhere continuous version of the unnormalized finite gain
spare fibre, obtained from the canonical positive unattenuated density.
No smoothness of an arbitrary conditional kernel version is assumed. -/
theorem continuous_heatSide (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ)
    (hf : Continuous f) (hp : ∀ x,0<f x)
    {C b r : ℝ} (hC : 0<C) (hb : 0<b) (hr : 0<r)
    (hG : ∀x,f x≤C*Real.exp (-b*‖x‖^2)) (β : ℝ) :
    Continuous (heatSide j a f β r) := by
  let A := C*Real.exp (b*‖a‖^2)
  have hD : Integrable (fun s : Space d=>A*Real.exp (-(b/2)*‖s‖^2)) volume :=
    (gauss_integrable (b:=b/2) (by positivity)).const_mul A
  unfold heatSide
  refine continuous_of_dominated ?_ ?_ hD ?_
  · intro xy
    apply Continuous.aestronglyMeasurable
    exact (hf.comp ((filled_cont j).comp (continuous_const.prodMk continuous_id))).mul (by unfold weight; fun_prop)
  · intro xy
    refine ae_of_all _ fun s=>?_
    let z := filled j ((xy.1,a),s)
    have hN : ‖s‖≤‖z‖+‖a‖ := by
      have h := norm_sub_le z.2 a
      have he : z.2-a=(atom j s).2 := by change a+(atom j s).2-a=_; abel
      have hNorm : ‖(atom j s).2‖=‖s‖ := by
        nlinarith [atom_norm_sq j s,norm_nonneg (atom j s).2,norm_nonneg s]
      rw [he,hNorm] at h
      exact h.trans (add_le_add (norm_snd_le z) le_rfl)
    have hN₂ : ‖s‖^2≤2*(‖z‖^2+‖a‖^2) := by
      have hh := pow_le_pow_left₀ (norm_nonneg s) hN 2
      nlinarith [sq_nonneg (‖z‖-‖a‖)]
    have hw₀ : 0≤weight r xy.2 (β • s) := Real.exp_nonneg _
    have hw₁ : weight r xy.2 (β • s)≤1 := by
      unfold weight
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    change ‖f z * weight r xy.2 (β • s)‖≤A*Real.exp (-(b/2)*‖s‖^2)
    rw [Real.norm_of_nonneg (mul_nonneg (hp z).le hw₀)]
    refine (mul_le_of_le_one_right (hp z).le hw₁).trans ((hG z).trans ?_)
    unfold A
    rw [mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hN₂ hb.le])) hC.le
  · refine ae_of_all _ fun s=>?_
    exact (hf.comp ((filled_cont j).comp ((continuous_fst.prodMk continuous_const).prodMk continuous_const))).mul
      (by unfold weight; fun_prop)
end
end ColdStartV13.VisitCanonicalSideConvolution
#print axioms ColdStartV13.VisitCanonicalSideConvolution.continuous_heatSide

namespace ColdStartV13.VisitCanonicalSideRowMass
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitNativeFibreMass ColdStartV13.VisitCanonicalSideConvolution ColdStartV13.VisitRetainedGaussianSplit
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitSideReferenceExact ColdStartV13.HeatEquation
noncomputable section
set_option maxHeartbeats 1000000
variable {d n : ℕ}

def rowMass (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ) (x : Space d) :=
  ∫ s, f (filled j ((x,a),s))

theorem rowMass_eq (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ) (x : Space d) :
    rowMass j a f x = heatSide j a f 0 1 (x,0) := by
  unfold rowMass heatSide weight
  simp

theorem rowMass_continuous (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ)
    (hf : Continuous f) (hp : ∀z,0<f z) {C b : ℝ} (hC : 0<C) (hb : 0<b)
    (h : ∀z,f z≤C*Real.exp (-b*‖z‖^2)) : Continuous (rowMass j a f) := by
  have hc := continuous_heatSide j a f hf hp hC hb (zero_lt_one) h 0
  rw [show rowMass j a f = (fun z=>heatSide j a f 0 1 z) ∘ (fun x=>(x,0)) from
    funext (rowMass_eq j a f)]
  exact hc.comp (continuous_id.prodMk continuous_const)

theorem rowMass_pos (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ)
    (hf : Continuous f) (hp : ∀z,0<f z) {C b : ℝ} (hC : 0<C) (hb : 0<b)
    (h : ∀z,f z≤C*Real.exp (-b*‖z‖^2)) (x : Space d) : 0<rowMass j a f x := by
  exact integral_pos_of_integrable_nonneg_nonzero (x:=(0:Space d))
    (hf.comp ((filled_cont j).comp (continuous_const.prodMk continuous_id)))
    (fibre_integrable j f hf.measurable hp hC hb h (x,a))
    (fun y=>(hp _).le) (hp _).ne'

theorem rowMass_integrable (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ)
    (hf : Continuous f) (hp : ∀z,0<f z) {C b : ℝ} (hC : 0<C) (hb : 0<b)
    (h : ∀z,f z≤C*Real.exp (-b*‖z‖^2)) : Integrable (rowMass j a f) volume := by
  let Q := fun s : Space d=>Real.exp (-(b/4)*‖s‖^2)
  let T := C*Real.exp ((b/2)*‖a‖^2)*(∫ s,Q s)
  have hQI : Integrable Q volume := gauss_integrable (b:=b/4) (by positivity)
  refine ((gauss_integrable (b:=b/2) (by positivity)).const_mul T).mono'
    (rowMass_continuous j a f hf hp hC hb h).stronglyMeasurable.aestronglyMeasurable (ae_of_all _ fun x=>?_ )
  rw [Real.norm_of_nonneg (rowMass_pos j a f hf hp hC hb h x).le]
  let sC := C*Real.exp ((b/2)*‖a‖^2)*Real.exp (-(b/2)*‖x‖^2)
  have hfI := fibre_integrable j f hf.measurable hp hC hb h (x,a)
  have hB (s : Space d) : f (filled j ((x,a),s))≤sC*Q s := by
    let z := filled j ((x,a),s)
    have hx : ‖x‖≤‖z‖ := by
      have e : z.1=x := by change x+0=x; rw [add_zero]
      rw [←e]
      exact norm_fst_le z
    have hN : ‖s‖≤‖z‖+‖a‖ := by
      have hN := norm_sub_le z.2 a
      have he : z.2-a=(atom j s).2 := by change a+(atom j s).2-a=_; abel
      have hNorm : ‖(atom j s).2‖=‖s‖ := by nlinarith [atom_norm_sq j s,norm_nonneg (atom j s).2,norm_nonneg s]
      rw [he,hNorm] at hN
      exact hN.trans (add_le_add (norm_snd_le z) le_rfl)
    have hN₂ : ‖s‖^2≤2*(‖z‖^2+‖a‖^2) := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg s) hN 2,sq_nonneg (‖z‖-‖a‖)]
    refine (h z).trans ?_
    unfold sC Q
    simp only [mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      nlinarith [mul_le_mul_of_nonneg_left hN₂ hb.le,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx 2) hb.le])) hC.le
  have hM := integral_mono hfI (hQI.const_mul sC) hB
  rw [integral_const_mul] at hM
  change (∫ s,f (filled j ((x,a),s)))≤_
  refine hM.trans_eq ?_
  unfold sC T
  ring
end
end ColdStartV13.VisitCanonicalSideRowMass
#print axioms ColdStartV13.VisitCanonicalSideRowMass.rowMass_integrable

namespace ColdStartV13.VisitActualNativeSideHaarConditional
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.VisitActualNativeSideHaar ColdStartV13.VisitSideGaussianReference
open ColdStartV13.VisitCanonicalSideRowMass ColdStartV13.VisitNativeFibreMass ColdStartV13.VisitPositiveNormalizedFibre
open ColdStartV13.VisitCanonicalFibreScale ColdStartV13.VisitNativeSideCoupling
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitRetainedGaussianSplit ColdStartV13.VisitActualRetainedSource
open ColdStartV13.VisitComplementDensity ColdStartV13.RelativeDeBruijn
noncomputable section
set_option maxHeartbeats 1350000
variable {d n : ℕ}

def sideHaar (d : ℕ) := (volume : Measure (Space d)).prod (volume : Measure (Space d))

def sideTotal (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ) :=
  ∫ x, rowMass j a f x

theorem fibre_pair_integrable (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ)
    (hf : Continuous f) (hP : ∀x,0<f x) {C b : ℝ} (hC : 0<C) (hb : 0<b)
    (h : ∀x,f x≤C*Real.exp (-b*‖x‖^2)) :
    Integrable (fun y=>f (rejoin j (a,y))) (sideHaar d) := by
  have hR : Continuous (fun y : Space d×Space d=>rejoin j (a,y)) :=
    (filled_cont j).comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  unfold sideHaar
  apply (integrable_prod_iff (hf.comp hR).stronglyMeasurable.aestronglyMeasurable).2
  refine ⟨ae_of_all _ fun x=>fibre_integrable j f hf.measurable hP hC hb h (x,a),?_⟩
  have e : (fun x=>∫ s,‖f (rejoin j (a,(x,s)))‖) = rowMass j a f := by
    funext x
    unfold rowMass rejoin
    simp_rw [Real.norm_of_nonneg (hP _).le]
  change Integrable (fun x=>∫ s : Space d,‖f (rejoin j (a,(x,s)))‖) volume
  rw [e]
  exact rowMass_integrable j a f hf hP hC hb h

theorem sideTotal_pos (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ)
    (hf : Continuous f) (hP : ∀x,0<f x) {C b : ℝ} (hC : 0<C) (hb : 0<b)
    (h : ∀x,f x≤C*Real.exp (-b*‖x‖^2)) : 0<sideTotal j a f :=
  integral_pos_of_integrable_nonneg_nonzero (x:=(0:Space d))
    (rowMass_continuous j a f hf hP hC hb h) (rowMass_integrable j a f hf hP hC hb h)
    (fun x=>(rowMass_pos j a f hf hP hC hb h x).le) (rowMass_pos j a f hf hP hC hb h 0).ne'

/-- Genuine conditional (X,spare) density at a.e. retained side, with
only a side-dependent constant and the true everywhere-positive smooth
native representative in the numerator. -/
theorem actual (j : Fin n) (f : State d n→ℝ)
    (hf : Continuous f) (hP : ∀x,0<f x) {C b : ℝ} (hC : 0<C) (hb : 0<b)
    (h : ∀x,f x≤C*Real.exp (-b*‖x‖^2))
    (ν : Measure (ArraySpace n d)) [IsProbabilityMeasure ν]
    (K : Kernel (ArraySpace n d) (Space d×Space d)) [IsMarkovKernel K]
    (hLaw : (((densityLaw (vol d n) f).map (split j)).map side)=ν ⊗ₘ K) :
    ∀ᵐ a ∂ν, K a=densityLaw (sideHaar d) (fun z=>f (rejoin j (a,z))/sideTotal j a f) := by
  let μ := baseSide (d:=d) j
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (VisitRankOneGaussian.remainder
      (lift (d:=d) (VisitSparePhysical.basis j))).continuous.measurable.aemeasurable).2 inferInstance
  let γ := sideHaar d
  let : SFinite γ := by unfold γ sideHaar; infer_instance
  let q := fun z : ArraySpace n d×(Space d×Space d)=>ENNReal.ofReal (f (rejoin j z))
  let c := fun a : ArraySpace n d=>ENNReal.ofReal ((stdDensity a/stdDensity (0:Space d))⁻¹)
  let g := fun z : ArraySpace n d×(Space d×Space d)=>ENNReal.ofReal
    (f (rejoin j z)/(stdDensity z.1/stdDensity (0:Space d)))
  have hq : Measurable q := (hf.measurable.comp (rejoin_measurable j)).ennreal_ofReal
  have hg : Measurable g := ((hf.measurable.comp (rejoin_measurable j)).div
    ((stdDensity_contDiff.continuous.measurable.comp measurable_fst).div_const _)).ennreal_ofReal
  have hc0 (a : ArraySpace n d) : 0<(stdDensity a/stdDensity (0:Space d))⁻¹ :=
    inv_pos.2 (div_pos (stdDensity_pos _) (stdDensity_pos _))
  have hc (a : ArraySpace n d) : c a≠0 := (ENNReal.ofReal_pos.mpr (hc0 a)).ne'
  have hc' (a : ArraySpace n d) : c a≠⊤ := ENNReal.ofReal_ne_top
  have hFac (a : ArraySpace n d) (y : Space d×Space d) : g (a,y)=c a*q (a,y) := by
    unfold g c q
    rw [←ENNReal.ofReal_mul (hc0 a).le,div_eq_mul_inv,mul_comm]
  have hMass (a : ArraySpace n d) : mass γ q a=ENNReal.ofReal (sideTotal j a f) := by
    have hfI := fibre_pair_integrable j a f hf hP hC hb h
    have he : (∫ z, f (rejoin j (a,z)) ∂γ) = sideTotal j a f := integral_prod _ hfI
    calc
      mass γ q a = ENNReal.ofReal (∫ z, f (rejoin j (a,z)) ∂γ) :=
        (ofReal_integral_eq_lintegral_ofReal hfI (ae_of_all _ fun z=>(hP _).le)).symm
      _ = _ := congrArg ENNReal.ofReal he
  have hM₀ (a : ArraySpace n d) : mass γ q a≠0 := by
    rw [hMass]
    exact (ENNReal.ofReal_pos.mpr (sideTotal_pos j a f hf hP hC hb h)).ne'
  have hMFin (a : ArraySpace n d) : mass γ q a≠⊤ := by rw [hMass]; exact ENNReal.ofReal_ne_top
  have hMG (a : ArraySpace n d) : mass γ g a=c a*mass γ q a := by
    unfold mass
    simp_rw [hFac a]
    exact lintegral_const_mul _ (hq.comp measurable_prodMk_left)
  have hD : ν ⊗ₘ K=(μ.prod γ).withDensity g :=
    hLaw.symm.trans (VisitActualNativeSideHaar.actual j f hf.measurable)
  have hKernel := (actual_kernel μ γ g hg
    (fun a=>by rw [hMG]; exact mul_ne_zero (hc a) (hM₀ a))
    (fun a=>by rw [hMG]; exact ENNReal.mul_ne_top (hc' a) (hMFin a)) ν K hD).2
  filter_upwards [hKernel] with a ha
  rw [ha,←fibre_apply γ g hg a,factor γ q g hq hg a (c a) (hc a) (hc' a) (hM₀ a) (hMFin a) (hFac a),
    fibre_apply γ q hq a,hMass]
  unfold densityLaw
  congr 1
  funext y
  change (ENNReal.ofReal (sideTotal j a f))⁻¹*ENNReal.ofReal (f (rejoin j (a,y))) =
    ENNReal.ofReal (f (rejoin j (a,y))/sideTotal j a f)
  rw [←ENNReal.ofReal_inv_of_pos (sideTotal_pos j a f hf hP hC hb h),
    ←ENNReal.ofReal_mul (inv_nonneg.2 (sideTotal_pos j a f hf hP hC hb h).le),div_eq_mul_inv,mul_comm]
end
end ColdStartV13.VisitActualNativeSideHaarConditional
#print axioms ColdStartV13.VisitActualNativeSideHaarConditional.actual

namespace ColdStartV13.VisitCanonicalSpareSlice
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.VisitCanonicalSideRowMass ColdStartV13.VisitNativeCanonicalFibre
open ColdStartV13.VisitNativeFibreMass ColdStartV13.VisitPositiveNormalizedFibre
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitRetainedGaussianSplit ColdStartV13.RelativeDeBruijn
noncomputable section
set_option maxHeartbeats 850000
variable {d n : ℕ}

theorem rowMass_ENNReal (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ)
    (hf : Continuous f) (hf₀ : ∀ z,0<f z) {C b : ℝ} (hC : 0<C) (hb : 0<b)
    (h : ∀z,f z≤C*Real.exp (-b*‖z‖^2)) (x : Space d) :
    ENNReal.ofReal (rowMass j a f x)= mass volume (fun z=>ENNReal.ofReal (f (filled j z))) (x,a) := by
  unfold rowMass mass
  exact ofReal_integral_eq_lintegral_ofReal
    (fibre_integrable j f hf.measurable hf₀ hC hb h (x,a))
    (Eventually.of_forall fun y=>(hf₀ _).le)

/-- The canonical prior is given pointwise, not just as an arbitrary
regular conditional version. Its real normalization is the integral of
the exact unattenuated native density on that same spare fibre. -/
theorem density (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ)
    (hf : Continuous f) (hf₀ : ∀ z,0<f z) {C b : ℝ} (hC : 0<C) (hb : 0<b)
    (h : ∀z,f z≤C*Real.exp (-b*‖z‖^2)) (x : Space d) :
    canonicalSpare j f (x,a)=
      densityLaw volume (fun s=>f (filled j ((x,a),s))/rowMass j a f x) := by
  let q := fun z : State d n×Space d=>ENNReal.ofReal (f (filled j z))
  have hq : Measurable q := (hf.measurable.comp (filled_cont j).measurable).ennreal_ofReal
  have hM := rowMass_pos j a f hf hf₀ hC hb h x
  rw [show canonicalSpare j f = fibre volume q from rfl, fibre_apply volume q hq,
    ←rowMass_ENNReal j a f hf hf₀ hC hb h x]
  unfold densityLaw
  congr 1
  funext y
  change (ENNReal.ofReal (rowMass j a f x))⁻¹*ENNReal.ofReal (f (filled j ((x,a),y))) =
    ENNReal.ofReal (f (filled j ((x,a),y))/rowMass j a f x)
  rw [←ENNReal.ofReal_inv_of_pos hM,←ENNReal.ofReal_mul (inv_nonneg.2 hM.le),div_eq_mul_inv,mul_comm]
end
end ColdStartV13.VisitCanonicalSpareSlice
#print axioms ColdStartV13.VisitCanonicalSpareSlice.density

namespace ColdStartV13.VisitCanonicalSidePositionKernel
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.VisitNativeSidePositionMarginal ColdStartV13.VisitCanonicalSideRowMass
open ColdStartV13.VisitActualNativeSideHaarConditional ColdStartV13.VisitCanonicalSpareSlice
open ColdStartV13.VisitNativeSideFibres ColdStartV13.VisitRetainedDensitySplit
open ColdStartV13.VisitSideGaussianReference ColdStartV13.VisitCanonicalFibreScale ColdStartV13.VisitPositiveNormalizedFibre
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitComplementDensity ColdStartV13.RelativeDeBruijn
noncomputable section
set_option maxHeartbeats 1200000
variable {d n : ℕ}

theorem joint_rowMass_measurable (j : Fin n) (f : State d n→ℝ)
    (hf : Measurable f) :
    Measurable (fun z : ArraySpace n d×Space d=>rowMass j z.1 f z.2) := by
  have hJ : Measurable (fun t : (ArraySpace n d×Space d)×Space d=>f (rejoin j (t.1.1,(t.1.2,t.2)))) :=
    hf.comp ((rejoin_measurable j).comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  exact hJ.stronglyMeasurable.integral_prod_right.measurable

/-- Exact conditional X marginal at a fixed observed retained array,
using the same beta=1 mass which normalizes the source spare fibres. -/
theorem actual (ν : Measure (State d n)) [IsProbabilityMeasure ν] (j : Fin n) (f : State d n→ℝ)
    (hf : Continuous f) (hp : ∀z,0<f z)
    {C b : ℝ} (hC : 0<C) (hb : 0<b) (h : ∀z,f z≤C*Real.exp (-b*‖z‖^2))
    (hν : ν=(retainedBase j).withDensity (mass volume (spareDensity j f))) :
    let R := retainedSwap ν
    letI := retainedSwap_prob ν
    ∀ᵐ a ∂R.fst,
      R.condKernel a=densityLaw volume (fun x=>rowMass j a f x/sideTotal j a f) := by
  intro R
  let : IsProbabilityMeasure R := retainedSwap_prob ν
  let μ := baseSide (d:=d) j
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (VisitRankOneGaussian.remainder
      (lift (d:=d) (VisitSparePhysical.basis j))).continuous.measurable.aemeasurable).2 inferInstance
  let V := (volume : Measure (Space d))
  let q := fun z : ArraySpace n d×Space d=>ENNReal.ofReal (rowMass j z.1 f z.2)
  let g := positionLikelihood j f
  let c := fun a : ArraySpace n d=>ENNReal.ofReal ((stdDensity a/stdDensity (0:Space d))⁻¹)
  have hq : Measurable q := (joint_rowMass_measurable j f hf.measurable).ennreal_ofReal
  have hFac (a : ArraySpace n d) (x : Space d) : g (a,x)=c a*q (a,x) := by
    unfold g positionLikelihood sourceRowMass q c
    rw [rowMass_ENNReal j a f hf hp hC hb h x]
  have hc0 (a : ArraySpace n d) : 0<(stdDensity a/stdDensity (0:Space d))⁻¹ :=
    inv_pos.2 (div_pos (stdDensity_pos _) (stdDensity_pos _))
  have hc (a : ArraySpace n d) : c a≠0 := (ENNReal.ofReal_pos.mpr (hc0 a)).ne'
  have hc' (a : ArraySpace n d) : c a≠⊤ := ENNReal.ofReal_ne_top
  have hg : Measurable g := by
    have he : g=fun z=>c z.1*q z := funext (fun z=>hFac z.1 z.2)
    rw [he]
    have hm : Measurable c :=
      ENNReal.measurable_ofReal.comp ((stdDensity_contDiff.continuous.measurable.div_const _).inv)
    exact (hm.comp measurable_fst).mul hq
  have hM (a : ArraySpace n d) : mass V q a=ENNReal.ofReal (sideTotal j a f) := by
    unfold mass sideTotal
    exact (ofReal_integral_eq_lintegral_ofReal (rowMass_integrable j a f hf hp hC hb h)
      (ae_of_all _ fun x=>(rowMass_pos j a f hf hp hC hb h x).le)).symm
  have hm₀ (a : ArraySpace n d) : mass V q a≠0 := by
    rw [hM]
    exact (ENNReal.ofReal_pos.mpr (sideTotal_pos j a f hf hp hC hb h)).ne'
  have hmFin (a : ArraySpace n d) : mass V q a≠⊤ := by rw [hM]; exact ENNReal.ofReal_ne_top
  have hMG (a : ArraySpace n d) : mass V g a=c a*mass V q a := by
    unfold mass
    simp_rw [hFac a]
    exact lintegral_const_mul _ (hq.comp measurable_prodMk_left)
  have hLaw : R.fst ⊗ₘ R.condKernel=(μ.prod V).withDensity g :=
    (R.disintegrate R.condKernel).trans (marginal j f hf.measurable ν hν)
  have hh := (actual_kernel μ V g hg
    (fun a=>by rw [hMG]; exact mul_ne_zero (hc a) (hm₀ a))
    (fun a=>by rw [hMG]; exact ENNReal.mul_ne_top (hc' a) (hmFin a)) R.fst R.condKernel hLaw).2
  filter_upwards [hh] with a ha
  rw [ha,←fibre_apply V g hg a,factor V q g hq hg a (c a) (hc a) (hc' a) (hm₀ a) (hmFin a) (hFac a),
    fibre_apply V q hq a,hM]
  unfold densityLaw
  congr 1
  funext x
  change (ENNReal.ofReal (sideTotal j a f))⁻¹*ENNReal.ofReal (rowMass j a f x) =
    ENNReal.ofReal (rowMass j a f x/sideTotal j a f)
  rw [←ENNReal.ofReal_inv_of_pos (sideTotal_pos j a f hf hp hC hb h),
    ←ENNReal.ofReal_mul (inv_nonneg.2 (sideTotal_pos j a f hf hp hC hb h).le),div_eq_mul_inv,mul_comm]
end
end ColdStartV13.VisitCanonicalSidePositionKernel
#print axioms ColdStartV13.VisitCanonicalSidePositionKernel.actual

namespace ColdStartV13.VisitCanonicalObservedSideLaw
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.VisitCanonicalSideRowMass ColdStartV13.VisitCanonicalSideConvolution
open ColdStartV13.VisitCanonicalSpareSlice ColdStartV13.VisitNativeCanonicalFibre
open ColdStartV13.VisitCanonicalLatentObservation ColdStartV13.VisitRetainedGaussianSplit
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeTraceRead
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.RelativeDeBruijn
noncomputable section
set_option maxHeartbeats 1300000
variable {d n : ℕ}

theorem integral_density {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (g : E→ℝ) (hg : Measurable g) (hg₀ : ∀x,0≤g x) (w : E→ℝ) :
    (∫ x,w x ∂densityLaw μ g)=∫ x,g x*w x ∂μ := by
  change (∫ x,w x ∂μ.withDensity (fun a=>(Real.toNNReal (g a):ℝ≥0∞)))=_
  rw [integral_withDensity_eq_integral_smul hg.real_toNNReal w]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change (g x).toNNReal • w x=g x*w x
    rw [NNReal.smul_def,Real.coe_toNNReal _ (hg₀ x),smul_eq_mul]

theorem retained_as_heat (μ : Measure (Space d)) [SFinite μ] (β : ℝ) :
    retainedLaw μ β = heatLaw (scaledPrior μ β) (1-β^2) := by
  unfold retainedLaw heatLaw scaledPrior
  have hB : Measurable (fun y : Space d=>β • y) := by fun_prop
  have he := Measure.map_prod_map μ (stdGaussian (Space d)) hB (measurable_id : Measurable (id : Space d→Space d))
  rw [Measure.map_id] at he
  rw [he,Measure.map_map (by fun_prop) (hB.prodMap measurable_id)]
  rfl

theorem densityValue (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ)
    (hf : Continuous f) (hP : ∀x,0<f x) {C b : ℝ} (hC : 0<C) (hb : 0<b)
    (h : ∀x,f x≤C*Real.exp (-b*‖x‖^2)) (x : Space d) {β : ℝ} (_hβ : β^2<1)
    (y : Space d) :
    ColdStartV13.HeatEquation.density (scaledPrior (canonicalSpare j f (x,a)) β) (1-β^2) y =
      prefactor (Space d) (1-β^2)*heatSide j a f β (1-β^2) (x,y)/rowMass j a f x := by
  let P := canonicalSpare j f (x,a)
  let r := 1-β^2
  let q := fun s : Space d=>f (filled j ((x,a),s))/rowMass j a f x
  have hM : 0<rowMass j a f x := rowMass_pos j a f hf hP hC hb h x
  have hq : Continuous q := (hf.comp ((filled_cont j).comp (continuous_const.prodMk continuous_id))).div_const _
  have hq₀ (s : Space d) : 0≤q s := (div_pos (hP _) hM).le
  let : IsMarkovKernel (canonicalSpare j f) := canonicalSpare_markov j f hf.measurable hP hC hb h
  let : IsProbabilityMeasure P := inferInstance
  let S := scaledPrior P β
  have hMeas : Measurable (fun s : Space d=>β • s) := by fun_prop
  let : IsProbabilityMeasure S := (Measure.isProbabilityMeasure_map_iff hMeas.aemeasurable).2 inferInstance
  change ColdStartV13.HeatEquation.density S r y = _
  unfold ColdStartV13.HeatEquation.density normalizer S scaledPrior
  have hW : Measurable (weight r y) := by unfold weight; fun_prop
  rw [integral_map hMeas.aemeasurable hW.aestronglyMeasurable,
    show P=densityLaw volume q from VisitCanonicalSpareSlice.density j a f hf hP hC hb h x,
    integral_density volume q hq.measurable hq₀]
  let M := rowMass j a f x
  let T := fun s : Space d=>f (filled j ((x,a),s))*weight r y (β • s)
  change prefactor (Space d) r * (∫ s, (f (filled j ((x,a),s))/M)*weight r y (β • s)) =
    prefactor (Space d) r * (∫ s, T s)/M
  have hEq : (fun s : Space d=>(f (filled j ((x,a),s))/M)*weight r y (β • s)) = fun s=>T s/M := by
    funext s
    unfold T
    ring
  rw [hEq,integral_div]
  ring

/-- Exact conditional lower density, continuous by the genuine native
Gaussian envelope. The x-dependent row normalization is explicit. -/
theorem actual_slice (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ)
    (hf : Continuous f) (hP : ∀x,0<f x) {C b : ℝ} (hC : 0<C) (hb : 0<b)
    (h : ∀x,f x≤C*Real.exp (-b*‖x‖^2)) (x : Space d) {β : ℝ} (hβ : β^2<1) :
    retainedLaw (canonicalSpare j f (x,a)) β =
      densityLaw volume (fun y=>prefactor (Space d) (1-β^2)*heatSide j a f β (1-β^2) (x,y)/
        rowMass j a f x) := by
  let P := canonicalSpare j f (x,a)
  let : IsMarkovKernel (canonicalSpare j f) := canonicalSpare_markov j f hf.measurable hP hC hb h
  let : IsProbabilityMeasure P := inferInstance
  have hM : Measurable (fun s : Space d=>β • s) := by fun_prop
  let : IsProbabilityMeasure (scaledPrior P β) := (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).2 inferInstance
  rw [retained_as_heat,heatLaw_eq_densityLaw (scaledPrior P β) (sub_pos.mpr hβ)]
  congr 1
  exact funext (densityValue j a f hf hP hC hb h x hβ)

end
end ColdStartV13.VisitCanonicalObservedSideLaw
#print axioms ColdStartV13.VisitCanonicalObservedSideLaw.actual_slice

namespace ColdStartV13.VisitCanonicalObservedSideJoint
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.VisitCanonicalSideRowMass ColdStartV13.VisitCanonicalSideConvolution
open ColdStartV13.VisitCanonicalObservedSideLaw ColdStartV13.VisitCanonicalSpareSlice
open ColdStartV13.VisitNativeCanonicalFibre ColdStartV13.VisitCanonicalLatentObservation
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitNativeTraceRead
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.HeatEquation ColdStartV13.RelativeDeBruijn
noncomputable section
set_option maxHeartbeats 1350000
variable {d n : ℕ}

/-- The canonical fixed-side positive density after attenuating the spare
uses the same side-only normalization as the full unit-precision fibre.
This identity is exactly for the (X,spare) side measure. -/
theorem joint (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ)
    (hf : Continuous f) (hP : ∀x,0<f x) {C b : ℝ} (hC : 0<C) (hb : 0<b)
    (h : ∀x,f x≤C*Real.exp (-b*‖x‖^2)) {M : ℝ} (hM : 0<M) {β : ℝ} (hβ : β^2<1) :
    let P := (canonicalSpare j f).comap (fun x : Space d=>(x,a))
      (measurable_id.prodMk measurable_const)
    let V := (volume : Measure (Space d))
    let m := rowMass j a f
    let r := 1-β^2
    densityLaw V (fun x=>m x/M) ⊗ₘ observeKernel P β =
      densityLaw (V.prod V) (fun z=>prefactor (Space d) r*heatSide j a f β r z/M) := by
  intro P V m r
  let : IsMarkovKernel (canonicalSpare j f) := canonicalSpare_markov j f hf.measurable hP hC hb h
  let : IsMarkovKernel P := by unfold P; infer_instance
  let U := observeKernel P β
  let : IsMarkovKernel U := observeKernel_markov P β
  let g := fun z : Space d×Space d=>prefactor (Space d) r*heatSide j a f β r z/m z.1
  have hm : Continuous m := rowMass_continuous j a f hf hP hC hb h
  have hm₀ (x : Space d) : 0<m x := rowMass_pos j a f hf hP hC hb h x
  have hg : Continuous g := (continuous_const.mul
      (continuous_heatSide j a f hf hP hC hb (sub_pos.mpr hβ) h β)).div
        (hm.comp continuous_fst) (fun z=>(hm₀ z.1).ne')
  let G := (Kernel.const (Space d) V).withDensity (fun x y=>ENNReal.ofReal (g (x,y)))
  have hg' : Measurable (Function.uncurry (fun x y=>ENNReal.ofReal (g (x,y)))) := hg.measurable.ennreal_ofReal
  have hEq : U=G := by
    ext x s hs
    rw [show U x=retainedLaw (P x) β from observeKernel_apply P β x]
    have he : P x=canonicalSpare j f (x,a) := rfl
    rw [he,actual_slice j a f hf hP hC hb h x hβ,show G x=V.withDensity (fun y=>ENNReal.ofReal (g (x,y))) by
      unfold G; rw [Kernel.withDensity_apply _ hg',Kernel.const_apply]]
    rfl
  let : IsSFiniteKernel G := hEq ▸ (inferInstance : IsSFiniteKernel U)
  change (V.withDensity (fun x=>ENNReal.ofReal (m x/M))) ⊗ₘ U=_
  rw [hEq,show G=(Kernel.const (Space d) V).withDensity (fun x y=>ENNReal.ofReal (g (x,y))) from rfl,
    Measure.withDensity_compProd_withDensity ((hm.measurable.div_const M).ennreal_ofReal) hg',
    Measure.compProd_const]
  unfold densityLaw
  congr 1
  funext z
  rw [←ENNReal.ofReal_mul (div_pos (hm₀ z.1) hM).le]
  congr 1
  unfold g
  field_simp [hM.ne',(hm₀ z.1).ne']
end
end ColdStartV13.VisitCanonicalObservedSideJoint
#print axioms ColdStartV13.VisitCanonicalObservedSideJoint.joint

