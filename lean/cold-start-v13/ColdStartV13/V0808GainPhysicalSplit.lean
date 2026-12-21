import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainSameLawSplit
import ColdStartV13.VisitNativeTraceRead
import ColdStartV13.VisitRankOneGaussian
import ColdStartV13.VisitSpareRead
import ColdStartV13.VisitSparePhysical
import ColdStartV13.VisitJointPhaseDensityPullback
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Original physical erase/read split and Haar disintegration. The
same erased product Gaussian reference is fixed here once. This is a
thin recovery of the original exact Gaussian/support calculation, not a
replacement of the original law by a product. -/

namespace ColdStartV13.V0808GainPhysicalSplitMap
open MeasureTheory ProbabilityTheory Set Filter InnerProductSpace
open scoped ENNReal RealInnerProductSpace
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical ColdStartV13.VisitSpareRead
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.RelativeDeBruijn
noncomputable section
set_option maxHeartbeats 1250000
def erase {d n : ℕ} (j : Fin n) (x : State d n) := x-atom j (peek j x)

def split {d n : ℕ} (j : Fin n) (x : State d n) : State d n×Space d := (erase j x,peek j x)

theorem erase_cont {d n : ℕ} (j : Fin n) : Continuous (erase (d:=d) j) := by
  unfold erase
  fun_prop

theorem split_cont {d n : ℕ} (j : Fin n) : Continuous (split (d:=d) j) :=
  (erase_cont j).prodMk (peek j).continuous

theorem split_C {d n : ℕ} (C : State d n≃State d n) (j : Fin n)
    (hs : ∀x,peek j (C x)=peek j x)
    (ht : ∀x u,C (x+atom j u)=C x+atom j u) (x : State d n) :
    split j (C x)=(C (erase j x),peek j x) := by
  have h := ht x (-peek j x)
  rw [map_neg,←sub_eq_add_neg,←sub_eq_add_neg] at h
  exact Prod.ext (by unfold split erase; rw [hs,h]) (hs x)

def filled {d n : ℕ} (j : Fin n) (z : State d n×Space d) : State d n := z.1+atom j z.2
theorem filled_cont {d n : ℕ} (j : Fin n) : Continuous (filled (d:=d) j) := by
  unfold filled
  fun_prop

theorem filled_split {d n : ℕ} (j : Fin n) (x : State d n) : filled j (split j x)=x := by
  unfold filled split erase
  exact sub_add_cancel _ _

theorem read_adj {d n : ℕ} (j : Fin n) (w : ArraySpace n d) :
    (lift (basis j)).adjoint w=readBlock j w := by
  ext i
  rw [basis_adjoint,readBlock_apply]

theorem erase_as_rem {d n : ℕ} (j : Fin n) (w : State d n) :
    erase j w=(w.1,remainder (lift (basis j)) w.2) := by
  apply Prod.ext (by change w.1-0=w.1; rw [sub_zero])
  change w.2-lift (basis j) (readBlock j w.2)=remainder (lift (basis j)) w.2
  rw [←read_adj,show remainder (lift (basis j)) w.2=w.2-lift (basis j) ((lift (basis j)).adjoint w.2) from rfl]

theorem gaussian_factor {d n : ℕ} (j : Fin n) :
    let γ := stdGaussian (Space d)
    let Γ := γ.prod (stdGaussian (ArraySpace n d))
    Γ.map (split j) = (Γ.map (erase j)).prod γ := by
  intro γ Γ
  let J := lift (d:=d) (basis j)
  let μ := stdGaussian (ArraySpace n d)
  let K := fun z : ArraySpace n d => (remainder J z,J.adjoint z)
  let A : (Space d×ArraySpace n d)×Space d ≃ᵐ Space d×(ArraySpace n d×Space d) := MeasurableEquiv.prodAssoc
  have hJ := lift_isometry (d:=d) (basis j) (basis_unit j)
  have hI : μ.map K=(μ.map (remainder J)).prod γ := by
    have hi := (projection_indep_remainder J hJ).symm
    have hh := (indepFun_iff_map_prod_eq_prod_map_map (remainder J).continuous.aemeasurable J.adjoint.continuous.aemeasurable).1 hi
    rw [projection_stdGaussian J hJ] at hh
    exact hh
  have hK : Measurable K := (remainder J).continuous.measurable.prodMk J.adjoint.continuous.measurable
  have hE : erase (d:=d) j=Prod.map id (remainder J) := funext (erase_as_rem j)
  have hS : split (d:=d) j=A.symm ∘ Prod.map id K := by
    funext x
    exact Prod.ext (erase_as_rem j x) ((read_adj j x.2).symm)
  change (γ.prod μ).map (split j)=((γ.prod μ).map (erase j)).prod γ
  rw [hS,hE,←Measure.map_map A.symm.measurable (measurable_id.prodMap hK),
    ←Measure.map_prod_map γ μ measurable_id hK,
    ←Measure.map_prod_map γ μ measurable_id (remainder J).continuous.measurable,
    Measure.map_id,hI]
  exact (measurePreserving_prodAssoc γ (μ.map (remainder J)) γ).symm.map_eq

theorem map_density_leftInverse {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (S : A→B) (T : B→A) (hS : Measurable S) (hT : Measurable T)
    (ht : Function.LeftInverse T S) (h : A→ℝ≥0∞) (hh : Measurable h) :
    (μ.withDensity h).map S=(μ.map S).withDensity (h ∘ T) := by
  ext U hU
  rw [Measure.map_apply hS hU,withDensity_apply _ (hS hU),withDensity_apply _ hU]
  rw [←lintegral_indicator (hS hU),←lintegral_indicator hU,
    lintegral_map ((hh.comp hT).indicator hU) hS]
  apply lintegral_congr
  intro x
  simp only [Set.indicator,Set.mem_preimage,Function.comp_apply,ht x]
  rfl

theorem inner_atom {d n : ℕ} (j : Fin n) (y : State d n) (v : Space d) :
    ⟪y.2,(atom j v).2⟫_ℝ=⟪peek j y,v⟫_ℝ := by
  change ⟪y.2,(lift (basis j)) v⟫_ℝ=_
  rw [← ContinuousLinearMap.adjoint_inner_left]
  congr 1
  ext i
  rw [basis_adjoint]
  rfl
end
end ColdStartV13.V0808GainPhysicalSplitMap

namespace ColdStartV13.V0808GainPhysicalSplitReference
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace
open ColdStartV13.V0808GainPhysicalSplitMap
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitComplementDensity ColdStartV13.ComparisonPhysicalDraws ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitJointPhaseDensityPullback
noncomputable section
set_option maxHeartbeats 1100000

theorem reference_density {d n : ℕ} (f : State d n→ℝ) (hf : Measurable f) :
    let Γ := (stdGaussian (Space d)).prod (stdGaussian (ArraySpace n d))
    (vol d n).withDensity (ENNReal.ofReal ∘ f) =
      Γ.withDensity (fun x=>ENNReal.ofReal (f x/(stdDensity x.1*stdDensity x.2))) := by
  intro Γ
  let B := fun x : State d n=>stdDensity x.1*stdDensity x.2
  have hB (x : State d n) : 0<B x := mul_pos (stdDensity_pos _) (stdDensity_pos _)
  have hBm : Measurable B :=
    (stdDensity_contDiff.continuous.measurable.comp measurable_fst).mul
      (stdDensity_contDiff.continuous.measurable.comp measurable_snd)
  have hG : Γ=(vol d n).withDensity (ENNReal.ofReal ∘ B) := by
    unfold Γ
    rw [stdGaussian_eq_densityLaw (E:=Space d)]
    exact densityLaw_prod_stdGaussian _ stdDensity_contDiff.continuous.measurable (fun x=>(stdDensity_pos x).le)
  rw [hG]
  change _=((vol d n).withDensity (ENNReal.ofReal ∘ B)).withDensity (ENNReal.ofReal ∘ (f/B))
  rw [←withDensity_mul _ (ENNReal.measurable_ofReal.comp hBm) (ENNReal.measurable_ofReal.comp (hf.div hBm))]
  congr 1
  funext x
  change ENNReal.ofReal (f x)=ENNReal.ofReal (B x)*ENNReal.ofReal (f x/B x)
  rw [←ENNReal.ofReal_mul (hB x).le,mul_div_cancel₀ _ (hB x).ne']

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
end
end ColdStartV13.V0808GainPhysicalSplitReference

namespace ColdStartV13.V0808GainPhysicalSplitHaar
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitArrayConditioning
open ColdStartV13.V0808GainPhysicalSplitMap
open ColdStartV13.V0808GainPhysicalSplitReference ColdStartV13.ComparisonPhysicalDraws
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
end ColdStartV13.V0808GainPhysicalSplitHaar

namespace ColdStartV13.V0808GainPhysicalSplitMass
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeTraceRead
open ColdStartV13.V0808GainPhysicalSplitMap ColdStartV13.V0808GainPhysicalSplitReference
open ColdStartV13.V0808GainSameLawFibre (mass)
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
end ColdStartV13.V0808GainPhysicalSplitMass

namespace ColdStartV13.V0808GainPhysicalSplit
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitPhysicalSourceKernels (sourceSparePrior sourceSpareKernel)
open ColdStartV13.VisitMomentumRegression (absoluteGain)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.V0808GainPhysicalSplitMap (split filled filled_cont)
open ColdStartV13.V0808GainPhysicalSplitHaar (retainedBase spareDensity sideScale sideScale_pos spareDensity_measurable split_density)
open ColdStartV13.V0808GainPhysicalSplitMass (density_masses)
open ColdStartV13.V0808GainSameLawFibre (mass fibre)
open ColdStartV13.V0808GainSameLawObservation (observeKernel)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "S" => State d n

/-- Same-law split on the literal physical array. The only native law
inputs are the exact split of the original beta-one measure and the
exact p-dependent split against its native physical kernel. Haar
normalization, canonical kernel and finite-p transport are derived. -/
theorem actual (ν : Measure S) [IsProbabilityMeasure ν]
    (K : Kernel S X) [IsMarkovKernel K] {c : ℝ} (hc : c<1) (m : S→X) (hm : Measurable m)
    (j : Fin n) (f₁ : S→ℝ) (hF : Measurable f₁) (hPos : ∀y,0<f₁ y)
    {B b : ℝ} (hB : 0<B) (hb : 0<b) (hTail : ∀y,f₁ y≤B*Real.exp (-b*‖y‖^2))
    (F : ℝ→Measure (S×X))
    (hUnit : (densityLaw (vol d n) f₁).map (split j)=ν ⊗ₘ sourceSparePrior K (fun _=>c) m)
    (hFinite : ∀p≥10,F p=ν ⊗ₘ sourceSpareKernel K (fun _=>c) m p) :
    let P := fibre volume (fun z : S×X=>ENNReal.ofReal (f₁ (filled j z)))
    IsMarkovKernel P ∧ ν=(retainedBase j).withDensity (mass volume (spareDensity j f₁)) ∧
      (∀ᵐ a ∂ν,P a=sourceSparePrior K (fun _=>c) m a) ∧
      ∀p≥10,F p=ν ⊗ₘ observeKernel P (absoluteGain c p) := by
  intro P
  let q := fun z : S×X=>ENNReal.ofReal (f₁ (filled j z))
  let w := fun a : S=>ENNReal.ofReal ((sideScale a)⁻¹)
  have hq : Measurable q := (hF.comp (filled_cont j).measurable).ennreal_ofReal
  have hw₀ (a : S) : w a≠0 := (ENNReal.ofReal_pos.2 (inv_pos.2 (sideScale_pos a))).ne'
  have hwFin (a : S) : w a≠⊤ := ENNReal.ofReal_ne_top
  have hFactor (a : S) (y : X) : spareDensity j f₁ (a,y)=w a*q (a,y) := by
    change ENNReal.ofReal (f₁ (filled j (a,y))/sideScale a)=
      ENNReal.ofReal ((sideScale a)⁻¹)*ENNReal.ofReal (f₁ (filled j (a,y)))
    rw [←ENNReal.ofReal_mul (inv_nonneg.2 (sideScale_pos a).le),div_eq_mul_inv,mul_comm]
  exact V0808GainSameLawSplit.actual ν K hc m hm (retainedBase j)
    ((densityLaw (vol d n) f₁).map (split j)) F q (spareDensity j f₁) hq
    (spareDensity_measurable j f₁ hF) w hw₀ hwFin hFactor
    (fun a=>(density_masses j f₁ hF hPos hB hb hTail a).1)
    (fun a=>(density_masses j f₁ hF hPos hB hb hTail a).2)
    hUnit (split_density j f₁ hF) hFinite

end
end ColdStartV13.V0808GainPhysicalSplit
#assert_standard_axioms ColdStartV13.V0808GainPhysicalSplitHaar.split_density
#assert_standard_axioms ColdStartV13.V0808GainPhysicalSplitMass.density_masses
#assert_standard_axioms ColdStartV13.V0808GainPhysicalSplit.actual
#print axioms ColdStartV13.V0808GainPhysicalSplit.actual
