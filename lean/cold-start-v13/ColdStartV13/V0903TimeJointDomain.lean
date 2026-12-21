import ColdStartV13.V0903ActualLengthDensity
import ColdStartV13.VisitBracketProbability
import Mathlib.MeasureTheory.Integral.Prod
namespace ColdStartV13.V0903TimeJointDomain
open Real Set MeasureTheory
open VisitLengthDensity OuterTableColumns VisitPrecisionAverage
open V0903ActualLengthWindow (lo_lt_hi)
open scoped ENNReal
noncomputable section

theorem length_support (d j:ℕ):∀ᵐs ∂law d j,s∈Ioo lo hi:=by
  rw [law_eq_density,ae_withDensity_iff density_measurable.ennreal_ofReal]
  exact ae_of_all _ (fun s h=>by
    by_contra n
    simp only [density,indicator_of_notMem n,ENNReal.ofReal_zero,ne_eq,not_true_eq_false] at h)

theorem precision_support (L:ℝ):∀ᵐp ∂bracketMeasure L,p∈Ioc (10:ℝ) (endPoint L):=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

/-- A quantitative one-time bracket bound need not use measurable
conditional score versions for the whole precision line: the canonical
measurability of the actual signed integrand on the two true windows and
the uniform bracket bound suffice for its joint Bochner integrability. -/
theorem finite (P:Measure ℝ)[IsFiniteMeasure P](hs:∀ᵐs ∂P,s∈Ioo lo hi){L B:ℝ}(hL:1≤L)(f:ℝ→ℝ→ℝ)
    (mf:Measurable fun z:Ioo lo hi×Ici (10:ℝ)=>f z.1.val z.2.val)
    (cap:∀s∈Ioo lo hi,(∫⁻p,ENNReal.ofReal |f s p| ∂bracketMeasure L)≤ENNReal.ofReal B):
    Integrable f.uncurry (P.prod (bracketMeasure L)) := by
  let Q:=bracketMeasure L
  let :IsProbabilityMeasure Q:=VisitBracketProbability.bracket_probability hL
  obtain ⟨r,mr,er⟩:=measurableSet_Ioo.exists_measurable_proj (Set.nonempty_Ioo.mpr lo_lt_hi)
  let b:=fun u:ℝ=>(⟨max 10 u,show (10:ℝ)≤max 10 u from le_max_left _ _⟩:Ici (10:ℝ))
  have mb:Measurable b:=((measurable_const (a:=(10:ℝ))).max (measurable_id (α:=ℝ))).subtype_mk
  have hp:∀ᵐp ∂Q,p∈Ici (10:ℝ):=(precision_support L).mono (fun _ h=>h.1.le)
  have full:∀ᵐz:ℝ×ℝ ∂P.prod Q,z.1∈Ioo lo hi ∧ z.2∈Ici (10:ℝ):=
    (Measure.ae_prod_iff_ae_ae ((measurable_fst measurableSet_Ioo).inter (measurable_snd measurableSet_Ici))).2
      (hs.mono (fun _ hx=>hp.mono (fun _ hy=>⟨hx,hy⟩)))
  let g:=fun z:ℝ×ℝ=>f (r z.1).val (b z.2).val
  have mg:Measurable g:=mf.comp ((mr.comp measurable_fst).prodMk (mb.comp measurable_snd))
  have eq:f.uncurry=ᵐ[P.prod Q] g:=by
    filter_upwards [full] with z hz
    dsimp only [Function.uncurry,g,b]
    rw [congrArg Subtype.val (er ⟨z.1,hz.1⟩),max_eq_right hz.2]
  have cf:AEStronglyMeasurable f.uncurry (P.prod Q):=mg.aestronglyMeasurable.congr eq.symm
  refine ⟨cf,?_⟩
  rw [hasFiniteIntegral_iff_enorm,lintegral_prod _ cf.enorm]
  have price:∀ᵐs ∂P,(∫⁻p,‖f.uncurry (s,p)‖ₑ ∂Q)≤ENNReal.ofReal B:=hs.mono (fun s ss=>by
    simpa only [← ofReal_norm,Real.norm_eq_abs,Function.uncurry_apply_pair] using cap s ss)
  exact (lintegral_mono_ae price).trans_lt (by rw [lintegral_const];exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))

theorem native (d j:ℕ){L B:ℝ}(hL:1≤L)(f:ℝ→ℝ→ℝ)
    (mf:Measurable fun z:Ioo lo hi×Ici (10:ℝ)=>f z.1.val z.2.val)
    (cap:∀s∈Ioo lo hi,(∫⁻p,ENNReal.ofReal |f s p| ∂bracketMeasure L)≤ENNReal.ofReal B):
    Integrable f.uncurry ((law d j).prod (bracketMeasure L)) := finite (law d j) (length_support d j) hL f mf cap
end
end ColdStartV13.V0903TimeJointDomain
#assert_standard_axioms ColdStartV13.V0903TimeJointDomain.native
