import ColdStartV13.ClockDifferentiatedExpectation
import ColdStartV13.LocalZeroGainVelocityBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! Differentiate the expected canonical RN defect of a real, fresh,
zero-gain local block under its independent Gaussian inputs. The
integrable bound is an explicit constant times 1+‖(W,G)‖². -/
namespace ColdStartV13.LocalZeroGainExpectation
open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace
open ColdStartV13.ClockDifferentiatedExpectation ColdStartV13.ClockDefectDerivative
open ColdStartV13.ExactLMCMixing
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainRN ColdStartV13.LocalZeroGainLag
open ColdStartV13.LocalZeroGainClock ColdStartV13.LocalZeroGainVelocityBounds
open ColdStartV13.ComparisonTableTree ColdStartV13.LocalZeroGainCoordinates
open ColdStartV13.ComparisonTableBounds
open scoped ContDiff Topology InnerProduct NNReal

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {p : ℕ} {q L r : ℝ}

omit [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem gaussian_covector_bound (z w : E×E) :
    |referenceCovector z w| ≤ 2*‖z‖*‖w‖ := by
  change |inner ℝ z.1 w.1+inner ℝ z.2 w.2| ≤ _
  have h1 := (abs_real_inner_le_norm z.1 w.1).trans
    (mul_le_mul (norm_fst_le z) (norm_fst_le w) (norm_nonneg _) (norm_nonneg _))
  have h2 := (abs_real_inner_le_norm z.2 w.2).trans
    (mul_le_mul (norm_snd_le z) (norm_snd_le w) (norm_nonneg _) (norm_nonneg _))
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

theorem reference_second_moment : Integrable (fun z : E×E => ‖z‖^2) (reference E) := by
  have h : MemLp (id : E→E) 2 (stdGaussian E) := IsGaussian.memLp_two_id
  have h₁ : Integrable (fun z : E×E => ‖z.1‖^2) (reference E) :=
    (h.comp_fst (stdGaussian E)).integrable_norm_pow' (p:=2)
  have h₂ : Integrable (fun z : E×E => ‖z.2‖^2) (reference E) :=
    (h.comp_snd (stdGaussian E)).integrable_norm_pow' (p:=2)
  refine (h₁.add h₂).mono' (((continuous_norm : Continuous (fun z : E×E => ‖z‖)).pow 2).aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),Prod.norm_def]
  change (max ‖z.1‖ ‖z.2‖)^2 ≤ ‖z.1‖^2+‖z.2‖^2
  rcases le_total ‖z.1‖ ‖z.2‖ with h | h
  · rw [max_eq_right h]
    nlinarith
  · rw [max_eq_left h]
    nlinarith

section Source

set_option maxHeartbeats 1800000 in
theorem actual_one_node_expectation
    (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1)
    (hF : ∀ t : ℝ, 0<t → t≤1 → ContDiff ℝ 2 (F.force t))
    (x : E) {k : NNReal} (hLip : ∀ t∈Icc (0:ℝ) 1, LipschitzWith k (correction F hr hr1 t)) (hk : k<1)
    (μ : Measure (E×E)) [IsFiniteMeasure μ] (hμ : Integrable (fun z : E×E => ‖z‖^2) μ)
    {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    let T := fun y : ℝ×(E×E) => phi0 F hr hr1 y.1 (x,y.2)
    let A := fun u z => fderiv ℝ (fun w => T (u,w)) z
    let J := fun u z => Real.log (referenceDensity z)-Real.log (referenceDensity (T (u,z)))-
      Real.log (A u z).det
    let V := fun u z => referenceCovector (T (u,z)) (velocity T (u,z)) -
        LinearMap.trace ℝ (E×E) ((Ring.inverse (A u z)).comp
          (fderiv ℝ (fun a => velocity T (u,a)) z)).toLinearMap
    Integrable (J t) μ ∧ Integrable (V t) μ ∧
      HasDerivAt (fun u => ∫ z,J u z ∂μ) (∫ z,V t z ∂μ) t := by
  intro T A J V
  have h0 : ∀ z : E×E, T (0,z)=z := fun z => phi0_zero F hr hr1 (x,z)
  have h01 : (0:ℝ)∈Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hJ0 (z : E×E) : J 0 z=0 := by
    have he : (fun a => T (0,a)) = id := funext h0
    change Real.log (referenceDensity z)-Real.log (referenceDensity (T (0,z)))-
      Real.log (fderiv ℝ (fun a => T (0,a)) z).det = 0
    rw [h0,he,fderiv_id]
    change Real.log (referenceDensity z)-Real.log (referenceDensity z)-
      Real.log (LinearMap.det (LinearMap.id : (E×E)→ₗ[ℝ](E×E))) = 0
    simp
  have hT : ContDiff ℝ 2 T := phi0_clock_contDiff F hr hr1 hF x
  have hs (u : ℝ) : ContDiff ℝ 2 (fun z => T (u,z)) := hT.comp (contDiff_const.prodMk contDiff_id)
  have hA (u : ℝ) : Continuous (A u) := (hs u).continuous_fderiv (by norm_num)
  have hPos (u : ℝ) (hu : u∈Icc (0:ℝ) 1) (z : E×E) : 0<(A u z).det :=
    (fibreDerivative F hr hr1 u (hLip u hu) hk
      (fun s hs hs' => (hF s hs hs').of_le (by norm_num)) x z).2
  have hD (u : ℝ) (hu : u∈Icc (0:ℝ) 1) (z : E×E) :
      HasDerivAt (fun t => J t z) (V u z) u :=
    phi0_clock_RN_derivative F hr hr1 hF x u (hLip u hu) hk z
  have hJm (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : AEStronglyMeasurable (J u) μ := by
    have hQ : Continuous (referencePotential (E:=E)) := continuous_iff_continuousAt.mpr
      (fun z => (refPotential_derivative z).continuousAt)
    have hj : J u = fun z => referencePotential (T (u,z))-referencePotential z-Real.log (A u z).det := by
      funext z
      simp only [J,logReferenceDensity_eq]
      ring
    rw [hj]
    exact (((hQ.comp (hs u).continuous).sub hQ).sub
      ((ContinuousLinearMap.continuous_det.comp (hA u)).log (fun z => (hPos u hu z).ne'))).aestronglyMeasurable
  obtain ⟨B,hB,hVel⟩ := velocity_uniform_bounds F hr hr1 x hF
  have hTT (u : ℝ) (hu : u∈Icc (0:ℝ) 1) (z : E×E) : ‖T (u,z)‖ ≤ (1+B)*(1+‖z‖) := by
    have hd (s : ℝ) : HasDerivAt (fun t => T (t,z)) (velocity T (s,z)) s := by
      change HasDerivAt (T ∘ fun t => (t,z)) (fderiv ℝ T (s,z) (1,0)) s
      exact ((hT.differentiable (by norm_num) (s,z)).hasFDerivAt).comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s z))
    have hh := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (hd s).hasDerivWithinAt) (fun s h => (hVel s h z).1) h01 hu
    rw [h0,sub_zero,Real.norm_of_nonneg hu.1] at hh
    have hn := norm_le_norm_sub_add (T (u,z)) z
    have e := mul_le_of_le_one_right (show 0≤B*(1+‖z‖) by positivity) hu.2
    linarith
  have hInv (u : ℝ) (hu : u∈Icc (0:ℝ) 1) (z : E×E) :
      IsUnit (A u z) ∧ ‖Ring.inverse (A u z)‖≤(1-(k:ℝ))⁻¹ := by
    let C := fun y : E×E => correction F hr hr1 u (x,y)
    have hC : ContDiff ℝ 2 C := (correction_contDiff F hr hr1 u hF (by norm_num)).comp
      (contDiff_const.prodMk contDiff_id)
    have hLC : LipschitzWith k C := by
      change LipschitzWith k (correction F hr hr1 u ∘ fun y : E×E => (x,y))
      simpa using (hLip u hu).comp ((LipschitzWith.const x).prodMk LipschitzWith.id)
    let D := fderiv ℝ C z
    have hd := (hC.differentiable (by norm_num) z).hasFDerivAt
    have hN : ‖D‖≤k := hd.le_of_lipschitz hLC
    have hks : (k:ℝ)<1 := by exact_mod_cast hk
    have hUnit : IsUnit (1-D) := isUnit_one_sub_of_norm_lt_one (x:=D) (hN.trans_lt hks)
    have he : A u z = 1-D :=
      ((hasFDerivAt_id z).sub hd : HasFDerivAt (fun y => T (u,y)) (1-D) z).fderiv
    let U : (E×E)≃L[ℝ](E×E) := ContinuousLinearEquiv.ofUnit hUnit.unit
    rw [he,← hUnit.unit_spec,Ring.inverse_unit]
    exact ⟨hUnit.unit.isUnit,inverse_norm_bound U hks hN hUnit.unit_spec⟩
  have hVm (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : AEStronglyMeasurable (V u) μ := by
    have hVC : ContDiff ℝ 1 (fun z => velocity T (u,z)) :=
      (ContinuousLinearMap.apply ℝ (E×E) ((1,0):ℝ×(E×E))).contDiff.comp
        ((hT.fderiv_right (show (1:ℕ∞ω)+1≤2 by norm_num)).comp (contDiff_const.prodMk contDiff_id))
    have hVi : Continuous (fun z => Ring.inverse (A u z)) := by
      apply continuous_iff_continuousAt.mpr
      intro z
      change ContinuousAt (Ring.inverse ∘ A u) z
      have hunit := (hInv u hu z).1
      let e : ((E×E)→L[ℝ](E×E))ˣ := hunit.unit
      have hI := (hasFDerivAt_ringInverse (𝕜:=ℝ) (R:=((E×E)→L[ℝ](E×E))) e).continuousAt
      have he : (e : (E×E)→L[ℝ](E×E))=A u z := hunit.unit_spec
      rw [he] at hI
      exact hI.comp ((hA u).continuousAt (x:=z))
    have hPot : Continuous (fderiv ℝ (referencePotential (E:=E))) := by
      have hP : ContDiff ℝ 1 (referencePotential (E:=E)) := by
        unfold referencePotential quadratic
        simp_rw [← real_inner_self_eq_norm_sq]
        exact (contDiff_const.mul (ContDiff.inner ℝ contDiff_fst contDiff_fst)).add
          (contDiff_const.mul (ContDiff.inner ℝ contDiff_snd contDiff_snd))
      exact hP.continuous_fderiv one_ne_zero
    have hg (z : E×E) : referenceCovector (T (u,z)) = fderiv ℝ referencePotential (T (u,z)) :=
      (refPotential_derivative (T (u,z))).fderiv.symm
    simp_rw [V,hg]
    exact (((hPot.comp (hs u).continuous).clm_apply hVC.continuous).sub
      ((traceCLM (E:=E×E)).continuous.comp
        (hVi.clm_comp (hVC.continuous_fderiv one_ne_zero)))).aestronglyMeasurable
  let W := 4*B*(1+B)+‖traceCLM (E:=E×E)‖*((1-(k:ℝ))⁻¹*B)
  have hks : (k:ℝ)<1 := by exact_mod_cast hk
  have h1k : 0≤(1-(k:ℝ))⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hks.le)
  have hW : 0≤W := by unfold W; positivity
  let C := fun z : E×E => W*(1+‖z‖^2)
  have hCI : Integrable C μ := ((integrable_const (c:= (1:ℝ))).add hμ).const_mul W
  have hb (u : ℝ) (hu : u∈Icc (0:ℝ) 1) (z : E×E) : ‖V u z‖≤C z := by
    let a := ‖z‖
    have ha : 0≤a := norm_nonneg _
    have h1 : |referenceCovector (T (u,z)) (velocity T (u,z))|≤4*B*(1+B)*(1+a^2) := by
      calc
        _ ≤ 2*‖T (u,z)‖*‖velocity T (u,z)‖ := gaussian_covector_bound _ _
        _ ≤ 2*((1+B)*(1+a))*(B*(1+a)) := by gcongr; exact hTT u hu z; exact (hVel u hu z).1
        _ = (2*B*(1+B))*(1+a)^2 := by ring
        _ ≤ (2*B*(1+B))*(2*(1+a^2)) := by
          exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (a-1)]) (by positivity)
        _ = _ := by ring
    have h2 := trace_abs_bound ((Ring.inverse (A u z)).comp (fderiv ℝ (fun a => velocity T (u,a)) z))
    have h2' : |LinearMap.trace ℝ (E×E) ((Ring.inverse (A u z)).comp
          (fderiv ℝ (fun a => velocity T (u,a)) z)).toLinearMap| ≤ ‖traceCLM (E:=E×E)‖*((1-(k:ℝ))⁻¹*B) := by
      refine h2.trans (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
        (norm_nonneg (traceCLM (E:=E×E))))
      exact mul_le_mul (hInv u hu z).2 (hVel u hu z).2 (norm_nonneg _) h1k
    have h3 := add_le_add h1 h2'
    rw [Real.norm_eq_abs]
    unfold V
    apply (abs_sub_le _ 0 _).trans
    simp only [sub_zero,zero_sub,abs_neg]
    apply h3.trans
    unfold C W a
    nlinarith [mul_nonneg (show 0≤‖traceCLM (E:=E×E)‖*((1-(k:ℝ))⁻¹*B) by positivity)
      (sq_nonneg ‖z‖)]
  exact differentiate_from_zero μ J V C hJ0 hJm hVm hCI (fun z => by unfold C; positivity) hb hD ht

set_option maxHeartbeats 1800000 in
/-- The actual fresh input law is γ⊗γ. Its expected canonical RN
defect is the real relative entropy of the transported law. -/
theorem actual_gaussian_clock_KL
    (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1)
    (hF : ∀ t : ℝ, 0<t → t≤1 → ContDiff ℝ 2 (F.force t))
    (x : E) {k : NNReal} (hLip : ∀ t∈Icc (0:ℝ) 1, LipschitzWith k (correction F hr hr1 t)) (hk : k<1)
    {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    let Q := reference E
    let T := fun y : ℝ×(E×E) => phi0 F hr hr1 y.1 (x,y.2)
    let A := fun u z => fderiv ℝ (fun w => T (u,w)) z
    let V := fun u z => referenceCovector (T (u,z)) (velocity T (u,z)) -
        LinearMap.trace ℝ (E×E) ((Ring.inverse (A u z)).comp
          (fderiv ℝ (fun a => velocity T (u,a)) z)).toLinearMap
    InformationTheory.klDiv (Q.map (fun z => T (t,z))) Q ≠ (⊤:ENNReal) ∧
      HasDerivAt (fun u => (InformationTheory.klDiv (Q.map (fun z => T (u,z))) Q).toReal)
        (∫ z,V t z ∂Q) t := by
  intro Q T A V
  let : IsProbabilityMeasure Q := inferInstanceAs
    (IsProbabilityMeasure ((stdGaussian E).prod (stdGaussian E)))
  let J := fun u z => Real.log (referenceDensity z)-Real.log (referenceDensity (T (u,z)))-
    Real.log (A u z).det
  have hQ2 : Integrable (fun z : E×E => ‖z‖^2) Q := reference_second_moment
  have hD (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
      Integrable (J u) Q ∧ Integrable (V u) Q ∧
        HasDerivAt (fun u => ∫ z,J u z ∂Q) (∫ z,V u z ∂Q) u :=
    actual_one_node_expectation F hr hr1 hF x hLip hk Q hQ2 hu
  have hL (u : ℝ) (hu : u∈Ioo (0:ℝ) 1) :
      InformationTheory.klDiv (Q.map (fun z => T (u,z))) Q ≠ (⊤:ENNReal) ∧
        (InformationTheory.klDiv (Q.map (fun z => T (u,z))) Q).toReal = ∫ z,J u z ∂Q := by
    let B := fun z => T (u,z)
    let R := Q.map B
    have h01 : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le,hu.2.le⟩
    obtain ⟨hAC,hRN⟩ := phi0_source_RN F hr hr1 u (hLip u h01) hk
      (fun s hs hs' => (hF s hs hs').of_le (by norm_num)) x
    have hTm : Measurable B :=
      (((phi0_clock_contDiff F hr hr1 hF x).continuous).comp
        (continuous_const.prodMk continuous_id)).measurable
    have hRm : IsProbabilityMeasure R :=
      (Measure.isProbabilityMeasure_map_iff hTm.aemeasurable).2 inferInstance
    have hI : Integrable (llr R Q) R :=
      (integrable_map_measure (measurable_llr _ _).aestronglyMeasurable hTm.aemeasurable).2
        ((hD u hu).1.congr hRN.symm)
    refine ⟨InformationTheory.klDiv_ne_top hAC hI,?_⟩
    change (InformationTheory.klDiv R Q).toReal = _
    rw [InformationTheory.toReal_klDiv hAC hI,probReal_univ,probReal_univ,add_sub_cancel_right,
      integral_map hTm.aemeasurable (measurable_llr _ _).aestronglyMeasurable]
    exact integral_congr_ae hRN
  exact ⟨(hL t ht).1, ((hD t ht).2.2).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) (fun u hu => (hL u hu).2))⟩

end Source
end
end ColdStartV13.LocalZeroGainExpectation
