import ColdStartV13.V0903SeedGaussianKL
import ColdStartV13.VisitImpulseNativeLagBill
import ColdStartV13.LocalZeroGainInverse
import ColdStartV13.VisitChartContinuity
import ColdStartV13.VisitJointPhaseWhite
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! The actual Gaussian local zero-gain logarithm is paid by its original
native spatial lag covector. The packed coordinate is an exact Hilbert
coordinate change of the same W/G pair, and the signed log is unchanged. -/
namespace ColdStartV13.V0903SeedGaussianFibre
open MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap WithLp
open ComparisonTableTree VisitArrayConditioning VisitComplementDensity RelativeDeBruijn
open LocalZeroGainBlock LocalZeroGainRN LocalZeroGainLag LocalZeroGainCoordinates
open VisitImpulseNativeLagBill VisitImpulseNativeLagFixture VisitJointPhaseWhite
open VisitChartContinuity VisitChartDivergence ClockLagDifferential
open scoped ContDiff ENNReal NNReal
noncomputable section
variable {d p : ℕ} {q L r : ℝ}
local notation "X" => Space d
local notation "B" => X×X
local notation "J" => Joint X

private theorem packed_log (z : B) :
    Real.log (stdDensity (WithLp.toLp 2 z)) =
      Real.log (((Real.sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ J) - referencePotential z := by
  have hC : 0 < ((Real.sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ J := by
    positivity [Real.pi_pos]
  rw [stdDensity,Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_exp,
    WithLp.prod_norm_sq_eq_of_L2]
  simp only [referencePotential,ExactLMCMixing.quadratic]
  change _ + (- (‖z.1‖^2+‖z.2‖^2)/2) = _
  ring

set_option maxHeartbeats 800000 in
theorem actual (F : Frame p q L X) (hr : 0<r) (hr1 : r≤1) (u : ℝ) {k : ℝ≥0}
    (hLip : LipschitzWith k (correction F hr hr1 u)) (hk : k<1)
    (hF : ∀ t : ℝ,0<t → t≤1 → ContDiff ℝ 3 (F.force t)) (x : X) {K : ℝ} (hK : 0≤K) :
    let Θ := fun z : B => phi0 F hr hr1 u (x,z)
    let S := fun z : B => ENNReal.ofReal
      (‖r⁻¹ • (hhatCLM Θ 0 z).comp (prodContinuousLinearEquiv 2 ℝ X X).toContinuousLinearMap‖^2)
    let D := fun z : B => VisitImpulsePhysicalFibreDefect.defect F hr hr1 u (x,z)
    (∫⁻ z,S z ∂reference X) ≤ ENNReal.ofReal K →
      Integrable D (reference X) ∧ (∫ z,D z ∂reference X) ≤ K := by
  intro Θ S D hS
  let Q := reference X
  obtain hdim | hdim := subsingleton_or_nontrivial J
  · let e := prodContinuousLinearEquiv 2 ℝ X X
    let : Subsingleton B := e.symm.injective.subsingleton
    have hId : Θ = id := funext (fun _=>Subsingleton.elim _ _)
    have hD : D = 0 := by
      funext z
      have hj := VisitImpulsePhysicalFibreDefect.jac_slice F hr hr1 u
        ((contDiff_snd.sub (correction_contDiff F hr hr1 u hF (by norm_num))).differentiable
          (by norm_num : (3:ℕ∞ω) ≠ 0)) x z
      change Real.log (referenceDensity z)-Real.log (referenceDensity (Θ z))-
        Real.log (VisitImpulsePhysicalFibreDefect.jac F hr hr1 u (x,z)).det = 0
      rw [hj,show (fun y=>phi0 F hr hr1 u (x,y))=Θ from rfl,hId]
      simp [ContinuousLinearMap.det]
    rw [hD]
    simpa using hK
  · let : Nontrivial J := hdim
    let b : J ≃L[ℝ] B := prodContinuousLinearEquiv 2 ℝ X X
    let R := fibreHomeomorph F hr hr1 u hLip hk x
    let e : J ≃ J := (b.toEquiv.trans R.toEquiv).trans b.symm.toEquiv
    have hT : ContDiff ℝ 3 Θ := contDiff_id.sub
      ((correction_contDiff F hr hr1 u hF (by norm_num)).comp (contDiff_const.prodMk contDiff_id))
    have hR : (R : B→B) = Θ := funext (fibreHomeomorph_apply F hr hr1 u hLip hk x)
    have he : (e : J→J) = b.symm ∘ Θ ∘ b := by funext v; exact congrArg b.symm (congrFun hR (b v))
    have hi : (e.symm : J→J) = b.symm ∘ R.symm ∘ b := rfl
    have hE : ContDiff ℝ 3 e := he ▸ b.symm.contDiff.comp (hT.comp b.contDiff)
    have hI : ContDiff ℝ 3 e.symm := hi ▸ b.symm.contDiff.comp
      ((LocalZeroGainInverse.fibreInverse_contDiff F hr hr1 u hLip hk hF (by norm_num) x).comp b.contDiff)
    let G := stdGaussian J
    let P := G.map e
    let f := obs e (stdDensity (E:=J))
    have hPp : IsProbabilityMeasure P :=
      (Measure.isProbabilityMeasure_map_iff hE.continuous.measurable.aemeasurable).2 inferInstance
    let : IsProbabilityMeasure P := hPp
    let : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure ((stdGaussian X).prod (stdGaussian X)))
    have hQa : IsProbabilityMeasure (Q.map Θ) :=
      (Measure.isProbabilityMeasure_map_iff hT.continuous.measurable.aemeasurable).2 inferInstance
    let : IsProbabilityMeasure (Q.map Θ) := hQa
    obtain ⟨hP,hf,hpos⟩ := VisitFullArrayChart.positive_C2_density_of_chart
      volume e hE hI stdDensity stdDensity_contDiff stdDensity_pos
    have hP' : P = densityLaw volume f := by
      change (stdGaussian J).map e = _
      rw [stdGaussian_eq_densityLaw]
      exact hP
    let ell := fun y : J=>Real.log (f y / stdDensity y)
    have hd : ContDiff ℝ 1 ell :=
      ((hf.of_le (by norm_num)).div (stdDensity_contDiff.of_le (by norm_num))
        (fun y=>(stdDensity_pos y).ne')).log (fun y=>(div_pos (hpos y) (stdDensity_pos y)).ne')
    have hJac (z : B) : (fderiv ℝ e (b.symm z)).det = (fderiv ℝ Θ z).det := by
      have ht : HasFDerivAt e (b.symm.toContinuousLinearMap.comp
          ((fderiv ℝ Θ z).comp b.toContinuousLinearMap)) (b.symm z) := by
        rw [he]
        exact b.symm.toContinuousLinearMap.hasFDerivAt.comp (b.symm z)
          (((hT.differentiable (by norm_num) z).hasFDerivAt.comp (b.symm z)
            b.toContinuousLinearMap.hasFDerivAt).congr_fderiv rfl)
      rw [ht.fderiv]
      exact LinearMap.det_conj (fderiv ℝ Θ z).toLinearMap b.symm.toLinearEquiv
    have hpull : ell ∘ (fun z : B=>b.symm (Θ z)) = D := by
      funext z
      have h := congrFun (log_pull (hE.differentiable (by norm_num)) (hI.differentiable (by norm_num))
        stdDensity (fun y=>(stdDensity_pos y).ne')) (b.symm z)
      have hez : e (b.symm z)=b.symm (Θ z) := by rw [he]; simp
      change Real.log (f (e (b.symm z))) = Real.log (stdDensity (b.symm z))-logdet e (b.symm z) at h
      rw [hez] at h
      have hj := VisitImpulsePhysicalFibreDefect.jac_slice F hr hr1 u
        ((contDiff_snd.sub (correction_contDiff F hr hr1 u hF (by norm_num))).differentiable
          (by norm_num : (3:ℕ∞ω)≠0)) x z
      change Real.log (f (b.symm (Θ z)) / stdDensity (b.symm (Θ z))) =
        Real.log (referenceDensity z)-Real.log (referenceDensity (Θ z))-
          Real.log (VisitImpulsePhysicalFibreDefect.jac F hr hr1 u (x,z)).det
      have hfp : 0 < f (b.symm (Θ z)) := hpos _
      rw [Real.log_div hfp.ne' (stdDensity_pos _).ne',h,logdet,hJac,Real.log_abs,hj]
      change Real.log (stdDensity (WithLp.toLp 2 z))-
        Real.log (fderiv ℝ Θ z).det-Real.log (stdDensity (WithLp.toLp 2 (Θ z)))=_
      rw [packed_log,packed_log,logReferenceDensity_eq,logReferenceDensity_eq]
      ring
    have hscore (z : B) : fderiv ℝ ell (b.symm (Θ z)) = (hhatCLM Θ 0 z).comp b.toContinuousLinearMap := by
      have hF₂ (t : ℝ) (ht : 0<t) (ht' : t≤1) : ContDiff ℝ 2 (F.force t) :=
        (hF t ht ht').of_le (by norm_num)
      obtain ⟨ht,A,hA,_,_⟩ := VisitImpulseFibreInverse.native_local F hr hr1 u hLip hk hF₂ x z
      ext v
      let w := A.symm (b v)
      have hw : fderiv ℝ Θ z w=b v := by rw [←hA]; exact A.apply_symm_apply _
      have hj : fderiv ℝ D z w = fderiv ℝ ell (b.symm (Θ z)) v := by
        rw [←hpull]
        change fderiv ℝ (ell ∘ ((b.symm : B→J) ∘ Θ)) z w = _
        rw [fderiv_comp z (hd.differentiable (by norm_num) _)
          ((b.symm.differentiable _).comp z (hT.differentiable (by norm_num) z))]
        change fderiv ℝ ell (b.symm (Θ z)) (fderiv ℝ (b.symm ∘ Θ) z w) = _
        rw [fderiv_comp z (b.symm.differentiable _) (hT.differentiable (by norm_num) z)]
        simp only [ContinuousLinearEquiv.fderiv,ContinuousLinearMap.comp_apply,hw,
          ContinuousLinearEquiv.coe_coe,b.symm_apply_apply]
      have hde : D = fun y=>Real.log (referenceDensity y)-Real.log (referenceDensity (Θ y))-
          Real.log (fderiv ℝ Θ y).det := by
        funext y
        exact congrArg (fun M=>Real.log (referenceDensity y)-Real.log (referenceDensity (Θ y))-Real.log M.det)
          (VisitImpulsePhysicalFibreDefect.jac_slice F hr hr1 u
            ((contDiff_snd.sub (correction_contDiff F hr hr1 u hF₂ (by norm_num))).differentiable
              (by norm_num : (2:ℕ∞ω)≠0)) x y)
      rw [←hj,hde]
      have hlag := phi0_exact_lag F hr hr1 u hLip hk hF₂ x z w (0 : B→L[ℝ]ℝ)
      change _ = hhatCLM Θ 0 z (b v)
      rw [covector Θ 0 z _ ht.contDiffAt A hA]
      change _ = referenceCovector (Θ z) (fderiv ℝ Θ z w) -
        referenceCovector z (fderiv ℝ Θ z w) -
        weightedAdjointPair (referenceCovector z) 0
          (fun y => Ring.inverse (fderiv ℝ Θ y)-1) z (fderiv ℝ Θ z w) +
        (0 : B→L[ℝ]ℝ) (fderiv ℝ Θ z w-w) at hlag
      simpa only [hw,hhat,zero_apply,add_zero] using hlag
    have hG : Q.map b.symm = G := stdGaussian_product_toL2
    have hPmap : Q.map (fun z=>b.symm (Θ z))=P := by
      rw [show (fun z=>b.symm (Θ z)) = (e : J→J) ∘ b.symm from
          funext (fun z => by rw [he]; simp),←Measure.map_map hE.continuous.measurable
          b.symm.continuous.measurable,hG]
    have hGback : G.map b=Q := by
      rw [←hG,Measure.map_map b.continuous.measurable b.symm.continuous.measurable,
        show (b : J→B) ∘ b.symm = id from funext b.apply_symm_apply,Measure.map_id]
    have hm : Measurable (fun z : B=>b.symm (Θ z)) :=
      (b.symm.continuous.comp hT.continuous).measurable
    have hPback : P.map b=Q.map Θ := by
      rw [←hPmap,Measure.map_map b.continuous.measurable hm]
      congr 1
    have hL := V0903SeedGaussianKL.actual P f (hf.of_le (by norm_num)) hpos hP'
    change klDiv P G ≤ (2:ℝ≥0∞)⁻¹*∫⁻ y,ENNReal.ofReal (‖fderiv ℝ ell y‖^2) ∂P at hL
    have hEL : (∫⁻ y,ENNReal.ofReal (‖fderiv ℝ ell y‖^2) ∂P)≤ENNReal.ofReal K := by
      have hM : Measurable (fun y : J => ENNReal.ofReal (‖fderiv ℝ ell y‖^2)) :=
        ((hd.continuous_fderiv (by norm_num)).norm.pow 2).measurable.ennreal_ofReal
      rw [←hPmap,lintegral_map hM hm]
      apply le_trans (lintegral_mono (fun z=>?_)) hS
      rw [hscore]
      apply ENNReal.ofReal_le_ofReal
      change ‖(hhatCLM Θ 0 z).comp b.toContinuousLinearMap‖^2 ≤
        ‖r⁻¹ • (hhatCLM Θ 0 z).comp b.toContinuousLinearMap‖^2
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _)
        ((one_le_inv₀ hr).2 hr1)) 2
    have hkl : klDiv (Q.map Θ) Q ≤ ENNReal.ofReal K := calc
      _ ≤ klDiv P G := by
        rw [←hPback,←hGback]
        exact klDiv_map_le P G b.continuous.measurable
      _ ≤ (2:ℝ≥0∞)⁻¹ * (∫⁻ y,ENNReal.ofReal (‖fderiv ℝ ell y‖^2) ∂P) := hL
      _ ≤ _ := ((mul_le_mul' (by norm_num : (2:ℝ≥0∞)⁻¹≤1) hEL)).trans_eq (one_mul _)
    obtain ⟨hac,hInt⟩ := klDiv_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl)
    obtain ⟨_,hRN⟩ := phi0_source_RN F hr hr1 u hLip hk
      (fun t ht hu =>(hF t ht hu).of_le (by norm_num)) x
    have hEq : (fun z => llr (Q.map Θ) Q (Θ z)) =ᵐ[Q] D := by
      refine hRN.trans (ae_of_all _ (fun z=>?_))
      exact (congrArg (fun M=>Real.log (referenceDensity z)-Real.log (referenceDensity (Θ z))-Real.log M.det)
        (VisitImpulsePhysicalFibreDefect.jac_slice F hr hr1 u
          ((contDiff_snd.sub (correction_contDiff F hr hr1 u hF (by norm_num))).differentiable
            (by norm_num : (3:ℕ∞ω)≠0)) x z)).symm
    refine ⟨(hInt.comp_aemeasurable hT.continuous.measurable.aemeasurable).congr hEq,?_⟩
    calc
      _ = ∫ z,llr (Q.map Θ) Q (Θ z) ∂Q := (integral_congr_ae hEq).symm
      _ = ∫ z,llr (Q.map Θ) Q z ∂(Q.map Θ) :=
        (integral_map hT.continuous.measurable.aemeasurable hInt.aestronglyMeasurable).symm
      _ = (klDiv (Q.map Θ) Q).toReal :=
        (toReal_klDiv_of_measure_eq hac (by simp)).symm
      _ ≤ K := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl).trans_eq (ENNReal.toReal_ofReal hK)

end
end ColdStartV13.V0903SeedGaussianFibre

#assert_standard_axioms ColdStartV13.V0903SeedGaussianFibre.actual
#print axioms ColdStartV13.V0903SeedGaussianFibre.actual
