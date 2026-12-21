import ColdStartV13.RelativeDeBruijn
import Mathlib.MeasureTheory.Function.L2Space

namespace ColdStartV13.VisitTerminalBetaEntropyMomentumPayoffL2
open Real MeasureTheory
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal
noncomputable section
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The signed momentum logarithm pairing needs only the actual
momentum derivative of the relative log likelihood and the actual
observed velocity in L². No price on an untested position or
discarded score block enters the physical log cutoff. -/
theorem actual (m : Measure X) (f L : X→ℝ) (Q : E→L[ℝ]X) (V : X→E)
    (hf : Measurable f) (hf₀ : ∀x,0≤f x)
    (hV : MemLp V 2 (densityLaw m f)) (hL : MemLp L 2 (densityLaw m f))
    (hD : MemLp (fun x=>(fderiv ℝ L x).comp Q) 2 (densityLaw m f)) :
    Integrable (fun x=>f x*fderiv ℝ L x (Q (V x))) m ∧
      Integrable (fun x=>‖f x‖*(‖L x‖*‖Q (V x)‖)) m := by
  let P := densityLaw m f
  have hv := (memLp_two_iff_integrable_sq_norm hV.aestronglyMeasurable).mp hV
  have hl := (memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).mp hL
  have hd := (memLp_two_iff_integrable_sq_norm hD.aestronglyMeasurable).mp hD
  have hPair : Integrable (fun x=>fderiv ℝ L x (Q (V x))) P := by
    have hEv : Continuous (fun y : (E→L[ℝ]ℝ)×E=>y.1 y.2) :=
      continuous_fst.clm_apply continuous_snd
    refine (hd.add hv).mono'
      (hEv.comp_aestronglyMeasurable (hD.aestronglyMeasurable.prodMk hV.aestronglyMeasurable)) ?_
    apply ae_of_all
    intro x
    refine (((fderiv ℝ L x).comp Q).le_opNorm (V x)).trans ?_
    change ‖(fderiv ℝ L x).comp Q‖*‖V x‖≤‖(fderiv ℝ L x).comp Q‖^2+‖V x‖^2
    nlinarith only [sq_nonneg (‖(fderiv ℝ L x).comp Q‖-‖V x‖),
      sq_nonneg (‖(fderiv ℝ L x).comp Q‖),sq_nonneg (‖V x‖)]
  have hVQ := hV.continuousLinearMap_comp Q
  have hvQ := (memLp_two_iff_integrable_sq_norm hVQ.aestronglyMeasurable).mp hVQ
  have hLog : Integrable (fun x=>‖L x‖*‖Q (V x)‖) P := by
    refine (hl.add hvQ).mono' (hL.aestronglyMeasurable.norm.mul hVQ.aestronglyMeasurable.norm) ?_
    apply ae_of_all
    intro x
    rw [norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    change ‖L x‖*‖Q (V x)‖≤‖L x‖^2+‖Q (V x)‖^2
    nlinarith only [sq_nonneg (‖L x‖-‖Q (V x)‖),sq_nonneg (‖L x‖),sq_nonneg (‖Q (V x)‖)]
  have hPull (g : X→ℝ) (hg : Integrable g P) : Integrable (fun x=>f x*g x) m := by
    have H := (integrable_withDensity_iff_integrable_smul' (μ:=m)
      hf.ennreal_ofReal (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))).1 hg
    apply H.congr
    exact ae_of_all _ (fun x=>by
      change (ENNReal.ofReal (f x)).toReal • g x=f x*g x
      rw [ENNReal.toReal_ofReal (hf₀ x),smul_eq_mul])
  refine ⟨hPull _ hPair,(hPull _ hLog).congr (ae_of_all _ (fun x=>?_))⟩
  change f x*(‖L x‖*‖Q (V x)‖)=‖f x‖*(‖L x‖*‖Q (V x)‖)
  rw [norm_of_nonneg (hf₀ x)]

end
end ColdStartV13.VisitTerminalBetaEntropyMomentumPayoffL2
#print axioms ColdStartV13.VisitTerminalBetaEntropyMomentumPayoffL2.actual
