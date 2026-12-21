import ColdStartV13.VisitPostChartComplementScore
import ColdStartV13.VisitPostChartActualPhaseFourth
import ColdStartV13.VisitTerminalUnitTaggedDensity
namespace ColdStartV13.VisitPostChartRawFourth
open MeasureTheory ProbabilityTheory InnerProductSpace WithLp Set
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitRawFullDensity ColdStartV13.VisitPostChartFourthTransport
open ColdStartV13.VisitPostChartComplementScore ColdStartV13.VisitTerminalUnitSource ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitFullArrayChart
open scoped ENNReal NNReal
noncomputable section
variable {X E Ω : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
def fill (Q : X→L[ℝ]E) (U : Ω→E) (z : (X×X)×Ω) := (z.1.1,replaceProjection Q z.1.2 (U z.2))
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace Ω] in
theorem fill_read (Q : X→L[ℝ]E) (hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ X) (U : Ω→E) (z : (X×X)×Ω) :
    readPair Q (fill Q U z)=z.1 ∧ remComp Q hQ (fill Q U z).2=remComp Q hQ (U z.2) := by
  constructor
  · exact Prod.ext rfl (read_replacement Q hQ _ _)
  · change remComp Q hQ (replaceProjection Q z.1.2 (U z.2))=remComp Q hQ (U z.2)
    have hRQ (w:X) : remComp Q hQ (Q w)=0 := by
      apply Subtype.ext
      change Q w-Q (Q.adjoint (Q w))=0
      have hw : Q.adjoint (Q w)=w := congrArg (fun T:X→L[ℝ]X=>T w) hQ
      rw [hw,sub_self]
    rw [replaceProjection_split,map_add,remComp_remainder,hRQ,add_zero]

theorem mem (μ : Measure (X×X)) [IsProbabilityMeasure μ] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (U : Ω→E) (hUm : Measurable U) (hU : HasLaw U (stdGaussian E) ν) (Q : X→L[ℝ]E)
    (hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ X) (f : X×X→ℝ) (hf : ∀z,0<f z)
    (hd : ContDiff ℝ 2 f) (hm : μ.map (WithLp.toLp 2)=densityLaw volume (f ∘ (@WithLp.ofLp 2 (X×X)))) :
    let law := (μ.prod ν).map (fill Q U)
    let g := productLift Q f
    law=densityLaw ((volume : Measure X).prod volume) g ∧ ContDiff ℝ 2 g ∧ (∀z,0<g z) ∧
      fourth law g ≤ 16*(fourth μ f+(∫⁻y,ENNReal.ofReal (‖y‖^4) ∂stdGaussian E)) := by
  intro law g
  let fJ := f ∘ (@WithLp.ofLp 2 (X×X))
  have hJ : ContDiff ℝ 2 fJ := hd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ X X).contDiff
  let T : X×E→L[ℝ]Joint X := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.toContinuousLinearMap.comp (readPair Q)
  let lik := fun z=>fJ (T z)/stdDensity (T z)
  have hli : ContDiff ℝ 2 lik := (hJ.comp T.contDiff).div (stdDensity_contDiff.comp T.contDiff) (fun z=>(stdDensity_pos _).ne')
  obtain ⟨h1,h2,hp⟩ := fixed_ambient_density lik hli (fun z=>div_pos (hf _) (stdDensity_pos _))
  exact ⟨(unit_law μ ν U hUm hU Q hQ fJ hJ hm).trans h1,h2,hp,by
    have hfill : Measurable (fill Q U) := by unfold fill replaceProjection;fun_prop
    let F := fun x=>ENNReal.ofReal (‖absScore f x‖^4)
    let G := fun w=>ENNReal.ofReal (‖U w‖^4)
    have hM (q : X×E→ℝ) : Measurable (fun x=>ENNReal.ofReal (‖absScore q x‖^4)) := by
      let : MeasurableSpace ((X×E)→L[ℝ]ℝ) := borel _
      let : BorelSpace ((X×E)→L[ℝ]ℝ) := ⟨rfl⟩
      exact ((measurable_fderiv ℝ (Real.log ∘ q)).norm.pow_const 4).ennreal_ofReal
    have hMF : Measurable F := by
      let : MeasurableSpace ((X×X)→L[ℝ]ℝ) := borel _
      let : BorelSpace ((X×X)→L[ℝ]ℝ) := ⟨rfl⟩
      exact ((measurable_fderiv ℝ (Real.log ∘ f)).norm.pow_const 4).ennreal_ofReal
    have hMG : Measurable G := (hUm.norm.pow_const 4).ennreal_ofReal
    unfold fourth
    dsimp only [law]
    rw [lintegral_map (hM g) hfill]
    calc
      _ ≤ ∫⁻z : (X×X)×Ω,(16:ℝ≥0∞)*(F z.1+G z.2) ∂μ.prod ν := by
        apply lintegral_mono;intro z
        have h := differential Q hQ f hf (hd.differentiable (by norm_num)) (fill Q U z)
        rw [(fill_read Q hQ U z).1,(fill_read Q hQ U z).2] at h
        have hr := ((remComp Q hQ).le_opNorm (U z.2)).trans (mul_le_of_le_one_left (norm_nonneg _) (read_bound Q hQ).2)
        have k := (pow_le_pow_left₀ (absScore g (fill Q U z)).opNorm_nonneg (h.trans (add_le_add_right hr _)) 4).trans
          (fourth_add _ _ (absScore f z.1).opNorm_nonneg (norm_nonneg _))
        have hh := ENNReal.ofReal_le_ofReal k
        have hFa : 0 ≤ ‖absScore f z.1‖^4 := pow_nonneg (absScore f z.1).opNorm_nonneg _
        have hGa : 0 ≤ ‖U z.2‖^4 := pow_nonneg (norm_nonneg _) _
        simpa only [F,G,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤16),ENNReal.ofReal_add hFa hGa,ENNReal.ofReal_ofNat] using hh
      _ = _ := by
        rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_left (f:=fun z:(X×X)×Ω=>F z.1) (g:=fun z=>G z.2) (hMF.comp measurable_fst)]
        have hF := (measurePreserving_fst (μ:=μ) (ν:=ν)).lintegral_comp hMF
        have hG := (measurePreserving_snd (μ:=μ) (ν:=ν)).lintegral_comp hMG
        rw [hF,hG]
        exact congrArg (fun a=>16*((∫⁻x,F x ∂μ)+a)) (hU.lintegral_comp (f:=fun y:E=>ENNReal.ofReal (‖y‖^4)) (by fun_prop))⟩
end
end ColdStartV13.VisitPostChartRawFourth
#print axioms ColdStartV13.VisitPostChartRawFourth.mem
