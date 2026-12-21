import ColdStartV13.VisitImpulseNativeOpeningRead

/-! Integrability of the original driven opening scalar, using its paid
absolute first moment at exponent zero, independently of the full
quadrature proof. -/
namespace ColdStartV13.VisitImpulseNativeOpeningRead
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitCoefficientPhysicalDyadic
open scoped ENNReal
noncomputable section

theorem integrable : ∃Amin:ℕ,∀{d:ℕ} (C:Data d) (_hA:Amin≤C.A)
    (μ:Measure (V (Fin d))) [IsProbabilityMeasure μ] (_hKL:klDiv μ (stdGaussian (V (Fin d)))≠⊤)
    (x:V (Fin d)) (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) {s p:ℝ}
    (_hs:s∈Icc (0:ℝ) (1/16)) (_hp:10≤p),
    Integrable (read C μ x i a ζ s p) (source C μ i a ζ s p):=by
  obtain ⟨Amin,HA⟩:=VisitImpulseLocalClockOriginPair.pair_fibre 0
  refine ⟨Amin,?_⟩
  intro d C hA μ _ hKL x i a ζ s p hs hp
  let F:=read C μ x i a ζ s p
  let ρ:=source C μ i a ζ s p
  let δ:ℝ:=(base C)⁻¹^0
  have hb : (∫⁻y,ENNReal.ofReal |F y| ∂ρ)≤
      ENNReal.ofReal δ + ENNReal.ofReal (δ*(3*p))*klDiv μ (stdGaussian (V (Fin d))):=
    HA C hA μ hKL x i a ζ hs hp
  have hf : (∫⁻y,ENNReal.ofReal |F y| ∂ρ)<⊤:=
    hb.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hKL)⟩)
  refine ⟨(read_cont C μ x i a ζ s p hp).aestronglyMeasurable,?_⟩
  exact (hasFiniteIntegral_iff_norm F).2 (by simpa only [Real.norm_eq_abs] using hf)

end
end ColdStartV13.VisitImpulseNativeOpeningRead
#print axioms ColdStartV13.VisitImpulseNativeOpeningRead.integrable
