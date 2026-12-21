import ColdStartV13.V0903QuantitativeSignedRead
import ColdStartV13.VisitTerminalActualPrecisionPrice
import ColdStartV13.VisitTerminalWeightedRows
import ColdStartV13.VisitAdjointHilbertPair

/-! Borel canonical representatives for the signed diagonal and zero
pairings. The precision-dependent old field Z+(1+h)F is not fed as
a fixed field into a conditional-expectation measurability theorem. -/
namespace ColdStartV13.V0903QuantitativeDiagonalBorel
open MeasureTheory ProbabilityTheory Real InnerProductSpace MeasurableSpace
open VisitTerminalCalibratedDirect (lo)
open VisitTerminalPaddedFrame VisitTerminalFreeAxes VisitTerminalNoisyRow VisitTerminalRankLift VisitTerminalNativeRows
open V0903QuantitativeSignedRead (signed)
open scoped MeasureTheory
noncomputable section
variable {A S E P:Type*} [mA:MeasurableSpace A] [mS:MeasurableSpace S] [MeasurableSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem linear (μ:Measure A)[IsProbabilityMeasure μ](T:A→S)(mT:Measurable T)
    (U Z F:A→E)(iU:MemLp U 2 μ)(iZ:MemLp Z 2 μ)(iF:MemLp F 2 μ)(a:ℝ):
    signed μ T U (fun t=>Z t+a • F t)=signed μ T U Z+a*signed μ T U F:=by
  let t:=mS.comap T
  let :MeasurableSpace A:=mA
  let u:=μ[U|t]
  let z:=μ[Z|t]
  let f:=μ[F|t]
  have h:=VisitTerminalWeightedRows.linear μ T Z F (iZ.integrable (by norm_num)) (iF.integrable (by norm_num)) 1 a
  simp only [one_smul] at h
  have hu:=OUProjection.memLp_condExp mT.comap_le iU
  have hz:=OUProjection.memLp_condExp mT.comap_le iZ
  have hf:=OUProjection.memLp_condExp mT.comap_le iF
  have jz:= (VisitAdjointHilbertPair.inner_pair_energy μ u z hu hz).1
  have jf:= (VisitAdjointHilbertPair.inner_pair_energy μ u f hu hf).1
  change (∫v,inner ℝ (u v) (μ[(fun w=>Z w+a • F w)|t] v) ∂μ)=
    (∫v,inner ℝ (u v) (z v) ∂μ)+a*(∫v,inner ℝ (u v) (f v) ∂μ)
  rw [←integral_const_mul,←integral_add jz (jf.const_mul a)]
  apply integral_congr_ae
  filter_upwards [h] with v hv
  rw [hv,inner_add_right,real_inner_smul_right]

theorem borel [CountableOrCountablyGenerated P S] (μ:Measure A)[IsProbabilityMeasure μ]
    (T:P×A→S)(mT:Measurable T)(a:P→ℝ)(ma:Measurable a)(U Z F:A→E)
    (mU:Measurable U)(mZ:Measurable Z)(mF:Measurable F)(iU:MemLp U 2 μ)(iZ:MemLp Z 2 μ)(iF:MemLp F 2 μ):
    Measurable (fun p=>signed μ (fun v=>T (p,v)) U (fun v=>Z v+a p • F v)):=by
  have e(p:P):signed μ (fun v=>T (p,v)) U (fun v=>Z v+a p • F v)=
      signed μ (fun v=>T (p,v)) U Z+a p*signed μ (fun v=>T (p,v)) U F:=
    linear μ _ (mT.comp measurable_prodMk_left) U Z F iU iZ iF _
  simp only [e]
  exact (V0903QuantitativeSignedRead.borel μ T mT U Z mU mZ (iU.integrable (by norm_num)) (iZ.integrable (by norm_num))).add <|
    ma.mul (V0903QuantitativeSignedRead.borel μ T mT U F mU mF (iU.integrable (by norm_num)) (iF.integrable (by norm_num)))

/-- Uniform old-field second moments control the sign-changing integral, not
just the unsigned scalar cost. Only the coefficient needs a bound on support. -/
theorem integrable [CountableOrCountablyGenerated P S] (ρ:Measure P)[IsFiniteMeasure ρ]
    (μ:Measure A)[IsProbabilityMeasure μ](T:P×A→S)(mT:Measurable T)(a:P→ℝ)(ma:Measurable a)
    (C:ℝ)(bound:∀ᵐ p ∂ρ,|a p|≤C)(U Z F:A→E)(mU:Measurable U)(mZ:Measurable Z)(mF:Measurable F)
    (iU:MemLp U 2 μ)(iZ:MemLp Z 2 μ)(iF:MemLp F 2 μ):
    Integrable (fun p=>signed μ (fun v=>T (p,v)) U (fun v=>Z v+a p • F v)) ρ:=by
  let energy:=fun G:A→E=>∫v,‖G v‖^2 ∂μ
  have nG(G:A→E):0≤energy G:=integral_nonneg (fun _=>sq_nonneg _)
  have m:=borel μ T mT a ma U Z F mU mZ mF iU iZ iF
  apply (integrable_const (energy U+energy Z + C*(energy U+energy F))).mono' m.aestronglyMeasurable
  filter_upwards [bound] with p hp
  have mt:Measurable (fun v=>T (p,v)):=mT.comp (measurable_prodMk_left (x:=p))
  rw [Real.norm_eq_abs,linear μ _ mt U Z F iU iZ iF (a p)]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add (V0903QuantitativeSignedRead.bounded μ _ mt U Z iU iZ)
    (mul_le_mul hp (V0903QuantitativeSignedRead.bounded μ _ mt U F iU iF) (abs_nonneg _) (hp.trans' (abs_nonneg _)))

theorem low {m:ℕ}(Y:A→S)(mY:Measurable Y)(T:A→Fin m→E)(mT:Measurable T)(X:A→E)(mX:Measurable X)
    (η:Fin m→ℝ)(i:Fin m)(h:ℝ→ℝ)(mh:Measurable h):
    Measurable (fun z:ℝ×((A×E)×E)=>lo Y T X η i (h z.1) z.1 z.2):=by
  simp only [lo,obs,inflate_apply,evaluate,gain]
  fun_prop

end
end ColdStartV13.V0903QuantitativeDiagonalBorel
#assert_standard_axioms ColdStartV13.V0903QuantitativeDiagonalBorel.borel
#assert_standard_axioms ColdStartV13.V0903QuantitativeDiagonalBorel.integrable
#assert_standard_axioms ColdStartV13.V0903QuantitativeDiagonalBorel.low
