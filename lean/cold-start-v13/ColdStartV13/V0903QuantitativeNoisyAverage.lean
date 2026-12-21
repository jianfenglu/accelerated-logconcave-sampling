import ColdStartV13.V0903QuantitativeSignedRead
import ColdStartV13.VisitTerminalTrueCurvaturePrice
import ColdStartV13.VisitTerminalBracketEndpointBudget
import ColdStartV13.VisitBracketProbability

/-! Actual upper costs are true Bochner integrals in p, identified with
the corresponding positive-energy bracket before summing any length rows. -/
namespace ColdStartV13.V0903QuantitativeNoisyAverage
open Set Real MeasureTheory ProbabilityTheory
open VisitTerminalTrueCurvaturePrice (upper)
open VisitTerminalCalibratedDirect (hi measurable_hi)
open VisitTerminalPricedMeasurable (squared contraction)
open VisitPrecisionAverage (average endPoint)
open VisitTerminalBracketEndpointBudget (bracket_eq)
open OuterTableColumns (bracketMeasure)
open scoped ENNReal
noncomputable section
variable {A S E:Type*}[MeasurableSpace A][MeasurableSpace S][MeasurableSpace.CountablyGenerated S]
    [NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]
local notation "γ" => stdGaussian E

theorem actual {m:ℕ}{L:ℝ}(hL:1≤L)(μ:Measure A)[IsProbabilityMeasure μ]
    (Y:A→S)(mY:Measurable Y)(T:A→Fin m→E)(mT:Measurable T)(X:A→E)(mX:Measurable X)(η:Fin m→ℝ)
    (U F HZ:A→E)(mU:Measurable U)(mF:Measurable F)(mH:Measurable HZ)
    (iU:MemLp U 2 μ)(iF:MemLp F 2 μ)(iH:MemLp HZ 2 μ)(Ω K:ℝ→ℝ≥0∞)
    (point:∀p∈Ioc 10 (endPoint L),
      ENNReal.ofReal (upper μ Y T X U η p+upper μ Y T X F η p)≤Ω p ∧
      ENNReal.ofReal (upper μ Y T X HZ η p)=K p):
    let j:=average L (fun p=>upper μ Y T X U η p+upper μ Y T X F η p)
    let k:=average L (upper μ Y T X HZ η)
    0≤j ∧ 0≤k ∧ ENNReal.ofReal j≤∫⁻p,Ω p ∂bracketMeasure L ∧
      ENNReal.ofReal k=∫⁻p,K p ∂bracketMeasure L:=by
  intro j k
  let ρ:=bracketMeasure L
  let : IsProbabilityMeasure ρ:=VisitBracketProbability.bracket_probability hL
  let u:=upper μ Y T X
  have nn(G:A→E)(p:ℝ):0≤u G η p:=integral_nonneg (fun _=>sq_nonneg _)
  have mt:=measurable_hi Y mY T mT X mX η
  have i(G:A→E)(mg:Measurable G)(ig:MemLp G 2 μ):Integrable (u G η) ρ:=by
    have mm:Measurable (u G η):=squared (μ.prod γ) _ mt (G ∘ Prod.fst) (mg.comp measurable_fst)
      ((ig.comp_fst γ).integrable (by norm_num))
    apply Integrable.of_bound mm.aestronglyMeasurable (∫z,‖G z.1‖^2 ∂μ.prod γ)
    exact ae_of_all _ (fun p=>by
      rw [Real.norm_of_nonneg (nn G p)]
      exact contraction (μ.prod γ) _ (mt.comp measurable_prodMk_left) _ (ig.comp_fst γ))
  have nj(p:ℝ):0≤u U η p+u F η p:=add_nonneg (nn U p) (nn F p)
  have ij:Integrable (fun p=>upper μ Y T X U η p+upper μ Y T X F η p) (bracketMeasure L):=(i U mU iU).add (i F mF iF)
  have ik:=i HZ mH iH
  have supp:∀ᵐp ∂ρ,p∈Ioc (10:ℝ) (endPoint L):=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  dsimp only [j,k]
  rw [←bracket_eq hL,←bracket_eq hL]
  refine ⟨integral_nonneg nj,integral_nonneg (nn HZ),?_,?_⟩
  · rw [ofReal_integral_eq_lintegral_ofReal ij (ae_of_all _ nj)]
    exact lintegral_mono_ae (supp.mono fun p hp=>(point p hp).1)
  · rw [ofReal_integral_eq_lintegral_ofReal ik (ae_of_all _ (nn HZ))]
    exact lintegral_congr_ae (supp.mono fun p hp=>(point p hp).2)

end
end ColdStartV13.V0903QuantitativeNoisyAverage
#assert_standard_axioms ColdStartV13.V0903QuantitativeNoisyAverage.actual
