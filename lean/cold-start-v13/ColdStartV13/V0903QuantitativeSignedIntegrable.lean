import ColdStartV13.V0903QuantitativeDiagonalBorel
import ColdStartV13.VisitBracketProbability

/-! Integrability of C_f, C_(1/p) and C₀ in precision, on the same
original compact tape. No uniform conditional bound at fixed Y,N is needed. -/
namespace ColdStartV13.V0903QuantitativeSignedIntegrable
open Real Set MeasureTheory ProbabilityTheory
open V0903QuantitativeSignedRead (signed)
open VisitTerminalCalibratedDirect (lo hi measurable_hi)
open VisitPrecisionAverage (endPoint)
open OuterTableColumns (bracketMeasure)
open scoped MeasureTheory
noncomputable section
variable {A S E:Type*} [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace.CountablyGenerated S]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "γ" => stdGaussian E

theorem actual {m:ℕ}{L:ℝ}(hL:1≤L)(μ:Measure A)[IsProbabilityMeasure μ]
    (Y:A→S)(T:A→Fin m→E)(X U Z F:A→E)(mY:Measurable Y)(mT:Measurable T)(mX:Measurable X)
    (mU:Measurable U)(mZ:Measurable Z)(mF:Measurable F)(iU:MemLp U 2 μ)(iZ:MemLp Z 2 μ)(iF:MemLp F 2 μ)
    (η:Fin m→ℝ)(i:Fin m):
    let B:=μ.prod γ
    let P:=B.prod γ
    let upper:=fun p=>signed B (hi Y T X η p) (U ∘ Prod.fst) (Z ∘ Prod.fst)
    let low:=fun h p=>signed P (lo Y T X η i h p) (fun w=>U w.1.1) (fun w=>Z w.1.1+(1+h) • F w.1.1)
    Integrable upper (bracketMeasure L) ∧ Integrable (fun p=>low (1/p) p) (bracketMeasure L) ∧
      Integrable (fun p=>low 0 p) (bracketMeasure L):=by
  intro B P upper low
  let ρ:=bracketMeasure L
  let :IsProbabilityMeasure ρ:=VisitBracketProbability.bracket_probability hL
  have mh:=measurable_hi Y mY T mT X mX η
  have u:=iU.comp_fst γ
  have z:=iZ.comp_fst γ
  have mA:Measurable upper:=V0903QuantitativeSignedRead.borel B _ mh _ _ (mU.comp measurable_fst)
    (mZ.comp measurable_fst) (u.integrable (by norm_num)) (z.integrable (by norm_num))
  have A:Integrable upper ρ:=by
    apply (integrable_const ((∫w,‖U w.1‖^2 ∂B)+(∫w,‖Z w.1‖^2 ∂B))).mono' mA.aestronglyMeasurable
    exact ae_of_all _ fun p=>by
      rw [Real.norm_eq_abs]
      exact V0903QuantitativeSignedRead.bounded B _ (mh.comp measurable_prodMk_left) _ _ u z
  have supp:∀ᵐ p ∂ρ,p∈Ioc (10:ℝ) (endPoint L):=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  have anyH(h:ℝ→ℝ)(mh:Measurable h)(bound:∀ᵐp ∂ρ,|1+h p|≤2):Integrable (fun p=>low (h p) p) ρ:=
    V0903QuantitativeDiagonalBorel.integrable ρ P _
      (V0903QuantitativeDiagonalBorel.low Y mY T mT X mX η i h mh) _ (measurable_const.add mh) 2 bound _ _ _
      (mU.comp (measurable_fst.comp measurable_fst)) (mZ.comp (measurable_fst.comp measurable_fst))
      (mF.comp (measurable_fst.comp measurable_fst)) (u.comp_fst γ) (z.comp_fst γ) ((iF.comp_fst γ).comp_fst γ)
  refine ⟨A,anyH _ (measurable_const.div measurable_id) ?_,anyH _ measurable_const ?_⟩
  · filter_upwards [supp] with p hp
    have hp₀:0<p:=by linarith [hp.1]
    have h:1/p≤1:=(div_le_one₀ hp₀).2 (by linarith [hp.1])
    rw [abs_of_nonneg (by positivity : 0≤1+1/p)]
    linarith
  · exact ae_of_all _ fun _=>by norm_num
end
end ColdStartV13.V0903QuantitativeSignedIntegrable
#assert_standard_axioms ColdStartV13.V0903QuantitativeSignedIntegrable.actual
