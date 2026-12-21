import ColdStartV13.V0903QuantitativeBorelRows
import ColdStartV13.V0903QuantitativeLengthKernel
import ColdStartV13.V0903TimeBorelWindow
import ColdStartV13.VisitBracketProbability
import ColdStartV13.VisitLengthDensity

/-! Borel length averages on the physical probability measure. Only continuity
in the length of each fixed density value is needed on the supported interval;
neither a chosen realization of a length nor a selected score ratio is used. -/
namespace ColdStartV13.V0903QuantitativeBorelLength
open Set Filter Real MeasureTheory ProbabilityTheory
open VisitArrayConditioning (Space)
open VisitNativeAncestralDensity (State)
open VisitNativeTraceRead (peek)
open VisitTerminalPaddedFrame (act ldir)
open VisitSubarrayCoordinates (spareCompletion)
open VisitTerminalCalibratedDirect (hi lo)
open VisitTerminalOriginalPhaseVectors (momentum position)
open V0903QuantitativeSignedRead (signed)
open V0903TimeOriginalFamily (fill)
open OuterTableColumns (bracketMeasure)
open scoped ProbabilityTheory
noncomputable section
variable {m d:ℕ}
local notation "X" => Space d
local notation "S" => State d (m+1)
local notation "γ" => stdGaussian X

theorem support {A:Type*}[MeasurableSpace A](μ:Measure A)(I:Set A)(mI:MeasurableSet I)
    (hs:∀ᵐs ∂μ,s∈I)(F:A→ℝ)(hF:Measurable fun s:I=>F s):
    AEStronglyMeasurable F μ:=by
  obtain ⟨G,mG,eG⟩:=(MeasurableEmbedding.subtype_coe mI).exists_measurable_extend hF (fun _=>inferInstance)
  exact mG.aestronglyMeasurable.congr (hs.mono fun s hs=>congrFun eG ⟨s,hs⟩)

/-- Includes h(p)=1/p and h(p)=0 for the interpolation argument;
the physical precision remains exactly p in all three reads. -/
theorem actual (Λ:Measure (X×X))[IsProbabilityMeasure Λ]
    (C:S≃S)(mc:Measurable C)(η:ℝ→Fin m→ℝ)(cη:Continuous η)(i:Fin m)
    (I:Set ℝ)(f:ℝ→S→ℝ)(mf:∀s∈I,Measurable (f s))
    (jf:∀s∈I,∀x,DifferentiableAt ℝ (fun t=>f t x) s)
    (df:∀s∈I,Differentiable ℝ (log ∘ f s))
    (J:X→ℝ)(mJ:Measurable (gradient J))(h:ℝ→ℝ)(mh:Measurable h)(L:ℝ)(hL:1≤L):
    let μ:=fun s=>(fill Λ (spareCompletion (η s))).map C
    let y:=fun z:S=>z.1
    let body:=fun z:S=>fun j:Fin m=>peek j.castSucc z
    let x:=peek (d:=d) (Fin.last m)
    let U:=fun s=>position (f s) J
    let Z:=fun s=>momentum (f s) (ldir (η s))
    let F:=fun s=>momentum (f s) (act (η s)-ldir (η s))
    (∀s∈I,MemLp (U s) 2 (μ s)) →
    (∀s∈I,∀ r,MemLp (momentum (f s) r) 2 (μ s)) →
    Measurable (fun s:I=>∫p,signed ((μ s).prod γ) (hi y body x (η s) p)
      (U s ∘ Prod.fst) (Z s ∘ Prod.fst) ∂bracketMeasure L) ∧
    Measurable (fun s:I=>∫p,signed (((μ s).prod γ).prod γ) (lo y body x (η s) i (h p) p)
      (fun z=>U s z.1.1) (fun z=>Z s z.1.1+(1+h p) • F s z.1.1) ∂bracketMeasure L):=by
  intro μ y body x U Z F iU iM
  let P:=I×ℝ
  let s:=fun w:P=>w.1.val
  let p:=fun w:P=>w.2
  have ms:Measurable s:=measurable_subtype_coe.comp measurable_fst
  have mp:Measurable p:=measurable_snd
  have mη:= (V0903TimeBorelPhysical.coeff η cη).measurable.comp ms
  obtain ⟨κ,hκ,eq⟩:=V0903QuantitativeLengthKernel.source Λ _ mη C mc
  let :IsMarkovKernel κ:=hκ
  have fB:=V0903TimeBorelWindow.source I f mf jf
  have mF:Measurable (Function.uncurry fun w:P=>f (s w)):=fB.comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨m₀,m₁⟩:=V0903QuantitativeBorelRows.actual κ η cη i s p (h ∘ p) ms mp (mh.comp mp) (fun w:P=>f (s w))
    mF (fun w=>df (s w) w.1.property) J mJ (fun w=>by rw [eq];exact iU (s w) w.1.property)
    (fun w r=>by rw [eq];exact iM (s w) w.1.property r)
  let :IsProbabilityMeasure (bracketMeasure L):=VisitBracketProbability.bracket_probability hL
  simp_rw [eq] at m₀ m₁
  exact ⟨m₀.stronglyMeasurable.integral_prod_right'.measurable,m₁.stronglyMeasurable.integral_prod_right'.measurable⟩
end
end ColdStartV13.V0903QuantitativeBorelLength
#assert_standard_axioms ColdStartV13.V0903QuantitativeBorelLength.actual
