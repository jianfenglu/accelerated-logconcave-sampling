import ColdStartV13.V0903TimeRoughNative
import ColdStartV13.V0903TimePrecisionMarks

namespace ColdStartV13.V0903TimePrecisionNative
open MeasureTheory ProbabilityTheory Real Set ContinuousLinearMap
open VisitArrayConditioning (Space ArraySpace)
open VisitNativeAncestralDensity (State vol)
open VisitTerminalPaddedFrame (act ncol)
open VisitTerminalFrozenSide (side slot)
open VisitComplementDensity (pairDensity stdDensity_contDiff stdDensity_pos)
open V0903TimePhysicalKL (fullRead keptRead fullRead_apply keptRead_apply)
open V0903TimeTwoNoise (shear)
open V0903TimeScoreCoordinates (mark Domain gaussian)
open RelativeDeBruijn (densityLaw logRatio)
open V0903ShearDefect (momentum)
open scoped MeasureTheory
noncomputable section
variable {d m:ℕ}
local notation "X" => Space d
local notation "S" => State d (m+1)
local notation "Z" => (S×X)×X
local notation "A" => (X×X)×X

/-- Exact equality of the *two different score versions* in the time
and precision equations, including the unsmoothed side Y,N. The fresh
Gaussian cancels after the two true projections on the original tape.
No postulated equality of conditional scores or Gaussian regression is
used. -/
theorem actual (μ:Measure S)[IsProbabilityMeasure μ](f:S→ℝ)(lf:μ=densityLaw (vol d (m+1)) f)
    (cf:ContDiff ℝ 2 f)(pf:∀x,0<f x)(im:MemLp (_root_.id:S→S) 2 μ)
    (η:Fin m→ℝ)(i:Fin m){β:ℝ}(hb:β∈Ioo (0:ℝ) 1)
    (a:(X×X)→ℝ)(b:X→ℝ)(ca:ContDiff ℝ 2 a)(cb:ContDiff ℝ 2 b)(pa:∀x,0<a x)(pb:∀x,0<b x)
    (F:A→ℝ)(F':X×X→ℝ):
    let γ:=stdGaussian X
    let B:=μ.prod γ
    let P:=B.prod γ
    let T:=fullRead (d:=d) η i β
    let D: A→L[ℝ](X×X):=(shear (1/2)).prodMap (ContinuousLinearMap.id ℝ X)
    let U:=D.comp T
    let ν:=(volume:Measure X).prod (volume:Measure X)
    let τ:=ν.prod (volume:Measure X)
    let g:=pairDensity (E:=X) a
    let q:=pairDensity (E:=X) b
    let w:=mark (logRatio F g) (inr ℝ (X×X) X)
    let v:=mark (logRatio F' q) (inr ℝ X X)
    P.map T=densityLaw τ F → Domain («X»:=X) τ F g →
    P.map U=densityLaw ν F' → Domain («X»:=X) ν F' q →
    let n:=side (d:=d) (ncol η i)
    let e:=slot (d:=d) (act η)
    (fun z=>w (T z)-v (U z))=ᵐ[P] fun z=>momentum B n e β z-momentum B (shear (1/2) ∘ n) e β z := by
  intro γ B P T D U ν τ g q w v L₀ d₀ L₁ d₁ n e
  have sq:β^2<1:=by nlinarith [mul_pos (sub_pos.mpr hb.2) (show 0<1+β by linarith [hb.1])]
  let I:=ContinuousLinearMap.id ℝ A
  let σ:=sqrt (1-β^2)
  let o:=fun z:Z=>V0903OUFibre.observe β (e z.1,z.2)
  let G:=fun z:Z=>o z-σ⁻¹ • z.2
  let M₀:=MeasurableSpace.comap T inferInstance
  let M₁:=MeasurableSpace.comap U inferInstance
  let :MeasurableSpace Z:=Prod.instMeasurableSpace
  let :ν.IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  let :τ.IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  have cG:ContDiff ℝ 2 g:=(ca.comp contDiff_fst).mul (stdDensity_contDiff.comp contDiff_snd)
  have cQ:ContDiff ℝ 2 q:=(cb.comp contDiff_fst).mul (stdDensity_contDiff.comp contDiff_snd)
  have pG(y:A):0<g y:=mul_pos (pa _) (stdDensity_pos _)
  have pQ(y:X×X):0<q y:=mul_pos (pb _) (stdDensity_pos _)
  have Q₀:=V0903TimeRoughNative.actual μ f lf cf pf im η i sq I (snd ℝ (X×X) X) (inr ℝ (X×X) X)
    (fun _=>rfl) (fun _=>rfl) τ F g cG pG d₀ (fun y v=>gaussian a (ca.differentiable (by norm_num)) pa y v) L₀
  have Q₁:=V0903TimeRoughNative.actual μ f lf cf pf im η i sq D (snd ℝ X X) (inr ℝ X X)
    (fun _=>rfl) (fun _=>by simp [D,shear]) ν F' q cQ pQ d₁ (fun y v=>gaussian b (cb.differentiable (by norm_num)) pb y v) L₁
  have et:⇑T=(fun z:Z=>(n z.1,o z)):=funext (fullRead_apply η i β)
  have eu:⇑U=(fun z:Z=>(shear (1/2) (n z.1),o z)):=funext (keptRead_apply η i β)
  have tO(z:Z):(T z).2=o z:=congrArg Prod.snd (congrFun et z)
  have uO(z:Z):(U z).2=o z:=congrArg Prod.snd (congrFun eu z)
  have q₀:(fun z=>w (T z))=ᵐ[P] P[G|M₀]:=by
    have h:=Q₀.1
    change (fun z=>w (T z))=ᵐ[P] P[(fun z=>(T z).2-σ⁻¹ • z.2)|M₀] at h
    simpa only [tO,G] using h
  have q₁:(fun z=>v (U z))=ᵐ[P] P[G|M₁]:=by
    have h:=Q₁.1
    change (fun z=>v (U z))=ᵐ[P] P[(fun z=>(U z).2-σ⁻¹ • z.2)|M₁] at h
    simpa only [uO,G] using h
  have eA:⇑e=(fun z:S×X=>V0903TimePhysicalKL.activeMap η z.1):=funext (V0903TimeTwoNoise.active η)
  have ie:Integrable e B:=by
    rw [eA]
    exact ((im.continuousLinearMap_comp (V0903TimePhysicalKL.activeMap η)).comp_fst γ).integrable (by norm_num)
  have R:=V0903TimePrecisionMarks.difference B n (shear (1/2) ∘ n) e n.continuous.measurable
    ((shear (1/2)).continuous.measurable.comp n.continuous.measurable) e.continuous.measurable ie hb
  have r:(fun z=>P[G|M₀] z-P[G|M₁] z)=ᵐ[P] fun z=>momentum B n e β z-momentum B (shear (1/2) ∘ n) e β z:=by
    dsimp only [M₀,M₁];rw [et,eu];exact R
  exact (q₀.sub q₁).trans r
end
end ColdStartV13.V0903TimePrecisionNative
#assert_standard_axioms ColdStartV13.V0903TimePrecisionNative.actual
