import ColdStartV13.V0903QuantitativeFirstCoordinate
import ColdStartV13.V0903TimePhysicalRead
import ColdStartV13.VisitTerminalBetaFlatFreshLaw
import ColdStartV13.VisitTerminalNativeUpperScores

/-! The Y member of C₀: shift the literal old Y coordinate while leaving
both new Gaussian draws unchanged. The reference force is measurable
from T. The source and observed laws below are the actual Haar densities. -/
namespace ColdStartV13.V0903QuantitativeZeroRegression
open MeasureTheory ProbabilityTheory Real InnerProductSpace ContinuousLinearMap
open VisitArrayConditioning (Space ArraySpace)
open VisitNativeAncestralDensity (State vol)
open VisitComplementDensity (pairDensity stdDensity_pos pairDensity_contDiff)
open RelativeDeBruijn (densityLaw logRatio)
open V0903TimeScoreCoordinates (mark mark_apply Domain)
open V0903TimePhysicalKL (fullRead fullRead_apply)
open scoped MeasureTheory Gradient
noncomputable section
variable {d m:ℕ}
local notation "X" => Space d
local notation "S" => State d (m+1)
local notation "Z" => (S×X)×X
local notation "A" => (X×X)×X
local notation "γ" => stdGaussian X
def yMap : X→L[ℝ]A := (ContinuousLinearMap.inl ℝ (X×X) X).comp (ContinuousLinearMap.inl ℝ X X)
theorem actual (μ:Measure S)[IsProbabilityMeasure μ](f:S→ℝ)(lf:μ=densityLaw (vol d (m+1)) f)
    (df:ContDiff ℝ 2 f)(pf:∀x,0<f x)(η:Fin m→ℝ)(i:Fin m)(β:ℝ)
    (F:A→ℝ)(J r:X→ℝ)(dj:Differentiable ℝ J){K:NNReal}(lj:LipschitzWith K (gradient J))
    (er:∀x,r x=exp (-J x))(U₀:S→X)(iu:MemLp U₀ 2 μ)
    (source:∀z q,inner ℝ (U₀ z) q=fderiv ℝ (log ∘ f) z (q,0)+inner ℝ (gradient J z.1) q):
    let T:=fullRead (d:=d) η i β
    let P:=(μ.prod γ).prod γ
    let V:=((volume:Measure X).prod volume).prod (volume:Measure X)
    let g:=pairDensity (E:=X) (pairDensity (E:=X) r)
    let u:=mark (logRatio F g) yMap
    P.map T=densityLaw V F → Domain («X»:=X) V F g →
    P[(fun z:Z=>U₀ z.1.1)|MeasurableSpace.comap T inferInstance]=ᵐ[P] u ∘ T:=by
  intro T P V g u lv dom
  let M:=((vol d (m+1)).prod (volume:Measure X)).prod (volume:Measure X)
  let old:=pairDensity (E:=X) (pairDensity (E:=X) f)
  let Y:A→L[ℝ]X:=(fst ℝ X X).comp (fst ℝ (X×X) X)
  let U:=fun z:Z=>U₀ z.1.1
  let A₀:=densityLaw V F
  let : (vol d (m+1)).IsAddHaarMeasure:=by unfold vol;infer_instance
  let : ((vol d (m+1)).prod (volume:Measure X)).IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  let : M.IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  let : V.IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  let : IsProbabilityMeasure A₀:=by
    change IsProbabilityMeasure (densityLaw V F);rw [←lv];infer_instance
  have left:(μ.prod γ)=densityLaw ((vol d (m+1)).prod volume) (pairDensity (E:=X) f):=by
    rw [lf];exact VisitTerminalBetaFlatFreshLaw.actual _ f df.continuous.measurable (fun z=>(pf z).le)
  have p₁(z:S×X):0<pairDensity f z:=mul_pos (pf _) (stdDensity_pos _)
  have d₁:ContDiff ℝ 2 (pairDensity (E:=X) f):=(df.comp contDiff_fst).mul (VisitComplementDensity.stdDensity_contDiff.comp contDiff_snd)
  have pp(z:Z):0<old z:=mul_pos (p₁ _) (stdDensity_pos _)
  have cp:ContDiff ℝ 2 old:=(d₁.comp contDiff_fst).mul (VisitComplementDensity.stdDensity_contDiff.comp contDiff_snd)
  have lP:P=densityLaw M old:=by
    dsimp only [P,old,M];rw [left];exact VisitTerminalBetaFlatFreshLaw.actual _ _ d₁.continuous.measurable (fun z=>(p₁ z).le)
  let : IsProbabilityMeasure (densityLaw M old):=lP ▸ (inferInstance:IsProbabilityMeasure P)
  obtain ⟨pF,cF,cL,lp,co⟩:=dom
  have M₂:MemLp U 2 P:=(iu.comp_fst γ).comp_fst γ
  let G:=gradient J
  have gl:LipschitzWith K (fun x=>G x-G 0):=by
    intro x y;simp only [edist_sub_right];exact lj x y
  have g₂:MemLp (G ∘ Y) 2 A₀:=by
    have t:=gl.comp_memLp (by simp) (co Y)
    exact (t.add (memLp_const (G 0))).ae_eq (ae_of_all _ (fun _=>by simp [Function.comp_apply]))
  have cu:Continuous u:=V0903TimeScoreCoordinates.continuous_mark _ cL _
  let base:=stdOrthonormalBasis ℝ X
  have each(k:Fin (Module.finrank ℝ X)):∀ᵐz ∂P,
      inner ℝ (base k) (P[U|MeasurableSpace.comap T inferInstance] z)=inner ℝ (base k) (u (T z)):=by
    let q:=base k
    let L:=innerSL ℝ q
    let v:Z:=(((q,0),0),0)
    let B:=fun w:A=>L (G (Y w))
    have mv:Measurable B:=L.continuous.measurable.comp (lj.continuous.measurable.comp Y.continuous.measurable)
    have tv:T v=((q,0),0):=by
      change fullRead η i β (((q,0),0),0)=_
      simp [V0903TimePhysicalKL.fullRead,V0903TimePhysicalKL.activeMap,V0903TimePhysicalKL.mean,VisitNativeTraceRead.peek]
    have src(z:Z):L (U z)=fderiv ℝ (log ∘ old) z v+B (T z):=by
      rw [show L (U z)=inner ℝ (U₀ z.1.1) q from by change inner ℝ q (U₀ z.1.1)=_;rw [real_inner_comm],source]
      change _=fderiv ℝ (log ∘ old) z (((q,0),0),0)+_
      rw [V0903QuantitativeFirstCoordinate.twice f (df.differentiable (by norm_num)) pf]
      change _+inner ℝ (G z.1.1.1) q=_+inner ℝ q (G z.1.1.1)
      rw [real_inner_comm (G _) q]
    have dst(w:A):L (u w)=fderiv ℝ (log ∘ F) w (T v)+B w:=by
      rw [show L (u w)=inner ℝ (u w) q from by change inner ℝ q (u w)=_;rw [real_inner_comm],mark_apply,tv]
      change fderiv ℝ (logRatio F g) w ((q,0),0)=_+inner ℝ q (gradient J w.1.1)
      rw [V0903QuantitativeFirstCoordinate.relative F (cF.differentiable (by norm_num)) pF r J dj er,
        real_inner_comm (gradient J w.1.1) q,inner_gradient_left]
    have h:=VisitTerminalUpperScoreRegression.true_score M V old F (cp.differentiable (by norm_num)) pp
      (cF.differentiable (by norm_num)) pF T (lP ▸ lv) v B mv (L ∘ U) (L ∘ u) (L.continuous.comp cu).measurable
      src dst (lP ▸ L.integrable_comp (M₂.integrable (by norm_num))) (L.integrable_comp ((lp yMap).integrable (by norm_num)))
      (L.integrable_comp (g₂.integrable (by norm_num)))
    rw [←lP] at h
    exact (L.comp_condExp_comm (m:=MeasurableSpace.comap T inferInstance) (M₂.integrable (by norm_num))).trans h
  filter_upwards [ae_all_iff.mpr each] with z hz
  exact ext_inner_left_basis base.toBasis hz
end
end ColdStartV13.V0903QuantitativeZeroRegression
#assert_standard_axioms ColdStartV13.V0903QuantitativeZeroRegression.actual
