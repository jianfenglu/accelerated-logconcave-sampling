import ColdStartV13.V0903TimeProjectedError
import ColdStartV13.V0903TimeLeadingNative
import ColdStartV13.V0903TimeScoreSplit
namespace ColdStartV13.V0903TimeProjectedSign
open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open VisitArrayConditioning (Space)
open VisitNativeAncestralDensity (State vol)
open VisitTerminalOriginalPhaseVectors (momentum)
open VisitTerminalPaddedFrame (act)
open VisitFiniteGaussianProjection (TameRatio)
open VisitComplementDensity (pairDensity pairDensity_contDiff stdDensity_pos)
open V0903TimeScoreCoordinates (mark mark_apply Domain)
open RelativeDeBruijn (densityLaw logRatio)
open V0903TimePhysicalKL (fullRead)
open V0903TimeTwoNoise (shear)
open scoped MeasureTheory
noncomputable section
variable {d m:ℕ}
local notation "X" => Space d
local notation "S" => State d (m+1)
local notation "Z" => (S×X)×X
local notation "A" => (X×X)×X
local notation "E" => X×X
local notation "ip" => inner ℝ

def yinj : X→L[ℝ]A := (inl ℝ E X).comp (inl ℝ X X)
def ninj : X→L[ℝ]A := (inl ℝ E X).comp (inr ℝ X X)
def oinj : X→L[ℝ]A := inr ℝ E X

theorem eval₃ (F:A→ℝ) (x:A) (y n o:X):
    fderiv ℝ F x ((y,n),o)=ip (mark F yinj x) y+ip (mark F ninj x) n+ip (mark F oinj x) o := by
  simp only [mark_apply,←map_add]
  congr 1
  simp [yinj,ninj,oinj]

theorem eval₂ (F:E→ℝ) (x:E) (y o:X):
    fderiv ℝ F x (y,o)=ip (mark F (inl ℝ X X) x) y+ip (mark F (inr ℝ X X) x) o := by
  rw [mark_apply,mark_apply,←map_add]
  congr 1
  simp

/-- The three error rows and the signed leading physical pairing, all on
the original padded tape. Neither receiver is supplied a momentum score
regression: both are proved from the normalized observed density and the
same directional displacement of Gaussian noise. -/
theorem actual (μ:Measure S)[IsProbabilityMeasure μ](f:S→ℝ)(lf:μ=densityLaw (vol d (m+1)) f)
    (cf:ContDiff ℝ 2 f)(pf:∀x,0<f x)(tf:TameRatio f 1)(η:Fin m→ℝ)(i:Fin m)
    (mass:∑j,(η j)^2≤1/128){β:ℝ}(pos:0<β)(β₂:β^2<1)
    (k:E→ℝ)(l:X→ℝ)(ck:ContDiff ℝ 2 k)(cl:ContDiff ℝ 2 l)(pk:∀y,0<k y)(pl:∀y,0<l y)
    (F:A→ℝ)(F':E→ℝ)(gY gN gO:Z→X)(H:ℝ→ℝ)(s c:ℝ):
    let P:=(μ.prod (stdGaussian X)).prod (stdGaussian X)
    let v:=(volume:Measure X).prod (volume:Measure X)
    let n:=v.prod (volume:Measure X)
    let T:=fullRead (d:=d) η i β
    let D: A→L[ℝ]E:=(shear c).prodMap (ContinuousLinearMap.id ℝ X)
    let z:=fun x:Z=>momentum f (act η) x.1.1
    let W:=fun x:Z=>((c • z x+gY x,gN x),gO x)
    let K:=logRatio F (pairDensity k)
    let L:=logRatio F' (pairDensity l)
    let u₀:=mark K yinj
    let uₙ:=mark K ninj
    let w₀:=mark K oinj
    let uₓ:=mark L (inl ℝ X X)
    let wₓ:=mark L (inr ℝ X X)
    P.map T=densityLaw n F → Domain («X»:=X) n F (pairDensity k) →
    P.map (D.comp T)=densityLaw v F' → Domain («X»:=X) v F' (pairDensity l) →
    MemLp (momentum f (act η)) 2 μ → MemLp gY 2 P → MemLp gN 2 P → MemLp gO 2 P →
    HasDerivAt H ((∫x,fderiv ℝ K (T x) (W x) ∂P)-(∫x,fderiv ℝ L (D (T x)) (D (W x)) ∂P)) s →
    HasDerivAt H (c*((∫x,ip (u₀ (T x)) (w₀ (T x)) ∂P)/β-
      (∫x,ip (uₓ (D (T x))) (wₓ (D (T x))) ∂P)/β)+
      ∫x,ip (u₀ (T x)-uₓ (D (T x))) (P[gY|MeasurableSpace.comap T inferInstance] x)+ip (uₙ (T x)-c • uₓ (D (T x))) (P[gN|MeasurableSpace.comap T inferInstance] x)+
      ip (w₀ (T x)-wₓ (D (T x))) (P[gO|MeasurableSpace.comap T inferInstance] x) ∂P) s := by
  intro P v n T D z W K L u₀ uₙ w₀ uₓ wₓ law dom law' dom' m₂ y₂ n₂ o₂ rate
  obtain ⟨pp,cp,cK,all₀,lin₀⟩:=dom
  obtain ⟨pp',cp',cL,allₓ,linₓ⟩:=dom'
  let : v.IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  let : n.IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  have up:=V0903TimeLeadingNative.actual μ f lf cf pf tf η i mass β₂ (ContinuousLinearMap.id ℝ A) (snd ℝ E X) oinj
    (fun _=>rfl) (fun _=>rfl) n F (pairDensity k) cp pp ((ck.comp contDiff_fst).mul (VisitComplementDensity.stdDensity_contDiff.comp contDiff_snd)) (fun y=>mul_pos (pk _) (stdDensity_pos y.2))
    (fun y a=>V0903TimeScoreCoordinates.gaussian k (ck.differentiable (by norm_num)) pk y a)
    (all₀ oinj) (lin₀ _) m₂ (by simpa only [id_comp] using law)
  have lo:=V0903TimeLeadingNative.actual μ f lf cf pf tf η i mass β₂ D (snd ℝ X X) (inr ℝ X X)
    (fun _=>rfl) (fun _=>by simp [D,shear]) v F' (pairDensity l) cp' pp' (pairDensity_contDiff l cl)
    (fun y=>mul_pos (pl _) (stdDensity_pos y.2)) (fun y a=>V0903TimeScoreCoordinates.gaussian l (cl.differentiable (by norm_num)) pl y a)
    (allₓ _) (linₓ _) m₂ law'
  have lift₀ (I:X→L[ℝ]A):MemLp (mark K I ∘ T) 2 P:=(law.symm ▸ all₀ I).comp_of_map T.continuous.measurable.aemeasurable
  have liftₓ (I:X→L[ℝ]E):MemLp (mark L I ∘ D ∘ T) 2 P:=(law'.symm ▸ allₓ I).comp_of_map (D.comp T).continuous.measurable.aemeasurable
  have measured:@Measurable Z A (MeasurableSpace.comap T inferInstance) inferInstance T:=measurable_iff_comap_le.mpr le_rfl
  have fM (I:X→L[ℝ]A):StronglyMeasurable[MeasurableSpace.comap T inferInstance] (mark K I ∘ T):=
    (V0903TimeScoreCoordinates.continuous_mark K cK I).stronglyMeasurable.comp_measurable measured
  have xM (I:X→L[ℝ]E):StronglyMeasurable[MeasurableSpace.comap T inferInstance] (mark L I ∘ D ∘ T):=
    (V0903TimeScoreCoordinates.continuous_mark L cL I).stronglyMeasurable.comp_measurable (D.continuous.measurable.comp measured)
  have projected:=V0903TimeProjectedError.three P T.continuous.measurable.comap_le
    ((u₀ ∘ T)-(uₓ ∘ D ∘ T)) ((uₙ ∘ T)-c • (uₓ ∘ D ∘ T)) ((w₀ ∘ T)-(wₓ ∘ D ∘ T)) gY gN gO
    ((fM _).sub (xM _)) ((fM _).sub ((xM _).const_smul c)) ((fM _).sub (xM _))
    ((lift₀ _).sub (liftₓ _)) ((lift₀ _).sub ((liftₓ _).const_smul c)) ((lift₀ _).sub (liftₓ _)) y₂ n₂ o₂
  simp only [Pi.sub_apply,Pi.smul_apply,Function.comp_apply] at projected
  rw [←projected]
  apply V0903TimeScoreSplit.actual P T D T.continuous.measurable D.continuous.measurable u₀ uₙ w₀ uₓ wₓ
    z gY gN gO β c pos (V0903TimeScoreCoordinates.continuous_mark K cK _).stronglyMeasurable
    (V0903TimeScoreCoordinates.continuous_mark L cL _).stronglyMeasurable (lift₀ _) (lift₀ _) (lift₀ _) (liftₓ _) (liftₓ _)
    ((m₂.comp_fst (stdGaussian X)).comp_fst (stdGaussian X)) y₂ n₂ o₂ (by
      change (fun x=>w₀ (T x))=ᵐ[P] (fun x=>β • P[z|MeasurableSpace.comap T inferInstance] x)
      simpa only [id_comp] using up) (by
      change (fun x=>wₓ (D (T x)))=ᵐ[P] (fun x=>β • P[z|MeasurableSpace.comap (D ∘ T) inferInstance] x)
      exact lo) H s
  apply rate.congr_deriv
  apply congrArg₂ (·-·)
  · apply integral_congr_ae
    exact ae_of_all _ (fun x=>eval₃ K _ _ _ _)
  · apply integral_congr_ae
    exact ae_of_all _ (fun x=>eval₂ L _ _ _)
end
end ColdStartV13.V0903TimeProjectedSign
#assert_standard_axioms ColdStartV13.V0903TimeProjectedSign.actual
