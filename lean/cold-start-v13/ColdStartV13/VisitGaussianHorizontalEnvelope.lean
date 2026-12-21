import ColdStartV13.V13SignedAngularGeometryCoreBundle
import ColdStartV13.VisitGaussianLiteralAngularMoment
import ColdStartV13.VisitGaussianFitGaussianPull
import ColdStartV13.VisitGaussianTerminalPackedMoment
import ColdStartV13.VisitGaussianFitCubeSupport
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ContDiff
open ColdStartV13.ImplicitRowVolterra ColdStartV13.V13OrderedGainGeometry ColdStartV13.V13GainPhysicalRows
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularOrderedLift
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.SignedAngularVelocityGaussian
open ColdStartV13.VisitGrid

open ColdStartV13.QuadratureTensor ColdStartV13.QuadratureTail ColdStartV13.Quadrature
open ColdStartV13.VisitGaussianCanonicalAngularPull ColdStartV13.VisitGaussianMeasurableSlices
open ColdStartV13.SignedAngularMixedPartial ColdStartV13.SignedAngularActualDomain ColdStartV13.SignedAngularChart
open ColdStartV13.GainAngleRead ColdStartV13.GainAngleFlow ColdStartV13.VisitGaussianInteriorTrueForce
open ColdStartV13.VisitGaussianLiteralAngularMoment
open ColdStartV13.VisitGaussianLocalNumeric ColdStartV13.VisitShift
open ColdStartV13.QuadratureError ColdStartV13.VisitCoefficients
open ColdStartV13.VisitGaussianHorizontalGraded ColdStartV13.VisitGaussianHorizontalSignedDonor
open ColdStartV13.VisitGaussianGradedMaterialJet
namespace ColdStartV13.VisitGaussianHorizontalEnvelope
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E"=>V ι
local notation "Γ"=>(Measure.prod (stdGaussian E) (stdGaussian E))

theorem profiles (A:ℝ→ℝ→E→E→E) (f:ℝ→E→E) (p:ℕ) {r R θ b:ℝ} (hr:0<r)
    (hf:ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi (0:ℝ) ×ˢ univ))
    (hAC:ContDiffOn ℝ 1 (fun x:AngleState E=>A x.1 x.2.1 x.2.2.1 x.2.2.2) (Ioo (-b) b ×ˢ univ))
    (hA:∀v∈unit,∀x w:E,HasDerivAt (fun t=>A t θ x w)
      ((-r) • f (r*Real.sqrt (1-(time p R v)^2-θ^2)) (x+(r*time p R v) • A (time p R v) θ x w)) (time p R v))
    (hD:∀v∈unit,0<1-(time p R v)^2-θ^2) (hθ:θ∈Ioo (-b) b)
    (ht:∀v∈unit,time p R v∈Ioo (-b) b)
    (x:E) (Ψ:E×E→E×E) (hΨ:Measurable Ψ) (i:ι):
    let y:=fun g=>GainAngleRead.shiftedCenter A r x g θ
    let S:=fun v z=>A (time p R v) θ (y z.2) z.1
    let J:=fun n v z=>VisitGaussianGradedMaterialJet.jet f p r R θ n (v,y (Ψ z).2,S v (Ψ z)) i
    let F:=fun s z=>orderedForce A f r x (Ψ z).1 (Ψ z).2 (time p R s) θ i
    (∀n z,ContinuousOn (fun v=>J n v z) unit) ∧
    (∀n v,v∈unit→∀z,HasDerivAt (fun w=>J n w z) (J (n+1) v z) v) ∧
    (∀n v,v∈unit→Measurable (J n v)) ∧
    (∀v,J 0 v=F v) ∧
    ∀n v,v∈unit→∀z,iteratedDerivWithin n (fun w=>F w z) unit v=J n v z:=by
  intro y S J F
  let π:E→L[ℝ]ℝ:=PiLp.proj (𝕜:=ℝ) 2 (fun _:ι=>ℝ) i
  have hc(g:E):ContinuousAt (fun k=>A θ 0 x k) g:=by
    have H:Continuous (fun k:E=>(θ,(0:ℝ),x,k)):=by fun_prop
    exact (hAC.continuousOn.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hθ,mem_univ _⟩)).comp H.continuousAt
  have hy:Continuous y:=continuous_const.add ((continuous_iff_continuousAt.2 hc).const_smul (r*θ))
  have hS(v)(hv:v∈unit):Continuous (S v):=by
    let m:=fun q:E×E=>(time p R v,θ,y q.2,q.1)
    have hm:Continuous m:=continuous_const.prodMk (continuous_const.prodMk ((hy.comp continuous_snd).prodMk continuous_fst))
    exact continuousOn_univ.1 (hAC.continuousOn.comp hm.continuousOn (fun q _=>⟨ht v hv,mem_univ _⟩))
  have hM(n)(v)(hv:v∈unit):Measurable (J n v):=by
    let m:=fun q:E×E=>(v,y q.2,S v q)
    have hm:Continuous m:=continuous_const.prodMk ((hy.comp continuous_snd).prodMk (hS v hv))
    have H:Continuous (fun z=>jet f p r R θ n (m z)):=
      continuousOn_univ.1 ((smooth hr hf n).continuousOn.comp hm.continuousOn (fun q _=>hD v hv))
    exact (π.continuous.comp H).measurable.comp hΨ
  have hs(n)(v)(hv:v∈unit)(z:E×E):
      HasDerivAt (fun u=>J n u z) (J (n+1) v z) v:=by
    have h:=((physical hr hf A x (Ψ z).1 (Ψ z).2 hA hD).2.1) n v hv
    exact π.hasFDerivAt.comp_hasDerivAt v h
  have e:∀v,J 0 v=F v:=fun _=>rfl
  refine ⟨fun n z=>HasDerivAt.continuousOn (fun v hv=>hs n v hv z),hs,hM,e,?_⟩
  intro n
  induction n with
  | zero=>intro v hv z; simpa only [iteratedDerivWithin_zero] using (congrFun (e v) z).symm
  | succ n ih=>
    intro v hv z
    rw [iteratedDerivWithin_succ,derivWithin_congr (fun y hy=>ih y hy z) (ih v hv z)]
    exact (hs n v hv z).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num:(0:ℝ)<1) v hv)
end
end ColdStartV13.VisitGaussianHorizontalEnvelope
#print axioms ColdStartV13.VisitGaussianHorizontalEnvelope.profiles

open MeasureTheory Set Finset
open ColdStartV13.GaussianSobolev
/- `coordinate_rms` is imported once from `VisitGaussianFitCubeSupport`. -/


open ColdStartV13.VisitShift ColdStartV13.VisitGrid ColdStartV13.QuadratureTensor
namespace ColdStartV13.VisitGaussianPhysicalCubeGeometry
open Set
noncomputable section

theorem actual (p L:ℕ) {R:ℝ} (hR:0<R) (hR1:R≤1/2) (hL:32≤L):
    let s:=endpoint R
    let b:=(s+1)/2
    let e:=(1-s)/16
    0<s ∧ s<1 ∧ s^2=1-R^2 ∧ 0<e ∧
    ∀v∈unit,∀c∈unit,
      let t:=time p R v
      let θ:=tilt R L c
      t∈Icc (0:ℝ) s ∧ t∈Ioo (-b) b ∧ θ∈Ioo (-b) b ∧ |θ|≤e ∧ |θ|<b ∧
        t^2+θ^2<1 ∧ θ^2≤(1-s^2)/2 ∧ s^2+θ^2<1 ∧
        Real.sqrt (1-s^2)/2≤Real.sqrt (1-t^2-θ^2):=by
  intro s b e
  have hRad:0<1-R^2:=by nlinarith only [hR,hR1,mul_nonneg hR.le (sub_nonneg.mpr hR1)]
  have hs:0<s:=Real.sqrt_pos.2 hRad
  have hsSq:s^2=1-R^2:=Real.sq_sqrt hRad.le
  have hs1:s<1:=by nlinarith only [hsSq,sq_pos_of_pos hR,hs]
  have he:0<e:=div_pos (sub_pos.mpr hs1) (by norm_num)
  refine ⟨hs,hs1,hsSq,he,?_⟩
  intro v hv c hc t θ
  have hTr:t∈Icc (0:ℝ) s:=time_bounds p R hv.1 hv.2
  have HL:(32:ℝ)≤L:=by exact_mod_cast hL
  have hLb:(2:ℝ)≤L:=by linarith
  have hθ:|θ|≤R^2/L:=tilt_abs (by linarith only [HL]) hc.1 hc.2
  have H:Geometry R L t θ:=⟨hR,hR1,hLb,hTr.1,hTr.2,hθ⟩
  have H':Geometry R L s θ:=⟨hR,hR1,hLb,hs.le,le_rfl,hθ⟩
  have he':R^2/(L:ℝ)≤e:=calc
    _≤R^2/32:=div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) HL
    _≤e:=by dsimp [e];nlinarith only [hsSq,sq_nonneg (1-s)]
  have hθe:=hθ.trans he'
  have hθb:|θ|<b:=hθe.trans_lt (by dsimp [b,e];linarith only [hs])
  have hb:t∈Ioo (-b) b:=⟨by dsimp [b];linarith only [hTr.1,hs],by dsimp [b];linarith only [hTr.2,hs1]⟩
  have hRmax:(L:ℝ)^2≥2:=by nlinarith only [HL,sq_nonneg ((L:ℝ)-32)]
  have hBr:θ^2≤R^2/2:=H'.angle_sq.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hRmax)
  have hf:Real.sqrt (1-s^2)=R:=by rw [hsSq,show 1-(1-R^2)=R^2 by ring,Real.sqrt_sq hR.le]
  refine ⟨hTr,hb,abs_lt.1 hθb,hθe,hθb,?_,?_,?_,?_⟩
  · have hh:0<radial t θ:=(show 0<R/2 by positivity).trans_le H.radial_bounds.2.2.1
    nlinarith only [sq_pos_of_pos hh,H.radial_bounds.1]
  · rwa [hsSq,show 1-(1-R^2)=R^2 by ring]
  · nlinarith only [hsSq,hBr,sq_pos_of_pos hR]
  · rw [hf];exact H.radial_bounds.2.2.1
end
end ColdStartV13.VisitGaussianPhysicalCubeGeometry
#print axioms ColdStartV13.VisitGaussianPhysicalCubeGeometry.actual

