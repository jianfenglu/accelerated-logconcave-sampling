import ColdStartV13.VisitGainTimeInitialNativeSpare
import ColdStartV13.VisitGainTimeSideLogRead
import ColdStartV13.VisitInitialPairScoreRejoin
import ColdStartV13.VisitPositionMixedScore

/-! Exact unnormalized physical spare score on the original retained
side. The root chart leaves the spare untouched; the only change from
the standard z_beta is its actual radius, not an independent tape. -/
namespace ColdStartV13.VisitGainTimeInitialSideMomentum
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitMeanForcePressureGeometry (prior prior_probability)
open ColdStartV13.VisitNativePairAdjoints (dir)
open ColdStartV13.VisitNativeTraceRead (atom)
open ColdStartV13.VisitNativeBracketNormalization (fibreMap fibreLinear)
open ColdStartV13.VisitNativeSideLogScore (conditionalLog derivative)
open ColdStartV13.VisitInitialReferencePDE (rdens)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.VisitFiniteSparePair (coeff)
open ColdStartV13.VisitLiteralTimeVelocity (chartT)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitFullArrayChart (positive_C2_density_of_chart)
open ColdStartV13.VisitInitialPairScoreRejoin (root_spare_geometry)
open ColdStartV13.VisitTestedScorePrice (reference_ratio)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced reduced_mass)
open ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitSparePhysical (basis observedColumn precisionGain)
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitInitialRawMarkDerivative (rawZ)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitPositionMixedScore (momScore momScore_eq_gradient)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped RealInnerProductSpace Gradient
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "S" => State d (n+1)

theorem actual (C : Data d) (hn : 0<n) {t p : ℝ} (ht : t∈Ioo (0:ℝ) (1/2)) (hp : 10≤p)
    (c ζ : Fin n→ℝ) (hc : ∑i,(c i)^2≤1/128) (hζ : ∀i,0≤ζ i ∧ ζ i≤1)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y)
    (e : S≃S) (eS : ContDiff ℝ 3 e) (eI : ContDiff ℝ 3 e.symm) :
    let R := lift (d:=d) (basis (0:Fin (n+1)))
    let j := Fin.last n
    let b := observedColumn (spareCompletion (reduced c ζ)) j (precisionGain p)
    let f := obs e (raw k b)
    let r := Real.sqrt ((precisionGain p)^2-∑i,(reduced c ζ i)^2)
    (∀y,e y=chartT C.frame C.p1 R (t,y)) →
      ∀ (y : S) (a : ArraySpace (n+1) d) (w : X×X), readBlock j a=0→e y=fibreMap j a w→
      ∀(M : ℝ),0<M→
        momScore (conditionalLog (prior C) (1-t^2) (t • R.adjoint) j a f M) w=r • rawZ k p b y := by
  intro R j b f r he y a w ha hy M hM
  let : IsProbabilityMeasure (prior C) := prior_probability C
  let : (vol d (n+1)).IsAddHaarMeasure := by unfold vol; infer_instance
  have hK : 0≤t*((1:ℝ)/2-t) := mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)
  have hR : 0<1-t^2 := by nlinarith only [ht.1,ht.2,hK]
  obtain ⟨hs,_,_⟩ := root_spare_geometry C.frame C.p1 hn t e he
  have hD (v : X) : (t • R.adjoint) (atom j v).2=0 := by
    rw [smul_apply,hs,smul_zero]
  let L := fun y : S=>Real.log (f y/ref (prior C) (1-t^2) (t • R.adjoint) y)
  let U := conditionalLog (prior C) (1-t^2) (t • R.adjoint) j a f M
  have hRaw := raw_jets k hk hkP b
  obtain ⟨_,hF,hP⟩ := positive_C2_density_of_chart (vol d (n+1)) e eS eI (raw k b) hRaw.1 hRaw.2
  have hRef := reference_ratio (prior C) hR (t • R.adjoint)
  have hL : ContDiff ℝ 2 L := ((hF.div hRef.smooth (fun z=>(hRef.pos z).ne')).log
    (fun z=>(div_pos (hP z) (hRef.pos z)).ne'))
  have hU := VisitNativeSideLogScore.log_eq (prior C) hR (t • R.adjoint) j hD a ha f hP hM
  have hUD : DifferentiableAt ℝ U w := by
    change DifferentiableAt ℝ (conditionalLog (prior C) (1-t^2) (t • R.adjoint) j a f M) w
    rw [hU]
    exact (((hL.differentiable (by norm_num) _).hasFDerivAt.comp w
      (VisitNativeBracketNormalization.fibreMap_derivative j a w)).add_const _).differentiableAt
  have hMass := (reduced_mass c ζ (fun i=>(hζ i).1) (fun i=>(hζ i).2)).trans hc
  have hβ := (precisionGain_bounds hp).2.1
  have hr : 0<r := by
    change 0 < Real.sqrt ((precisionGain p)^2-∑ i,(reduced c ζ i)^2)
    exact Real.sqrt_pos.mpr (by linarith only [hMass,hβ])
  apply (toDual ℝ X).injective
  apply ContinuousLinearMap.ext
  intro v
  rw [momScore_eq_gradient U w hUD,toDual_gradient,map_smul,smul_apply]
  have hIn : HasFDerivAt (fun v : X=>(w.1,v)) (inr ℝ X X) w.2 :=
    (hasFDerivAt_const w.1 w.2).prodMk (hasFDerivAt_id w.2)
  have hOut : HasFDerivAt U (fderiv ℝ U w) (w.1,w.2) := by
    rw [Prod.eta]
    exact hUD.hasFDerivAt
  have hU' : fderiv ℝ (fun o=>U (w.1,o)) w.2 = (fderiv ℝ U w).comp (inr ℝ X X) := by
    change fderiv ℝ (U ∘ fun v : X=>(w.1,v)) w.2=_
    exact (hOut.comp w.2 hIn).fderiv
  rw [hU']
  change fderiv ℝ U w (0,v)=r*inner ℝ (rawZ k p b y) v
  have hpart := derivative (prior C) hR (t • R.adjoint) j hD a ha f hP hM w (0,v)
    (hL.differentiable (by norm_num) _)
  change fderiv ℝ U w (0,v)=fderiv ℝ L (fibreMap j a w) (atom j v) at hpart
  rw [hpart,←hy]
  have hZ := VisitGainTimeInitialNativeSpare.actual C hn ht hp c ζ hc hζ k hk hkP e he y v
  change fderiv ℝ L (e y) (r⁻¹ • atom j v)=inner ℝ (rawZ k p b y) v at hZ
  calc
    _ = fderiv ℝ L (e y) (r • (r⁻¹ • atom j v)) := by
      rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    _ = _ := by rw [map_smul,hZ,smul_eq_mul]

#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialSideMomentum
