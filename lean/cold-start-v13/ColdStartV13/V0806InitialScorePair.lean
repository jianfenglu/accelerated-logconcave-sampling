import ColdStartV13.V0806InitialTestedPorts
import ColdStartV13.VisitInitialEntropyNativeGauge
import ColdStartV13.VisitInitialEntropyActualVelocityMark
import ColdStartV13.VisitAmbientGainPDE
import ColdStartV13.VisitInitialRawMarkDerivative
import ColdStartV13.VisitRootMomentumThirdJet
import ColdStartV13.VisitFullArrayThirdChart
import ColdStartV13.VisitFreshInitialLogPrices

namespace ColdStartV13.V0806InitialScorePair
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitFullArrayChart ColdStartV13.VisitChartContinuity
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitInitialScheduledForceSmooth
open ColdStartV13.VisitInitialReferencePDE ColdStartV13.VisitInitialEntropyMaterial
open ColdStartV13.VisitMovingRelativeNativeScore
open ColdStartV13.VisitLiteralTimeVelocity ColdStartV13.VisitInitialOutputMarkedEnergy
open ColdStartV13.VisitInitialPhysicalCotangent
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitRootMomentumInverse ColdStartV13.GainActualForwardClock
open ColdStartV13.VisitCoefficientInitialNativeLag ColdStartV13.VisitFreshChartControls
open ColdStartV13.VisitFreshInitialLogPrices ColdStartV13.VisitFreshPiola
open ColdStartV13.VisitInitialEntropyNativeGauge ColdStartV13.VisitChartDivergence
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitInitialRawMarkDerivative
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitDensityRatioCalculus
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature
open ColdStartV13.FisherHeatPointwise ColdStartV13.RelativeDeBruijn ColdStartV13.VisitTestedScorePrice
open ColdStartV13.VisitTimeChartJacobi
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "M" => State d n
open ColdStartV13.VisitAmbientGainPDE (input_spatial mid)
abbrev position (C : Data d) (t : ℝ) (x : X) (s : ℝ) (z₀ zβ : X) :=
  V0806NativeRootResidual.side C t x s z₀ zβ false
abbrev lag (C : Data d) (t : ℝ) (x : X) (s : ℝ) (z₀ zβ : X) :=
  V0806NativeRootResidual.side C t x s z₀ zβ true


private theorem raw_pull (P : Measure X) [IsProbabilityMeasure P] (R : X→L[ℝ]A)
    (T : ℝ×M→M) (hT : Differentiable ℝ T) (t : ℝ) (ht : 0<1-t^2)
    (C : M≃M) (he : ∀y,C y=T (t,y)) (hC : Differentiable ℝ C) (hi : Differentiable ℝ C.symm)
    (f : M→ℝ) (hf : ∀y,0<f y) :
    (fun y=>Real.log (obs C f (C y)/rdens P R t (C y)))=
      fun y=>Real.log (f y/rdens P R 0 y)+j P R T t y := by
  have hP (r : ℝ) (hr : 0<1-r^2) (y : M) : 0<rdens P R r y :=
    (VisitTestedScorePrice.reference_ratio P hr (r • R.adjoint)).pos y
  have hObs (y) : 0<obs C f (C y) := mul_pos
    (abs_pos.mpr (det_inverse hi hC (C y)).1) (hf _)
  funext y
  have h := congrFun (log_pull hC hi f (fun y=>(hf y).ne')) y
  change Real.log (obs C f (C y))=Real.log (f y)-logdet C y at h
  have hJ : fderiv ℝ C y=VisitTimeChartJacobi.jac T t y := by rw [show ⇑C=(fun z=>T (t,z)) from funext he,jac_slice hT]
  rw [Real.log_div (hObs y).ne' (hP t ht (C y)).ne',
    Real.log_div (hf y).ne' (hP 0 (by norm_num) y).ne',h]
  simp only [j,logdet,hJ,←he]
  ring

/-- The unnormalised root action needs no division by its source coefficient.
In particular the vanishing-length endpoint is not discarded. -/
private theorem raw_row (P : Measure X) [IsProbabilityMeasure P]
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y)
    {p : ℝ} (hp : 0<precisionGain p) (b : Fin n→ℝ) (i : Fin n) (y : M) (v : X) :
    let R := lift (d:=d) (basis i)
    fderiv ℝ (fun z=>Real.log (raw k b z/rdens P R 0 z)) y (0,R v)=
      (precisionGain p*b i)*inner ℝ (rawZ k p b y) v := by
  intro R
  by_cases h : b i ≠ 0
  · exact VisitInitialEntropyRawMark.actual P k hk hkP hp b i (mul_ne_zero hp.ne' h) rfl y v
  have hb0 : b i = 0 := not_not.mp h
  have hf := raw_jets k hk hkP b
  have hq := reference_ratio P (show 0<1-(0:ℝ)^2 by norm_num) ((0:ℝ) • R.adjoint)
  have he : (fun z=>Real.log (raw k b z/rdens P R 0 z)) =
      (fun z=>Real.log (raw k b z)-Real.log (rdens P R 0 z)) :=
    funext (fun z=>Real.log_div (hf.2 z).ne' (hq.pos z).ne')
  have hD := (((hf.1.log (fun z=>(hf.2 z).ne')).differentiable (by norm_num) y).hasFDerivAt.sub
    ((hq.smooth.log (fun z=>(hq.pos z).ne')).differentiable (by norm_num) y).hasFDerivAt).fderiv
  let u := fun z : X=>mid k (y.1,z)
  let U := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  have hK : ContDiff ℝ 2 (mid k) := (hk.log (fun z=>(hkP z).ne')).comp U.contDiff
  have hu : Differentiable ℝ u := (hK.differentiable (by norm_num)).comp
    ((contDiff_const.prodMk contDiff_id : ContDiff ℝ 1 (fun z : X=>(y.1,z))).differentiable_one)
  have hE := ((hu ((lift b).adjoint y.2)).hasFDerivAt.comp y.2 (lift b).adjoint.hasFDerivAt).fderiv
  rw [he]
  change fderiv ℝ ((fun z=>Real.log (raw k b z))-(fun z=>Real.log (rdens P R 0 z))) y (0,R v)=_
  change fderiv ℝ ((fun z : M=>Real.log (raw k b z))-(fun z=>Real.log (rdens P R 0 z))) y =
    fderiv ℝ (fun z : M=>Real.log (raw k b z)) y -
    fderiv ℝ (fun z : M=>Real.log (rdens P R 0 z)) y at hD
  rw [hD]
  change fderiv ℝ (Real.log ∘ raw k b) y (0,R v)-fderiv ℝ (Real.log ∘ rdens P R 0) y (0,R v)=_
  rw [VisitInitialEntropyRawMark.reference_zero,input_spatial k hk hkP b y.1 y.2 (R v)]
  change fderiv ℝ (u ∘ ((lift b).adjoint : A→X)) y.2 (R v)-inner ℝ y.2 (R v)- (-(inner ℝ y.2 (R v))) = _
  rw [hE,ContinuousLinearMap.comp_apply,show (lift b).adjoint (R v)=b i • v from raw_read_dir b i v,
    hb0,zero_smul,map_zero,mul_zero,zero_mul]
  ring

/-- The entire covector on the original padded space at time t: the
uncharted likelihood score is evaluated at the same physical input, and
the two residuals are the native initial lag vectors. -/
theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    {p : ℝ} (hp : 10≤p) (b : Fin n→ℝ) (i : Fin n)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y) :
    let R := lift (d:=d) (basis i)
    let sl := precisionGain p*b i
    let T := chartT C.frame C.p1 R
    let P := gibbs (scaledPotential C.U C.a)
    ∀ e : M≃M, (∀y,e y=T (t,y)) → ∀ (y v : M),
      let L := fun w=>Real.log (obs e (raw k b) w / rdens P R t w)
      let zβ := rawZ k p b y
      let L₀ := fun w=>Real.log (raw k b w / rdens P R 0 w)
      (fderiv ℝ L (e y)-fderiv ℝ L₀ y) v =
        inner ℝ (position C t y.1 sl (R.adjoint y.2) zβ) v.1+
        inner ℝ (R (lag C t y.1 sl (R.adjoint y.2) zβ)) v.2 := by
  intro R sl T P
  classical
  have hA : 90≤C.A := by have := C.hA; omega
  have hu : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have hRadius : 0<1-t^2 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2),ht.2]
  let : IsProbabilityMeasure P := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc
      C.hU.continuous C.x₀ C.hmode))
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X :=
    lift_isometry _ (basis_unit i)
  obtain ⟨θ,hθ,_,_,hLog,_⟩ := actual_initial_prices hA C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode (2*t) hu
  have hθM : Matches C t θ := hθ
  have htEq : 2*t/2=t := by ring
  simp only [htEq] at hLog
  change ContDiff ℝ 2 (logChart C t θ) at hLog
  obtain ⟨hΘ,hΘpos⟩ := initial_control hA C.k16 rfl C.cut
    C.hk C.hsc C.hU C.hlip C.x₀ C.hmode (2*t) hu θ hθM
  have hpos (x w : X) : 0<(fderiv ℝ (θ x) w).det := by
    rw [←jac_eq_fibre (fun a : X×X=>θ a.1 a.2) (hΘ.differentiable (by norm_num)) (x,w)]
    exact (hΘpos (x,w)).1
  obtain ⟨D,hD,_,hS,hI⟩ := actual_initial_momentum_diffeomorphism_three
    (depth:=0) hA C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode (2*t) hu
  have hDθ (x w : X) : D x w=θ x w :=
    (hD x w).trans ((initial_is_b C.frame C.p1 t x w).trans (literal C t hθM x w).symm)
  have hTe (w : M) : T (t,w)=replaceRow R (fun a z=>D a z) w := by
    unfold T chartT
    rw [show (fun x z=>initialMomentumAt C.frame C.p1 ((2*t,x),z))=(fun a z=>D a z)
      from funext (fun a=>funext (fun z=>(hD a z).symm))]
  intro e he y v L zβ L₀
  have hEr : e=rowEquiv R hR D := by
    apply Equiv.ext
    intro w
    exact (he w).trans (hTe w)
  have hEf : ContDiff ℝ 3 e := by
    rw [hEr]
    exact replaceRow_smooth_three R (fun x=>⇑(D x)) hS
  have hEi : ContDiff ℝ 3 e.symm := by
    rw [hEr]
    exact replaceRow_smooth_three R (fun x=>⇑(D x).symm) hI
  have hF := actual_force_rows hA C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode
  have hT : ContDiff ℝ 3 T := chart_smooth C.frame C.p1 hF R
  let J := j P R T t
  have hGauge (w : M) : J w=logChart C t θ (w.1,R.adjoint w.2) :=
    VisitInitialEntropyNativeGauge.original C hRadius R hR (fun a : X×X=>D a.1 a.2)
      (hS.differentiable (by norm_num)) θ hDθ hpos T (hT.differentiable (by norm_num)) hTe w
  have hf := raw_jets k hk hkP b
  have hq := reference_ratio P hRadius (t • R.adjoint)
  have hq₀ := reference_ratio P (show 0<1-(0:ℝ)^2 by norm_num) ((0:ℝ) • R.adjoint)
  let : (vol d n).IsAddHaarMeasure := by unfold vol; infer_instance
  have hObs := positive_C2_density_of_chart (vol d n) e hEf hEi (raw k b) hf.1 hf.2
  have hL : Differentiable ℝ L := ((hObs.2.1.div hq.smooth (fun w=>(hq.pos w).ne')).log
    (fun w=>(div_pos (hObs.2.2 w) (hq.pos w)).ne')).differentiable (by norm_num)
  have hL₀ : Differentiable ℝ L₀ := ((hf.1.div hq₀.smooth (fun w=>(hq₀.pos w).ne')).log
    (fun w=>(div_pos (hf.2 w) (hq₀.pos w)).ne')).differentiable (by norm_num)
  have hFpull : L ∘ e=fun w=>L₀ w+J w :=
    raw_pull P R T (hT.differentiable (by norm_num)) t hRadius e he
      (hEf.differentiable (by norm_num)) (hEi.differentiable (by norm_num)) (raw k b) hf.2
  have hRaw (v : X) : fderiv ℝ L₀ y (0,R v)=sl*inner ℝ zβ v :=
    raw_row P k hk hkP (precisionGain_bounds hp).1 b i y v
  have hJac : (VisitFreshPiola.jac (fun w : X×X=>D w.1 w.2) (y.1,R.adjoint y.2)).det≠0 := by
    rw [show (fun w : X×X=>D w.1 w.2)=(fun w=>θ w.1 w.2) from funext fun w=>hDθ w.1 w.2]
    exact (hΘpos (y.1,R.adjoint y.2)).1.ne'
  let K := fderiv ℝ L (e y)-fderiv ℝ L₀ y
  let u := position C t y.1 sl (R.adjoint y.2) zβ
  let q := lag C t y.1 sl (R.adjoint y.2) zβ
  let G := fun w : X×X=>θ w.1 w.2
  have hGD : (fun w : X×X=>D w.1 w.2)=G := funext (fun w=>hDθ w.1 w.2)
  have hJg : (VisitFreshPiola.jac G (y.1,R.adjoint y.2)).det≠0 := by rwa [←hGD]
  have hg : Differentiable ℝ G := by rw [←hGD]; exact hS.differentiable (by norm_num)
  have heG (w : M) : e w=(w.1,w.2+R (G (w.1,R.adjoint w.2)-R.adjoint w.2)) := by
    simpa only [replaceRow,hDθ] using (he w).trans (hTe w)
  have hpull (w : M) : L (e w)=L₀ w+logChart C t θ (w.1,R.adjoint w.2) :=
    (congrFun hFpull w).trans (congrArg (L₀ w+ ·) (hGauge w))
  have hport (b : Bool) (a : X) :=
    (V0806InitialTestedPorts.tested R hR e G heG hg L L₀ (logChart C t θ)
      hL hL₀ (hLog.differentiable (by norm_num)) hpull y zβ sl hJg hRaw
      (V0806InitialTestedPorts.port b a)).trans (V0806InitialTestedPorts.row C ht θ hθM y.1 (R.adjoint y.2) zβ sl b a)
  have hx (a : X) : K (a,0)=inner ℝ u a := by
    have h := hport false a
    change K (a,R 0)=inner ℝ u a at h
    simpa only [map_zero] using h
  have hr (a : X) : K (0,R a)=inner ℝ q a := hport true a
  have hoff (a : A) (ha : R.adjoint a=0) : K (0,a)=0 := by
    apply sub_eq_zero.mpr
    exact V0806PaddedRelativeScore.complement R e (fun w=>D w.1 w.2)
      (fun w=>(he w).trans (hTe w)) (hS.differentiable (by norm_num))
      L L₀ (logChart C t θ) hL hL₀ (hLog.differentiable (by norm_num))
      (fun w=>(congrFun hFpull w).trans (congrArg (L₀ w+ ·) (hGauge w))) y a ha
  exact V0806PaddedRelativeScore.assemble R hR K u q hx hr hoff v

#print axioms actual
end
end ColdStartV13.V0806InitialScorePair

#assert_standard_axioms ColdStartV13.V0806InitialScorePair.actual
