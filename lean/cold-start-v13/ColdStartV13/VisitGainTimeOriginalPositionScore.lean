import ColdStartV13.VisitGainTimeOriginalRootScore
import ColdStartV13.VisitGainTimePositionGauge

namespace ColdStartV13.VisitGainTimeOriginalPositionScore
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitFullArrayChart ColdStartV13.VisitChartContinuity
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitInitialScheduledForceSmooth
open ColdStartV13.VisitInitialReferencePDE ColdStartV13.VisitInitialEntropyMaterial
open ColdStartV13.VisitLiteralTimeVelocity ColdStartV13.VisitInitialOutputMarkedEnergy
open ColdStartV13.VisitInitialPhysicalCotangent ColdStartV13.VisitInitialSourceCoefficients
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitRootMomentumInverse ColdStartV13.GainActualForwardClock
open ColdStartV13.VisitCoefficientInitialNativeLag ColdStartV13.VisitFreshChartControls
open ColdStartV13.VisitFreshInitialLogPrices ColdStartV13.VisitFreshPiola
open ColdStartV13.VisitInitialEntropyLiteralSlot ColdStartV13.VisitInitialEntropyScoreSplit
open ColdStartV13.VisitInitialEntropyScoreDot ColdStartV13.VisitInitialEntropyNativeGauge
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitInitialRawMarkDerivative
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitDensityRatioCalculus
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature
open ColdStartV13.FisherHeatPointwise ColdStartV13.RelativeDeBruijn ColdStartV13.VisitTestedScorePrice
open ColdStartV13.VisitTimeChartJacobi ColdStartV13.VisitInitialLagMarkedEnergy
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {d h : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size

/-- Exact relative position score on the original source and chart
at held retained array equals the unchanged original raw position
score plus its genuine native log-lag. The condition fixes only the
unchanged physical root length, not the other retention weights. -/
theorem actual (C : Data d) (g₁ g₂ : ℝ) {p t : ℝ} (hp : 10≤p)
    (ht : t∈Ioo (0:ℝ) (1/2))
    (ζ : Fin (paddedRows C.p (h+1) (Wn C.p h) g₁ g₂).length→ℝ)
    (hζ : ζ ⟨0,by simp [paddedRows]⟩=1)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y) :
    let n := (paddedRows C.p (h+1) (Wn C.p h) g₁ g₂).length
    let M := State d (n+1)
    let R := lift (d:=d) (basis (0:Fin (n+1)))
    let a := reduced (paddedCoeff C.p (h+1) (Wn C.p h) g₁ g₂) ζ
    let b := observedColumn (spareCompletion a) (Fin.last n) (precisionGain p)
    let sl := sampleLength (1/16) g₁ g₂
    let T := chartT C.frame C.p1 R
    let P := gibbs (scaledPotential C.U C.a)
    ∃ θ : X→X≃ᵐX,Matches C t θ ∧
      ∀ e : M≃M, (∀y,e y=T (t,y)) → ∀ (y : M) (v : X),
      let L := fun w=>Real.log (obs e (raw k b) w / rdens P R t w)
      let zβ := rawZ k p b y
      let L₀ := fun w=>Real.log (raw k b w / rdens P R 0 w)
      fderiv ℝ L (e y) (v,0)=fderiv ℝ L₀ y (v,0)+
        inner ℝ (VisitGainTimeInitialPositionLag.position C t y.1 sl (R.adjoint y.2) zβ) v := by
  intro n M R a b sl T P
  classical
  have hA : 90≤C.A := by have := C.hA; omega
  have hu : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have hRadius : 0<1-t^2 := by nlinarith [mul_pos ht.1 (sub_pos.mpr ht.2)]
  let : IsProbabilityMeasure P := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc
      C.hU.continuous C.x₀ C.hmode))
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X :=
    lift_isometry _ (basis_unit (0:Fin (n+1)))
  have hsl : 0<sl := by
    unfold sl sampleLength
    positivity
  have hb : precisionGain p*b 0=sl :=
    VisitInitialSourceCoefficients.root_native C.p (h+1) (Wn C.p h) g₁ g₂ hp ζ hζ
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
  refine ⟨θ,hθM,?_⟩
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
  have hGJ : Differentiable ℝ J := by
    rw [show J=(fun w : M=>logChart C t θ (w.1,R.adjoint w.2)) from funext hGauge]
    exact (hLog.differentiable (by norm_num)).comp
      (differentiable_fst.prodMk (R.adjoint.differentiable.comp differentiable_snd))
  have hf := raw_jets k hk hkP b
  have hq := reference_ratio P hRadius (t • R.adjoint)
  have hq₀ := reference_ratio P (show 0<1-(0:ℝ)^2 by norm_num) ((0:ℝ) • R.adjoint)
  let : (vol d (n+1)).IsAddHaarMeasure := by unfold vol; infer_instance
  have hObs := positive_C2_density_of_chart (vol d (n+1)) e hEf hEi (raw k b) hf.1 hf.2
  have hL : Differentiable ℝ L := ((hObs.2.1.div hq.smooth (fun w=>(hq.pos w).ne')).log
    (fun w=>(div_pos (hObs.2.2 w) (hq.pos w)).ne')).differentiable (by norm_num)
  have hL₀ : Differentiable ℝ L₀ := ((hf.1.div hq₀.smooth (fun w=>(hq₀.pos w).ne')).log
    (fun w=>(div_pos (hf.2 w) (hq₀.pos w)).ne')).differentiable (by norm_num)
  have hFpull : L ∘ e=fun w=>L₀ w+J w :=
    raw_pull P R T (hT.differentiable (by norm_num)) t hRadius e he
      (hEf.differentiable (by norm_num)) (hEi.differentiable (by norm_num)) (raw k b) hf.2
  have hRaw (v : X) : fderiv ℝ L₀ y (0,R v)=sl*inner ℝ zβ v :=
    VisitInitialEntropyRawMark.actual P k hk hkP (precisionGain_bounds hp).1 b 0 hsl.ne' hb y v
  have hJac : (VisitFreshPiola.jac (fun w : X×X=>D w.1 w.2) (y.1,R.adjoint y.2)).det≠0 := by
    rw [show (fun w : X×X=>D w.1 w.2)=(fun w=>θ w.1 w.2) from funext fun w=>hDθ w.1 w.2]
    exact (hΘpos (y.1,R.adjoint y.2)).1.ne'
  exact VisitGainTimePositionGauge.actual C ⟨ht.1.le,ht.2.le⟩ θ hθM R hR D hDθ
    (hS.differentiable (by norm_num)) (hI.differentiable (by norm_num))
    e (fun w=>(he w).trans (hTe w)) (hEf.differentiable (by norm_num)) (hEi.differentiable (by norm_num))
    L L₀ J hL hL₀ hGJ hFpull hGauge (hLog.differentiable (by norm_num)) y v zβ sl hJac hRaw

#print axioms actual
end
end ColdStartV13.VisitGainTimeOriginalPositionScore
