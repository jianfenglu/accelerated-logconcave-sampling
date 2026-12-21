import ColdStartV13.VisitInitialPhysicalCotangent
import ColdStartV13.VisitInitialLagMarkedEnergy
import ColdStartV13.VisitInitialEntropyScoreDot
import ColdStartV13.VisitInitialEntropyActualVelocityMark
import ColdStartV13.VisitInitialEntropyNativeGauge
import ColdStartV13.VisitInitialEntropyLiteralSlot
import ColdStartV13.VisitInitialSourceCoefficients

namespace ColdStartV13.VisitInitialEntropyFittedDelta
open ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitFullArrayChart ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitInitialPhysicalCotangent ColdStartV13.VisitLiteralTimeVelocity
open ColdStartV13.VisitInitialOutputMarkedEnergy ColdStartV13.VisitInitialLagMarkedEnergy
open ColdStartV13.VisitRootMomentumInverse ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableBounds ColdStartV13.VisitGrid ColdStartV13.VisitController
noncomputable section
variable {d m : ℕ} {q L : ℝ}
local notation "X" => Space d

/-- The physical `B_t` derivative is exactly the negative fitted
mean force for every original clock t. This is the same `delta`
field used in the retained-array score bound. -/
theorem actual (F : Frame m q L X) (hm : 1≤m) (t : ℝ) (x z : X) :
    mark F t x z .delta=Fout F t x z-fitted F hm t x z := by
  let R := lift (d:=d) (basis (0:Fin 1))
  let y : State d 1 := (x,R z)
  let P := R.adjoint.comp (snd ℝ X (ArraySpace 1 d))
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X :=
    lift_isometry _ (basis_unit (0:Fin 1))
  have hY : R.adjoint y.2=z := DFunLike.congr_fun hR z
  have hEq : P ∘ (fun s=>chartT F hm R (s,y))=(fun s=>B F s x z) := by
    funext s
    change R.adjoint (replaceRow R (fun x a=>initialMomentumAt F hm ((2*s,x),a)) y).2=B F s x z
    rw [read_replaceRow R hR,hY]
    exact initial_is_b F hm s x z
  have h := P.hasFDerivAt.comp_hasDerivAt t (chart_time F hm R t y)
  have hu : P (0,-R (fitted F hm t y.1 (R.adjoint y.2)))=-fitted F hm t x z := by
    change R.adjoint (-R (fitted F hm t x (R.adjoint y.2)))=_
    rw [hY,map_neg,←ContinuousLinearMap.comp_apply,hR,id_apply]
  change HasDerivAt (P ∘ (fun s=>chartT F hm R (s,y)))
    (P (0,-R (fitted F hm t y.1 (R.adjoint y.2)))) t at h
  rw [hEq,hu] at h
  change deriv (fun s=>B F s x z) t+Fout F t x z=_
  rw [h.deriv]
  abel

#print axioms actual
end
end ColdStartV13.VisitInitialEntropyFittedDelta


namespace ColdStartV13.VisitInitialEntropyMaterialSplit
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

/-- Pointwise original §6.5 splitting at the actual raw old mark on the
true full padded zero-gain chart. It uses that same clock's physical
relative velocity, original Gaussian spectators, and matched root read.
No regularity or bound on a separately supplied hhat is assumed. -/
theorem actual (C : Data d) (g₁ g₂ : ℝ) {p t : ℝ} (hp : 10≤p)
    (ht : t∈Ioo (0:ℝ) (1/2))
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y) :
    let n := (paddedRows C.p (h+1) (Wn C.p h) g₁ g₂).length
    let M := State d (n+1)
    let R := lift (d:=d) (basis (0:Fin (n+1)))
    let b := observedColumn (spareCompletion (paddedCoeff C.p (h+1) (Wn C.p h) g₁ g₂))
      (Fin.last n) (precisionGain p)
    let sl := sampleLength (1/16) g₁ g₂
    let T := chartT C.frame C.p1 R
    let P := gibbs (scaledPotential C.U C.a)
    ∀ e : M≃M, (∀y,e y=T (t,y)) → ∀ y : M,
      let L := fun v=>Real.log (obs e (raw k b) v / rdens P R t v)
      let V := fun v=>adv T e t v-initVel (logDensity P (1-t^2)) R t v
      let z₀ := R.adjoint y.2
      let zβ := rawZ k p b y
      let Δ := Fout C.frame t y.1 z₀-fitted C.frame C.p1 t y.1 z₀
      ENNReal.ofReal |fderiv ℝ L (e y) (V (e y))-sl*inner ℝ zβ Δ|=
        literalSlot C t y.1 sl (readBlock 0 y.2) zβ := by
  intro n M R b sl T P e he y L V z₀ zβ Δ
  classical
  have hA : 90≤C.A := by have := C.hA; omega
  have ht' : t∈Icc (0:ℝ) (1/2) := ⟨ht.1.le,ht.2.le⟩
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
  have hb : precisionGain p*b 0=sl := by
    have ha : reduced (paddedCoeff C.p (h+1) (Wn C.p h) g₁ g₂) (fun _=>1)=
        paddedCoeff C.p (h+1) (Wn C.p h) g₁ g₂ := by ext j; simp [reduced]
    simpa only [ha] using VisitInitialSourceCoefficients.root_native C.p (h+1)
      (Wn C.p h) g₁ g₂ hp (fun _=>1) rfl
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
  let L₀ := fun w : M=>Real.log (raw k b w / rdens P R 0 w)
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
  have hVel : V (e y)=((0:X),R Δ) :=
    VisitInitialEntropyActualVelocity.actual hA C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode
      R hR t hRadius e he y
  have hDelta : mark C.frame t y.1 z₀ .delta=Δ :=
    VisitInitialEntropyFittedDelta.actual C.frame C.p1 t y.1 z₀
  have hZ : R.adjoint y.2=readBlock (0:Fin (n+1)) y.2 := by
    ext j
    change (lift (basis (0:Fin (n+1)))).adjoint y.2 j=(readBlock (0:Fin (n+1)) y.2) j
    rw [basis_adjoint]
    rfl
  have hSplit := VisitInitialEntropyScoreDot.actual C t θ R hR D hDθ
    (hS.differentiable (by norm_num)) (hI.differentiable (by norm_num))
    e (hEf.differentiable (by norm_num)) (hEi.differentiable (by norm_num))
    (fun w=>(he w).trans (hTe w)) L L₀ J hL hL₀ hGJ hFpull hGauge
    (hLog.differentiable (by norm_num)) y zβ sl hRaw
  dsimp only at hSplit
  rw [hDelta,VisitInitialEntropyLiteralSlot.original C ht' θ hθM,hZ] at hSplit
  rw [hVel]
  exact hSplit

#print axioms actual
end
end ColdStartV13.VisitInitialEntropyMaterialSplit
