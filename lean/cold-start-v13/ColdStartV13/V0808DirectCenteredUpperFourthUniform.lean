import ColdStartV13.V0808DirectCenteredUpperFourth

/-! The same literal proof and coefficient, with one dimension-independent witness before the dimension binder. -/
namespace ColdStartV13.V0808DirectCenteredUpperFourthUniform
open Set MeasureTheory ProbabilityTheory Module InnerProductSpace ContinuousLinearMap
open scoped ENNReal Gradient MeasureTheory BigOperators
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.VisitNativeAncestralDensity (State rawLaw)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced)
open ColdStartV13.VisitTerminalAllLabels (size paths paths_inj)
open ColdStartV13.VisitSparePhysical (basis)
open ColdStartV13.VisitFullArrayChart (replaceRow)
open ColdStartV13.VisitRootMomentumInverse (initialMomentumAt)
open ColdStartV13.VisitMomentumRegression (absoluteGain)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.HeatEquation (density gaussian_density_contDiff_pos)
open ColdStartV13.V0808InitialUnitInputEnvelope (unitInput)
open ColdStartV13.V0808InitialHeldSideHaar (face restore rootLift face_meas leftInv)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808InitialHeldSideFactor (retainedSwap retainedSwap_prob swapSpare)
open ColdStartV13.V0808InitialHeldUnitRows (unitSpare)
open ColdStartV13.V0808InitialHeldFromUnitAndHigh (observe)
open ColdStartV13.V0808InitialHeldScheduledUpper (NativeFactor)
open ColdStartV13.V0808MixedHeldNormalizedScheduledJet (normalized sideMass)
open ColdStartV13.V0808DirectCenteredUpperScore (centered from_ambient)
open ColdStartV13.VisitPostChartFourthTransport (absScore fourth price)
open ColdStartV13.VisitPostChartPhysicalRaw (rawCap)
open ColdStartV13.VisitPostChartObservedPhase ColdStartV13.VisitPostChartWhitening
open ColdStartV13.VisitActualSourceScoreFourth (scalarGaussianFourth scalarGaussianFourth_nonneg)
open ColdStartV13.Precision (ξ)
open ColdStartV13.V0808DirectCenteredUpperFourth (scalar)
noncomputable section

theorem calibrated :
    ∃ C₀ : ℕ, ∀ {d : ℕ} (C : Data d) (g₁ g₂ : ℝ),
      let h := C.H-1
      let nw := size C.p h
      let m := (paddedRows C.p (h+1) nw g₁ g₂).length+1
      price (finrank ℝ (Space d)+finrank ℝ (ArraySpace m d)) 10 117440512
        (ENNReal.ofReal (rawCap d m (ξ C.A C.k C.κ)))≤ENNReal.ofReal ((2:ℝ)^(C.L*C₀)) := by
  obtain ⟨k,hk⟩:=pow_unbounded_of_one_lt (max 256 scalarGaussianFourth) (by norm_num:(1:ℝ)<2)
  let T := k+28
  refine ⟨T*26,?_⟩
  intro d C g₁ g₂ h nw m
  let R : ℝ := 2^C.L
  let r : ℝ := R^T
  have hR : 2≤R := by
    simpa only [R,pow_one] using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) C.pars.2.2)
  have hR₁ : 1≤R := by linarith only [hR]
  have hT : T≠0 := by dsimp [T];omega
  have hRr : R≤r := le_self_pow₀ hR₁ hT
  have hkR : (2:ℝ)^k≤r := (pow_le_pow_left₀ (by norm_num) hR _).trans
    (pow_le_pow_right₀ hR₁ (by dsimp [T];omega))
  have h27 : R^27≤r := pow_le_pow_right₀ hR₁ (by dsimp [T];omega)
  obtain ⟨hd,hξ,hξi,h10,hH⟩ := V0808DirectFourthWidth.actual_inputs C
  have hm : (m:ℝ)≤R := V0808DirectFourthCanonicalRoster.width C g₁ g₂
  have hh := scalar (d:=d) (n:=m) (ξ:=ξ C.A C.k C.κ) (r:=r)
    ((le_max_left _ _).trans (hk.le.trans hkR)) ((le_max_right _ _).trans (hk.le.trans hkR))
    (hm.trans hRr) (hd.trans hRr) hξ (hξi.trans hRr) (by norm_num)
    (h10.trans h27) (by norm_num) (hH.trans h27)
  simp only [Space,ArraySpace,finrank_euclideanSpace,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  exact hh.trans_eq (congrArg ENNReal.ofReal (by dsimp [r,R];rw [←pow_mul,←pow_mul]))

set_option maxHeartbeats 1300000 in
/-- Canonical scheduled old-phase roster, original high precision, original
normalized factor rv and literal heat reference. No bound on a conditional
side and no prior fourth-moment premise is inserted. -/
theorem actual :
    ∃ C₀ : ℕ, ∀ {d : ℕ} (C : Data d) (depth : ℕ) (hist : ℕ→ℝ×ℝ)
      (step time : ℕ) (g₁ g₂ : ℝ) (P : Measure (Space d)) [IsProbabilityMeasure P]
      {t v : ℝ} (_ht : t∈Icc (0:ℝ) (1/2)) (_hv : 10≤v),
      let h := C.H-1
      let H := h+1
      let nw := size C.p h
      let ps := paths C.p h
      let ξ₀ := ξ C.A C.k C.κ
      let m := (paddedRows C.p H nw g₁ g₂).length
      ∀ ζ : Fin m→ℝ, (∀ i,0≤ζ i) → (∀ i,ζ i≤1) →
      let Y := State d (m+1)
      let j := Fin.last m
      let R := lift (d:=d) (basis (0:Fin (m+1)))
      let η := reduced (paddedCoeff C.p H nw g₁ g₂) ζ
      let c := ∑ k,(η k)^2
      let J := fun (a : ArraySpace (m+1) d) (x : (Space d))=>
        -Real.log (density P (1-t^2) (x+t • R.adjoint a))
      ∀ E : Y≃Y, (∀ y,E y=replaceRow R
        (fun x z=>initialMomentumAt C.frame C.p1 ((2*t,x),z)) y) →
      let Γ := (rawLaw C.frame depth ξ₀ hist step H nw time g₁ g₂ ps ζ v).map E
      let Γ₁ := (unitInput C.frame depth ξ₀ hist step H nw time g₁ g₂ ps ζ).map E
      ∀ rv : NativeFactor j (absoluteGain c v) Γ₁ Γ,
        let W := centered j rv.fullDensity J
        let B := (2:ℝ)^(C.L*C₀)
        let ν := Γ.map (face j)
        (Integrable (fun y=>‖W (face j y)‖^4) Γ ∧ (∫ y,‖W (face j y)‖^4 ∂Γ)≤B) ∧
          Integrable (fun q=>‖W q‖^4) ν ∧ (∫ q,‖W q‖^4 ∂ν)≤B := by
  obtain ⟨C₀,hCal⟩ := calibrated
  refine ⟨C₀,?_⟩
  intro d C depth hist step time g₁ g₂ P Pprob t v ht hv h H nw ps ξ₀ m ζ hζ₀ hζ₁ Y j R η c J
    E he Γ Γ₁ rv W B ν
  let : IsProbabilityMeasure P := Pprob
  have hJ (a : ArraySpace (m+1) d) : Differentiable ℝ (J a) := by
    have hr : 0<1-t^2 := by
      nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    obtain ⟨hC,hP⟩ := gaussian_density_contDiff_pos P hr
    have hT : ContDiff ℝ 1 (fun x : (Space d)=>x+t • R.adjoint a) := contDiff_id.add contDiff_const
    exact ((((hC.of_le (by norm_num)).comp hT).log (fun x=>(hP (x+t • R.adjoint a)).ne')).neg).differentiable
      (by norm_num)
  have he' : ∀ y,E y=V0808ClosedNativeChart.slice C t y := he
  obtain ⟨hE,hI,hInv,hJet⟩ := V0808DirectFourthNativeGeometry.chart C ht E he'
  let ν₁ := (Γ₁.map (split j)).fst
  let κ := unitSpare j rv.unitDensity
  let : IsProbabilityMeasure ν₁ := rv.retainedProb
  let : IsMarkovKernel κ := rv.unitSpareMarkov
  let R₁ := retainedSwap ν₁
  let : IsProbabilityMeasure R₁ := retainedSwap_prob ν₁
  have hF : Γ.map (face j)=R₁.fst ⊗ₘ (R₁.condKernel ⊗ₖ swapSpare (observe κ (absoluteGain c v))) :=
    V0808InitialHeldSideFactor.actual j Γ ν₁ (observe κ (absoluteGain c v)) rv.fullSplit
  have hProb : IsProbabilityMeasure (Γ.map (face j)) := by rw [hF];infer_instance
  let : IsProbabilityMeasure Γ := (Measure.isProbabilityMeasure_map_iff (face_meas j).aemeasurable).1 hProb
  have hξ : 0<ξ₀ := (V0808DirectFourthWidth.actual_inputs C).2.1
  have hRosters : Function.Injective ps := paths_inj C.p h
  have hAmbient := V0808DirectNativeAmbientFourth.actual C depth hξ hist step H nw time
    g₁ g₂ ps hRosters ζ hζ₀ hζ₁ hv E hE hI hInv hJet rv.fullDensity
    rv.fullSmooth.continuous rv.fullPos rv.fullLaw
  have h4 : fourth Γ rv.fullDensity≤ENNReal.ofReal B := hAmbient.trans (hCal C g₁ g₂)
  exact from_ambient j Γ rv.fullDensity rv.fullSmooth rv.fullPos rv.sideMassPos J hJ
    (by positivity) h4


end
end ColdStartV13.V0808DirectCenteredUpperFourthUniform
#assert_standard_axioms ColdStartV13.V0808DirectCenteredUpperFourthUniform.calibrated
#assert_standard_axioms ColdStartV13.V0808DirectCenteredUpperFourthUniform.actual
