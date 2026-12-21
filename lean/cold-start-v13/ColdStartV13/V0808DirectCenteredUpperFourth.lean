import ColdStartV13.V0808DirectNativeAmbientFourth
import ColdStartV13.V0808DirectFourthNativeGeometry
import ColdStartV13.V0808DirectFourthCanonicalRoster
import ColdStartV13.V0808DirectCenteredUpperScore

/-! The normalized upper field on the genuine selected old-phase face has a
global fourth centered moment.  The existing selected NativeFactor is used;
we do not choose a new conditional version or price every erased fibre. -/
namespace ColdStartV13.V0808DirectCenteredUpperFourth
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
noncomputable section

variable {d : ℕ}
local notation "X" => Space d

/- Reuse the original scalar proof (VisitPostChartDyadicPrice.scalar),
   not its unrelated VisitPostChartAllVisits import chain. -/
theorem scalar {d n:ℕ} {r ξ l h:ℝ} (hr:256≤r) (hm:scalarGaussianFourth≤r) (hn:(n:ℝ)≤r)
    (hd:(d:ℝ)≤r) (hξ:0<ξ) (hx:ξ⁻¹≤r) (hl₀:0≤l) (hl:l≤r) (hh₀:0≤h) (hh:h≤r) :
    price ((d:ℝ)+(n:ℝ)*d) l h (ENNReal.ofReal (rawCap d n ξ))≤ENNReal.ofReal (r^26) := by
  have h1:1≤r:=by linarith
  have h0:0≤r:=by linarith
  have hscalar:=scalarGaussianFourth_nonneg
  have hrat : (1+ξ)/ξ=1+ξ⁻¹ :=by field_simp;ring
  have hdiag:diagCap ξ≤r^2:=by
    unfold diagCap;rw [hrat];nlinarith only [hx,hr,mul_nonneg (sub_nonneg.mpr (show 3≤r by linarith)) h0]
  have hnd : (n:ℝ)*d≤r*r := mul_le_mul hn hd (by positivity) h0
  have hdy:(4:ℝ)*(d:ℝ)^2*scalarGaussianFourth≤r*r^2*r := by gcongr; linarith
  have hphase:phaseCap d ξ≤r^12:=by
    unfold phaseCap
    exact (mul_le_mul (pow_le_pow_left₀ (cap_pos hξ) hdiag 4) hdy (mul_nonneg (by positivity) hscalar) (by positivity)).trans_eq (by ring)
  have htab:((n:ℝ)*d)^2*scalarGaussianFourth≤r^5 :=(mul_le_mul (pow_le_pow_left₀ (by positivity) hnd 2) hm hscalar (by positivity)).trans_eq (by ring)
  have hraw:rawCap d n ξ≤r^13 := by
    unfold rawCap
    have hh1:=htab.trans (pow_le_pow_right₀ h1 (by decide:5≤12))
    calc
      _ ≤ 16*(r^12+r^12):=by gcongr
      _ = 32*r^12 := by ring
      _ ≤ r*r^12 := by gcongr;linarith
      _ = _ :=by ring
  have hdim: (d:ℝ)+(n:ℝ)*d≤r^3 :=by
    have hc:r*r≤r^2 :=(pow_two r).symm.le
    have hd2:=hd.trans (le_self_pow₀ h1 (by decide:2≠0))
    calc
      _ ≤ r^2+r^2:=add_le_add hd2 (hnd.trans hc)
      _ = 2*r^2:=by ring
      _ ≤ r*r^2:=by gcongr;linarith
      _ = _:=by ring
  have hdim2:(((d:ℝ)+(n:ℝ)*d)*l*h)^4≤r^20 :=by
    have hcomp:= mul_le_mul (mul_le_mul hdim hl hl₀ (by positivity)) hh hh₀ (by positivity)
    exact (pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by positivity) hl₀) hh₀) hcomp 4).trans_eq (by ring)
  have hr₀:0≤rawCap d n ξ :=by unfold rawCap phaseCap;positivity [scalarGaussianFourth_nonneg]
  unfold price
  rw [←ENNReal.ofReal_add hr₀ (by positivity),←ENNReal.ofReal_mul (by positivity:(0:ℝ)≤16*l^4)]
  apply ENNReal.ofReal_le_ofReal
  have hraw2:=hraw.trans (pow_le_pow_right₀ h1 (by decide:13≤20))
  calc
    _ ≤ 16*r^4*(r^20+r^20):=by gcongr
    _ = 32*r^24:=by ring
    _ ≤ r*r^24:=by gcongr;linarith
    _ = r^25:=by ring
    _ ≤ _:=pow_le_pow_right₀ h1 (by decide)

theorem calibrated :
    ∃ C₀ : ℕ, ∀ (C : Data d) (g₁ g₂ : ℝ),
      let h := C.H-1
      let nw := size C.p h
      let m := (paddedRows C.p (h+1) nw g₁ g₂).length+1
      price (finrank ℝ X+finrank ℝ (ArraySpace m d)) 10 117440512
        (ENNReal.ofReal (rawCap d m (ξ C.A C.k C.κ)))≤ENNReal.ofReal ((2:ℝ)^(C.L*C₀)) := by
  obtain ⟨k,hk⟩:=pow_unbounded_of_one_lt (max 256 scalarGaussianFourth) (by norm_num:(1:ℝ)<2)
  let T := k+28
  refine ⟨T*26,?_⟩
  intro C g₁ g₂ h nw m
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
    ∃ C₀ : ℕ, ∀ (C : Data d) (depth : ℕ) (hist : ℕ→ℝ×ℝ)
      (step time : ℕ) (g₁ g₂ : ℝ) (P : Measure X) [IsProbabilityMeasure P]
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
      let J := fun (a : ArraySpace (m+1) d) (x : X)=>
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
  obtain ⟨C₀,hCal⟩ := calibrated (d:=d)
  refine ⟨C₀,?_⟩
  intro C depth hist step time g₁ g₂ P Pprob t v ht hv h H nw ps ξ₀ m ζ hζ₀ hζ₁ Y j R η c J
    E he Γ Γ₁ rv W B ν
  let : IsProbabilityMeasure P := Pprob
  have hJ (a : ArraySpace (m+1) d) : Differentiable ℝ (J a) := by
    have hr : 0<1-t^2 := by
      nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    obtain ⟨hC,hP⟩ := gaussian_density_contDiff_pos P hr
    have hT : ContDiff ℝ 1 (fun x : X=>x+t • R.adjoint a) := contDiff_id.add contDiff_const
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
end ColdStartV13.V0808DirectCenteredUpperFourth

#assert_standard_axioms ColdStartV13.V0808DirectCenteredUpperFourth.calibrated
#assert_standard_axioms ColdStartV13.V0808DirectCenteredUpperFourth.actual
#print axioms ColdStartV13.V0808DirectCenteredUpperFourth.actual
