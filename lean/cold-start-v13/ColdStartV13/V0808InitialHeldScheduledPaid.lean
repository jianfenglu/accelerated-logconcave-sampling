import ColdStartV13.V0808InitialHeldPaidRead
import ColdStartV13.V0808InitialHeldScheduledUpper

set_option maxHeartbeats 1500000

/-! Original scheduled upper position trace and its exact false-root
paid integral, both on the original observed experiment and old
normalized momentum. This closes the held input to HEB, not weighted W. -/
namespace ColdStartV13.V0808InitialHeldScheduledPaid
open Set Filter MeasureTheory ProbabilityTheory WithLp
open scoped Gradient ENNReal MeasureTheory ProbabilityTheory BigOperators
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.VisitSparePhysical (basis observedColumn precisionGain)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff paddedCoeff_mass)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced reduced_mass)
open ColdStartV13.VisitNativeAncestralDensity (State rawLaw vol)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitFullArrayChart (replaceRow)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitRootMomentumInverse (initialMomentumAt)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitMomentumRegression (absoluteGain physical_noise_lower)
open ColdStartV13.HeatEquation (density)
open ColdStartV13.FisherHeatPointwise (logDensity)
open ColdStartV13.VisitComplementDensity (stdDensity)
open ColdStartV13.VisitController (Edge)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.GibbsCurvature (gibbs scaledPotential gibbs_probability scaled_integrable gibbs_integrable_of_mode)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.RetainedWarmLikelihood (ell)
open ColdStartV13.V0808InitialHeldSideHaar (face restore)
open ColdStartV13.V0808InitialHeldSideFactor (swapSpare)
open ColdStartV13.V0808InitialCanonicalUpperContinuous (row)
open ColdStartV13.V0808InitialHeldUnitRows (unitSpare)
open ColdStartV13.V0808InitialUnitInputEnvelope (unitInput)
open ColdStartV13.V0808InitialHEBRootProduct (rootOnly pricedRead)
open ColdStartV13.V0808InitialFixedArrayPosition (held)
open ColdStartV13.V0808InitialThinFalsePrice (paid)
open ColdStartV13.V0808InitialRawPhase (rawRead)
open ColdStartV13.V0808InitialSourceScoreMatch (score)
open ColdStartV13.V0808ZeroClockProduct (momentum)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Z" => (X×X)
local notation "Q" => (X×(X×X))

theorem actual (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ) (hist : ℕ→ℝ×ℝ)
    (step H nw time : ℕ) (g₁ g₂ : ℝ) (paths : Fin nw→List (Edge C.p)) (hpaths : Function.Injective paths)
    {t p : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀z,0<k z) :
    let Λ := phaseLaw C.frame depth ξ hist (step+1)
    (momentumObservedLaw Λ (precisionGain p) (Real.sqrt (1-(precisionGain p)^2))).map (WithLp.toLp 2)=
      densityLaw (stdGaussian (Joint X)) k →
    let n := (paddedRows C.p H nw g₁ g₂).length
    let ζ : Fin n→ℝ := rootOnly
    let M := State d (n+1)
    let i : Fin (n+1) := 0
    let j := Fin.last n
    let A := ArraySpace (n+1) d
    let R := lift (d:=d) (basis i)
    let η := reduced (paddedCoeff C.p H nw g₁ g₂) ζ
    let β := absoluteGain (∑a,(η a)^2) p
    let b := observedColumn (spareCompletion η) j (precisionGain p)
    let s := sampleLength (1/16) g₁ g₂
    let P := gibbs (scaledPotential C.U C.a)
    let J₀ := fun x=>-logDensity P 1 x
    ∀ E : M≃M, (∀y,E y=replaceRow R (fun x z=>initialMomentumAt C.frame C.p1 ((2*t,x),z)) y) →
    let Γ₁ := (unitInput C.frame depth ξ hist step H nw time g₁ g₂ paths ζ).map E
    let Γ := (rawLaw C.frame depth ξ hist step H nw time g₁ g₂ paths ζ p).map E
    let _f := obs E (raw k b)
    let u := fun y=>score k J₀ (rawRead b (E.symm y))
    let L : Q→X := fun a=>paid C t s a.1 a.2.1 a.2.2
    let R₀ := fun y : M=>((E.symm y).1,(readBlock 0 (E.symm y).2,
      momentum k (precisionGain p) (rawRead b (E.symm y))))
    letI := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
    ∃ f₁ : M→ℝ, Γ₁=densityLaw (vol d (n+1)) f₁ ∧ Measurable L ∧
      let κ₁ := unitSpare j f₁
      let κ := fun a : A=>Kernel.sectR (swapSpare κ₁) a
      let B₁ := fun a : A=>∫ z : Z,f₁ (restore j (a,z)) ∂((volume : Measure X).prod volume)
      let J := fun (a : A) (x : X)=>-Real.log (density P (1-t^2) (x+t • R.adjoint a))
      let A₀ := fun (a : A) (x : X)=>Real.log (row j a f₁ x/B₁ a)+J a x
      let U := fun y : M=>gradient (fun x=>A₀ (face j y).1 x+
        ell (κ (face j y).1 x) β (readBlock j y.2)) y.1
      (∀ᵐ y ∂Γ,U y=u y+L (R₀ y)) ∧
      (∫⁻y,ENNReal.ofReal (‖U y-u y‖^2) ∂Γ)=
        pricedRead (grid:=C.p) H Λ s p (fun a=>ENNReal.ofReal (‖L a‖^2)) := by
  intro Λ hK n ζ M i j A R η β b s P J₀ E he Γ₁ Γ f u L R₀
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
  let : IsProbabilityMeasure P := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode))
  have ht₀ : 0<1-t^2 := by nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hz (i : Fin n) : 0≤ζ i ∧ ζ i≤1 := by unfold ζ rootOnly; split_ifs <;> norm_num
  obtain ⟨rf⟩ := V0808InitialHeldScheduledUpper.native_factor C depth hξ hist step H nw time
    g₁ g₂ paths hpaths ht hp ζ (fun i=>(hz i).1) (fun i=>(hz i).2) E he
  let f₁ := rf.unitDensity
  have hΓ₁ : Γ₁=densityLaw (vol d (n+1)) f₁ := rf.unitLaw
  have hn : 0<n := by simp [n,paddedRows]
  have hij : i≠j := fun h=>Nat.ne_of_lt hn (congrArg Fin.val h)
  have hmass : ∑ k,(η k)^2≤1/128 :=
    (reduced_mass _ ζ (fun i=>(hz i).1) (fun i=>(hz i).2)).trans
      (paddedCoeff_mass C.p H nw C.p1 g₁ g₂)
  have hN : 0≤∑ k,(η k)^2 := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hβ : β^2<1 := by
    have hv := physical_noise_lower hN hmass hp
    change 1/(2*p)≤1-β^2 at hv
    have hp₀ : 0<p := (show (0:ℝ)<10 by norm_num).trans_le hp
    have h₀ : 0<1/(2*p) := div_pos zero_lt_one (mul_pos (by norm_num) hp₀)
    linarith only [hv,h₀]
  have hUp := V0808InitialHeldScheduledUpper.native_gradient P ht₀ i j hij t hβ Γ₁ Γ rf
  have hPosB (a : A) : 0<∫ z : Z,rf.fullDensity (restore j (a,z)) ∂((volume : Measure X).prod volume) :=
    rf.sideMassPos a
  obtain ⟨_,_,_,_,_,_,_,_,_,hE,hI⟩ := V0808InitialPositionSelectedChart.actual C ht i E he
  have hfEq : rf.fullDensity=f := V0808InitialHeldChosenDensity.actual C.frame depth hξ hist step H nw time
    C.p1 g₁ g₂ paths hpaths ζ (fun i=>(hz i).1) (fun i=>(hz i).2) hp k hk hkP hK
    E hE hI rf.fullDensity rf.fullSmooth.continuous rf.fullPos rf.fullLaw
  dsimp only at hUp
  rw [hfEq] at hUp hPosB
  obtain ⟨mL,hPrice⟩ := V0808InitialHeldFalsePriceRead.actual C depth hξ hist step H nw time g₁ g₂
    paths hpaths ht hp k hk hkP hK E he
  let B := fun y : M=>∫ z : Z,f (restore j ((face j y).1,z)) ∂((volume : Measure X).prod volume)
  have hb : ∀ᵐ y ∂Γ,0<B y := ae_of_all _ (fun y=>hPosB (face j y).1)
  obtain ⟨hPoint,hInt⟩ := hPrice B hb
  refine ⟨f₁,hΓ₁,mL,?_⟩
  intro κ₁ κ B₁ J A₀ U
  have ha : ∀ᵐ y ∂Γ,U y=u y+L (R₀ y) := by
    filter_upwards [hUp,hPoint] with y hy hpy
    exact hy.trans hpy
  refine ⟨ha,?_⟩
  calc
    _ = ∫⁻ y,ENNReal.ofReal (‖gradient (held P (1-t^2) (t • R.adjoint) f y.2 (readBlock j y.2) (B y)) y.1-u y‖^2) ∂Γ := by
      apply lintegral_congr_ae
      filter_upwards [ha,hPoint] with y hu hv
      have hu' : U y=u y+L (R₀ y) := hu
      have hv' : gradient (held P (1-t^2) (t • R.adjoint) f y.2 (readBlock j y.2) (B y)) y.1 =
          u y+L (R₀ y) := hv
      exact congrArg (fun z : X=>ENNReal.ofReal (‖z-u y‖^2)) (hu'.trans hv'.symm)
    _ = _ := hInt

end
end ColdStartV13.V0808InitialHeldScheduledPaid
#assert_standard_axioms ColdStartV13.V0808InitialHeldScheduledPaid.actual
#print axioms ColdStartV13.V0808InitialHeldScheduledPaid.actual
