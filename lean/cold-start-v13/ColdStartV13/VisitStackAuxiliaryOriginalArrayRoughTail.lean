import ColdStartV13.VisitStackAuxiliaryFixedLengthWholeArrayOmega
import ColdStartV13.VisitStackAuxiliaryFixedLengthLagBank
import ColdStartV13.VisitStackAuxiliaryFixedLengthWDirectTail

namespace ColdStartV13.VisitStackAuxiliaryOriginalArrayRoughTail
open Set Finset MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.RelativeDeBruijn
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.ComparisonTableTree (radius_bounds)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed wide take measurable_take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthWholeArrayOmega (measureCost costs)
open ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical (cost measurable_cost)
open ColdStartV13.VisitStackAuxiliaryFixedLengthWDirectTail (bound)
open ColdStartV13.VisitStackAuxiliaryBPActualRootView (rootView)
open ColdStartV13.VisitStackAuxiliaryBPActualRowView (localView)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel)
open ColdStartV13.VisitTerminalActualUpperLaw (pack)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitNativeChronologicalBridge (dArray)
open ColdStartV13.VisitTerminalNativeTail (Choice phaseEnergy Kex)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open scoped ENNReal ContDiff
noncomputable section
local notation "X" d:max => Space d

theorem arithmetic {d : ℕ} (C : Data d) (K : ℝ≥0∞) :
    ENNReal.ofReal ((C.q⁻¹)^8)*(ENNReal.ofReal ((C.q⁻¹)^567)*(1+K))+
      ENNReal.ofReal ((C.q⁻¹)^96)*K+ENNReal.ofReal ((C.q⁻¹)^567)*(1+K)≤
        ENNReal.ofReal ((C.q⁻¹)^577)*(1+K) := by
  let b := C.q⁻¹
  let B := fun k : ℕ=>ENNReal.ofReal (b^k)
  have hb := VisitTerminalRoughLagPolynomial.qInv_ge_two C
  change 2≤b at hb
  have hb0 : 0≤b := by linarith
  have hb1 : 1≤b := by linarith
  have hm : Monotone B := fun _ _ h=>ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hb1 h)
  have hmul (i j : ℕ) : B i*B j=B (i+j) := by
    unfold B
    rw [←ENNReal.ofReal_mul (pow_nonneg hb0 _),←pow_add]
  have h3 : (3:ℝ≥0∞)≤B 2 := by
    have h : (3:ℝ)≤b^2 := (by norm_num : (3:ℝ)≤2^2).trans
      (pow_le_pow_left₀ (by norm_num) hb 2)
    simpa only [B,ENNReal.ofReal_ofNat] using (ENNReal.ofReal_le_ofReal h)
  have hK : K≤1+K := le_add_of_nonneg_left (show (0:ℝ≥0∞)≤1 from bot_le)
  change B 8*(B 567*(1+K))+B 96*K+B 567*(1+K)≤B 577*(1+K)
  rw [←mul_assoc,hmul]
  calc
    _≤B 575*(1+K)+B 575*(1+K)+B 575*(1+K) :=
      add_le_add (add_le_add le_rfl (mul_le_mul' (hm (by decide)) hK))
        (mul_le_mul' (hm (by decide)) le_rfl)
    _=3*(B 575*(1+K)) := by ring
    _≤B 2*(B 575*(1+K)) := mul_le_mul' h3 le_rfl
    _=_ := by rw [←mul_assoc,hmul]

/-- Full original terminal θ=1 support estimate, pointwise through
p⋆+6, on just the one actual wide input array. The two external inputs
are exactly the weighted scored-geometry and the true first-stack
tested operator norm. The precision, momentum law and all local
row charges are not assumed and are not resampled. -/
theorem actual :
    ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A→
    ∀ (u : C.ClockChoice) (Λ : Measure ((X d)×(X d))) [IsProbabilityMeasure Λ]
      (ν : Measure (X d)) [IsProbabilityMeasure ν] (_hKL : klDiv Λ (ν.prod (stdGaussian (X d)))≠⊤)
      (ζ : Reduction C.p C.H) {s t p : ℝ},
    s∈Set.Icc (0:ℝ) (1/16)→t∈Set.Icc (0:ℝ) (1/2)→10≤p→p≤endPoint C.L+6→
    let h:=C.H-1
    let H : C.H=h+1 := by
      have hK:=C.k16
      dsimp [h,Data.H]
      omega
    ∀ (E : State d (M C.p h)≃State d (M C.p h)),ContDiff ℝ 2 E → Continuous E.symm →
    ∀ (g₁ g₂ : ℝ) (θ₀ : (X d)→(X d)≃ᵐ(X d)),VisitCoefficientInitialNativeLag.Matches C t θ₀ →
      ∀ (θ : N C.p h→(X d)→((X d)×(X d))≃ᵐ((X d)×(X d))),
        (∀ w,let i := root C w
          let a := branch C H w
          let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
          VisitCoefficientLocalNativeLag.Matches C hr.1 hr.2 false (u i a) (θ w)) →
      ∀ (J : (X d)→ℝ),ContDiff ℝ 2 J → ∀ (k : Joint (X d)→ℝ),ContDiff ℝ 2 k → (∀v,0<k v) →
        (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
          (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (X d))) k →
      ∀ (v : Fin (M C.p h)→ℝ),(∑ i,(v i)^2)≤4→
        (∀ y (w : ArraySpace (M C.p h) d),‖dArray E y w-w‖≤bound C*‖w‖) →
      ∀ (L : State d (M C.p h)→ℝ≥0∞),Measurable L →
        (let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
         let m₀ := rootView C t E θ₀ (rel J k b)
         let m := fun w=>localView C w g₁ g₂ E (θ w) false (rel J k b)
         ∀ y,L y≤ENNReal.ofReal ((C.q⁻¹)^8)*
           (ENNReal.ofReal (‖m₀ (pack y)‖^2)+∑w,ENNReal.ofReal (‖m w (pack y)‖^2))) →
        let W := cost E v (column (H ▸ ζ : Reduction C.p (h+1)) s p) k p
        measureCost C H t u Λ ζ E s p L W≤ENNReal.ofReal ((C.q⁻¹)^577)*(1+Kex Λ ν) := by
  obtain ⟨A₀,h₀⟩ := VisitStackAuxiliaryFixedLengthLagBank.actual
  obtain ⟨A₁,h₁⟩ := VisitTerminalAllMarkShifted.uniform
  refine ⟨max A₀ A₁,?_⟩
  intro d C hA u Λ _ ν _ hKL ζ s t p hs ht hp hpTop h H E hE hI g₁ g₂ θ₀ hθ₀ θ hθ J hJ
    k hk hkP hLaw v hv hWG L hL hLG W
  let S := State d (M C.p h)
  let Z := wide Λ ζ s p
  let O := observed Λ ζ s p H E
  let T := (⇑E : S→S) ∘ take (grid:=C.p) (d:=d) H
  let P := ENNReal.ofReal ((C.q⁻¹)^8)
  let a := fun w : N C.p h=>(⟨root C w,branch C H w,false⟩ : Choice C)
  have hCard : (Fintype.card (N C.p h):ℝ)≤Fintype.card (Option (N C.p h)) := by
    exact_mod_cast Fintype.card_le_of_injective (Option.some : N C.p h→Option (N C.p h))
      (fun _ _ H₀=>Option.some.inj H₀)
  have hNL := h₀ C ((le_max_left A₀ A₁).trans hA) u Λ ν hKL ζ hs ht hp hpTop
    E hE.continuous hI g₁ g₂ θ₀ hθ₀ θ hθ J hJ k hk hkP hLaw
  have hLL : (∫⁻ y,L y ∂O)≤P*(ENNReal.ofReal ((C.q⁻¹)^567)*(1+Kex Λ ν)) := by
    refine (lintegral_mono hLG).trans ?_
    rw [lintegral_const_mul' P _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl hNL
  have hWW : (∫⁻ y,W y ∂O)≤ENNReal.ofReal ((C.q⁻¹)^96)*Kex Λ ν :=
    VisitStackAuxiliaryFixedLengthWDirectTail.actual C H Λ ν hKL ζ hs hp hpTop E hE.continuous hI k hk hkP
      hLaw v hv hWG
  have hErr : (∫⁻ y,costs C H t u Λ ζ s p y ∂Z)=phaseEnergy C t u Λ ζ a s p :=
    VisitStackAuxiliaryFixedLengthOriginalErrors.actual C H ht u Λ ζ s hp (fun _=>false)
  have hEE := h₁ C ((le_max_right A₀ A₁).trans hA) u Λ ν hKL ζ a
    (hCard.trans (VisitTerminalRoughLagCard.actual C).2.1) hs ht hp hpTop
  have hW : Measurable W := measurable_cost E hE hI _ _ k hk hkP p
  have hT : Measurable T := hE.continuous.measurable.comp (measurable_take H)
  let LW := fun z : Space d×ArraySpace (Total C.p C.H+1) d=>L (T z)+W (T z)
  have hLM : Measurable (fun z : Space d×ArraySpace (Total C.p C.H+1) d=>L (T z)) := hL.comp hT
  have hWM : Measurable (fun z : Space d×ArraySpace (Total C.p C.H+1) d=>W (T z)) := hW.comp hT
  have hLW : Measurable LW := hLM.add hWM
  have hOl : (∫⁻ z,L (T z) ∂Z)=∫⁻ y,L y ∂O := (lintegral_map hL hT).symm
  have hOw : (∫⁻ z,W (T z) ∂Z)=∫⁻ y,W y ∂O := (lintegral_map hW hT).symm
  change (∫⁻ z,LW z+costs C H t u Λ ζ s p z ∂Z)≤_
  rw [lintegral_add_left hLW,hErr]
  unfold LW
  rw [lintegral_add_left hLM,hOl,hOw]
  exact (add_le_add (add_le_add hLL hWW) hEE).trans (arithmetic C _)

end
end ColdStartV13.VisitStackAuxiliaryOriginalArrayRoughTail
#print axioms ColdStartV13.VisitStackAuxiliaryOriginalArrayRoughTail.arithmetic
#print axioms ColdStartV13.VisitStackAuxiliaryOriginalArrayRoughTail.actual
