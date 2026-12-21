import ColdStartV13.V0808GainChronologicalFieldBorel
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarChargeScalars
import ColdStartV13.V0808GainChronologicalJointTerminal
import ColdStartV13.V0808GainChronologicalDisplacementTail
import ColdStartV13.V0808GainChronologicalLengthB2Tail
import ColdStartV13.V0808GainChronologicalB2Finite
import ColdStartV13.V0808GainChronologicalUpperBills
import ColdStartV13.V0808GainChronologicalHighMarkCharge
import ColdStartV13.V0808GainChronologicalDirectRateRead

/-! Exactly two terminal precision strips of the native chronological
mixed window. Allow q^595 locally (signed grid chart), but retain the same
q^660 final terminal cap and the same a*T compensation as the original. -/
namespace ColdStartV13.V0808GainChronologicalTerminalUpper
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction Total)
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open VisitNativeTraceRead (atom peek)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed take)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement cost)
open VisitActualPathHessianPrice (pathRadius)
open VisitCoefficientWeightedTable (weighted)
open VisitJointPhaseWhite (Joint)
open VisitPrecisionAverage (endPoint)
open V0808GainStarChargeScalars (terminal mass)
open V0808GainAllChartBook (height Material)
open V0808GainMaximumReadback (Path t₀)
open V0808GainStockScoreChronological (Admissible)
open V0808GainChronologicalSideFrames (radial testedVector)
open V0808GainChronologicalMixedMarks (direction firstMark secondMark)
open V0808PaidGainHessian (prior)
open scoped ENNReal ContDiff BigOperators
noncomputable section
set_option maxHeartbeats 1600000
variable {d : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) (Data.H C-1))
local notation "N" C:max => physicalCount (Data.p C) (Data.H C-1)+size (Data.p C) (Data.H C-1)

private theorem terminal_pair (C : Data d) (F G D W : ℝ→ℝ≥0∞) (I K : ℝ≥0∞)
    (hF : ∀ᵐ p ∂terminal C,
      F p≤3*(ENNReal.ofReal (C.q⁻¹^595)*(1+K)))
    (hD : ∀ᵐ p ∂terminal C,D p≤ENNReal.ofReal (C.q⁻¹^595)*(1+K))
    (hG : ∀ᵐ p ∂terminal C,
      G p≤4*(I+D p)+(2*ENNReal.ofReal C.a)*(ENNReal.ofReal (3*p)*K)+W p+1)
    (hW : (∫⁻ p,W p ∂terminal C)≤2*(ENNReal.ofReal (C.q⁻¹^100*C.a)*K)) :
    let B := ENNReal.ofReal (C.q⁻¹^660)*(1+I+K)
    (∫⁻ p,F p ∂terminal C)≤2*B ∧ (∫⁻ p,G p ∂terminal C)≤2*B := by
  intro B
  let q := C.q⁻¹
  let A := ENNReal.ofReal (q^595)
  let Ksum := (1:ℝ≥0∞)+I+K
  let M := ENNReal.ofReal C.a
  let P := ENNReal.ofReal (q^100*C.a)
  have hq₂ : 2≤q := V0808GainTailNumerics.two_le C
  have hq₁ : 1≤q := (by norm_num : (1:ℝ)≤2).trans hq₂
  have hq₀ : 0≤q := zero_le_one.trans hq₁
  have hM : M≤1 := ENNReal.ofReal_le_one.mpr C.pars.2.1
  have hA : 1≤A := by
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hq₁)
  have hIS : I≤Ksum := (show I≤1+I from self_le_add_left _ _).trans (self_le_add_right _ _)
  have hIA : I≤A*Ksum :=
    hIS.trans (by simpa only [one_mul] using mul_le_mul' hA (le_rfl : Ksum≤Ksum))
  have hKS : K≤Ksum := self_le_add_left _ _
  have hDS : A*(1+K)≤A*Ksum :=
    mul_le_mul' le_rfl (add_le_add (show (1:ℝ≥0∞)≤1+I from self_le_add_right _ _) (le_rfl : K≤K))
  have hP : P≤A := ENNReal.ofReal_le_ofReal
    ((mul_le_of_le_one_right (pow_nonneg hq₀ 100) C.pars.2.1).trans
      (pow_le_pow_right₀ hq₁ (by decide)))
  have hEnd : endPoint C.L+2≤q := by
    have h := (VisitTerminalOriginalCapDyadic.schedule (A:=C.A) (K:=C.k) (s:=C.s)
      rfl (by have := C.hA; omega) C.cut).2
    change endPoint C.L+4≤q at h
    linarith only [h]
  have hp : ∀ᵐ p ∂terminal C,p≤q :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun p hp=>hp.2.trans hEnd)
  have hMp (p : ℝ) (hp : p≤q) :
      (2*M)*(ENNReal.ofReal (3*p)*K)≤6*(A*Ksum) := by
    have hO : ENNReal.ofReal (3*p)≤3*A := by
      have hpow : q≤q^595 := by
        simpa only [pow_one] using pow_le_pow_right₀ hq₁ (by decide : 1≤595)
      have h := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hp.trans hpow)
        (by norm_num : (0:ℝ)≤3))
      simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3),ENNReal.ofReal_ofNat,A] using h
    calc
      _ ≤ (2*1)*((3*A)*Ksum) := mul_le_mul' (mul_le_mul' le_rfl hM) (mul_le_mul' hO hKS)
      _ = _ := by rw [mul_one]; ring
  have hOneS : (1:ℝ≥0∞)≤Ksum :=
    (show (1:ℝ≥0∞)≤1+I from self_le_add_right _ _).trans (self_le_add_right _ _)
  have hOne : (1:ℝ≥0∞)≤A*Ksum := by
    simpa only [one_mul] using mul_le_mul' hA hOneS
  have h16 : 16*(A*Ksum)≤B := by
    have hCoef : (16:ℝ)≤q^4 := (by norm_num : (16:ℝ)=2^4).le.trans
      (pow_le_pow_left₀ (by norm_num) hq₂ 4)
    have he : (16:ℝ)*q^595≤q^660 := calc
      _≤q^4*q^595 := mul_le_mul_of_nonneg_right hCoef (pow_nonneg hq₀ _)
      _=q^(4+595) := (pow_add _ _ _).symm
      _≤_ := pow_le_pow_right₀ hq₁ (by decide)
    have he' : 16*A≤ENNReal.ofReal (q^660) := by
      change (16:ℝ≥0∞)*ENNReal.ofReal (q^595)≤_
      calc
        _=ENNReal.ofReal ((16:ℝ)*q^595) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤16),ENNReal.ofReal_ofNat]
        _≤_ := ENNReal.ofReal_le_ofReal he
    exact (mul_assoc _ _ _).symm.le.trans (mul_le_mul' he' le_rfl)
  constructor
  · have hF' : ∀ᵐ p ∂terminal C,F p≤B := hF.mono (fun p hp=>
      hp.trans ((mul_le_mul' (by norm_num : (3:ℝ≥0∞)≤16) hDS).trans h16))
    calc
      _≤∫⁻ _ : ℝ,B ∂terminal C := lintegral_mono_ae hF'
      _=_ := by rw [lintegral_const,mass,mul_comm]
  · have hG' : ∀ᵐ p ∂terminal C,G p≤15*(A*Ksum)+W p := by
      filter_upwards [hG,hD,hp] with p hg hd hprec
      refine hg.trans ?_
      have hD' : D p≤A*Ksum := hd.trans hDS
      calc
        _≤4*(A*Ksum+A*Ksum)+6*(A*Ksum)+W p+(A*Ksum) :=
          add_le_add
            (add_le_add (add_le_add (mul_le_mul' le_rfl (add_le_add hIA hD')) (hMp p hprec)) le_rfl)
            hOne
        _=_ := by ring
    calc
      _≤∫⁻ p,15*(A*Ksum)+W p ∂terminal C := lintegral_mono_ae hG'
      _=(15*(A*Ksum))*2+(∫⁻ p,W p ∂terminal C) := by
        rw [lintegral_add_left measurable_const,lintegral_const,mass]
      _≤(15*(A*Ksum))*2+2*(A*Ksum) := add_le_add le_rfl
        (hW.trans (mul_le_mul' le_rfl (mul_le_mul' hP hKS)))
      _=2*(16*(A*Ksum)) := by ring
      _≤_ := mul_le_mul' le_rfl h16

private theorem measurable_unit_slice {U₀ V₀ : Type*} [MeasurableSpace U₀]
    [MeasurableSpace V₀] (f : U₀ → V₀)
    (hf : Measurable (fun z : Unit × U₀ => f z.2)) : Measurable f :=
  Measurable.comp (g := fun z : Unit × U₀ => f z.2) (f := @Prod.mk Unit U₀ ())
    hf (measurable_prodMk_left (x := ()))

set_option maxHeartbeats 3200000 in
/-- Pay the high terminal mark and score inputs on the same selected
non-star row. The only geometric premise is the original deterministic
Book displacement certificate, not a new upper price. -/
theorem actual : ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A →
    ∀ (p : Path C),p.row≠some none → ∀ (_step : ℕ)
    (Λ : Measure ((Space d)×(Space d))) [IsProbabilityMeasure Λ]
    (ν : Measure (Space d)) [IsProbabilityMeasure ν],klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    ∀ (I : ℝ≥0∞) (ζ : Reduction C.p C.H) (E : State d (M C.p (C.H-1))≃State d (M C.p (C.H-1)))
      (c : Fin (M C.p (C.H-1))→ℝ),
    ContDiff ℝ 3 E → ContDiff ℝ 3 E.symm → Material C p.start p.clock p.row E c →
    (∀y,(E y).1=y.1) → (∀y,peek (Fin.last (N C)) (E y)=peek (Fin.last (N C)) y) →
    (∀y z,E (y+atom (Fin.last (N C)) z)=E y+atom (Fin.last (N C)) z) →
    (∀ (x z : (Space d)) (y : ArraySpace (Total C.p C.H+1) d) (b : Fin (M C.p (C.H-1))→ℝ),
      (∑i,(b i)^2)≤4 →
      ENNReal.ofReal (‖displacement E b (take (height C) (x,y)) z‖^2)≤
        ENNReal.ofReal (C.q⁻¹^100*C.a)*
          weighted p.start (fun i=>ENNReal.ofReal
            (VisitCoefficientRetainedRows.row C p.start p.clock x i y z))) →
    let r := pathRadius (C.w p.start p.clock p.row).d
    let D := (lift (d:=d) c).adjoint
    ∀ (hr : 0<r),r≤1 → (∀z,D (atom (Fin.last (N C)) z).2=0) →
    ∀ (u : ℝ→Fin (Total C.p ((C.H-1)+1))→ℝ),
    ∀ (k : ℝ→Joint (Space d)→ℝ),Measurable k.uncurry→Admissible Λ k →
    ∀ {s : ℝ},s∈Icc 0 (1/16)→(∑i,(testedVector C (u s) i)^2)≤4 →
    let H := height C
    let ζ₀ := (H ▸ ζ : Reduction C.p ((C.H-1)+1))
    let τ := t₀ C p
    let α := fun v:ℝ=>max 10 v
    let Q := fun v=>observed Λ ζ s (α v) H E
    let b := fun v=>column ζ₀ s (α v)
    let F₁ := fun v=>firstMark (prior C) (r^2) D E (k (α v)) (b v)
      (direction ζ₀ (u s) s (α v)) (α v)
    let F₂ := fun v=>secondMark (prior C) (r^2) D E (radial C).symm.toContinuousLinearMap (k (α v)) (b v)
    let F := fun v=>∫⁻y,ENNReal.ofReal (‖F₁ v y‖^2+‖F₂ v y‖^2) ∂Q v
    let Δ := fun v=>V0808GainChronologicalDefectPaid.profile C H Λ ζ E D (r^2) k s (α v)
    let R := fun v=>ENNReal.ofReal (τ^2)*
      V0808GainChronologicalSelectedStatic.profile C H Λ ζ E D r hr k s (α v)
    let W := fun v=>∫⁻y,V0808GainChronologicalLengthB2.high C H E ζ u k τ s (α v) y ∂Q v
    let ε := (2:ℝ)^(-4*(C.L:ℝ))
    let G := fun v=>4*(I+Δ v)+2*R v+W v+ENNReal.ofReal ε
    let B := ENNReal.ofReal (C.q⁻¹^660)*(1+I+Data.excess Λ ν)
    (∀v∈Icc (10:ℝ) (endPoint C.L+2),F v≠⊤ ∧
      Δ v≠⊤ ∧ R v≠⊤ ∧ W v≠⊤) ∧
    (∫⁻v,F v ∂terminal C)≤2*B ∧ (∫⁻v,G v ∂terminal C)≤2*B := by
  obtain ⟨Amin,hTail⟩ := V0808GainChronologicalJointTerminal.actual
  refine ⟨Amin,?_⟩
  intro d C hA p hStar step Λ _ ν _ hKL I ζ E c hE hI hMat hX hSp hShift hDis r D
    hr hr₁ hD u k mk hk s hs hu H ζ₀ τ α Q b F₁ F₂ F Δ R W ε G B
  let K := Data.excess Λ ν
  have hK : K≠⊤ := ENNReal.ofReal_ne_top
  have hT : τ∈Icc (0:ℝ) (1/2) := V0808GainSquareBills.τ_mem C p.start.property p.row
  have hτ : τ^2≤1 := (pow_le_pow_left₀ hT.1 hT.2 2).trans (by norm_num)
  have hCert : V0808GainB2Pointwise.Certificate C (height C) E :=
    V0808GainAllRowB2Prices.certificate C p.start p.clock p.row E c hMat hX
  let J := fun v=>V0808GainChronologicalTrueJointPaid.profile C H Λ ζ E D (r^2) k s (α v)
  let A := ENNReal.ofReal (C.q⁻¹^595)
  let A₀ := ENNReal.ofReal (C.q⁻¹^590)
  have hJCap (v : ℝ) (hv : v∈Icc (10:ℝ) (endPoint C.L+2)) : J v≤A₀*(1+K) := by
    change V0808GainChronologicalTrueJointPaid.profile C H Λ ζ E D (r^2) k s (max 10 v)≤_
    rw [max_eq_right hv.1]
    exact hTail C hA p hStar step Λ ν hKL I ζ E c hE hI hMat k hk hs hv.1
      (hv.2.trans (by linarith only))
  have hΔ (v : ℝ) (hv : v∈Icc (10:ℝ) (endPoint C.L+2)) : Δ v≤A₀*(1+K) :=
    (V0808GainChronologicalUpperBills.defect C H Λ ζ E D (r^2) k s (α v)).trans (hJCap v hv)
  have hR (v : ℝ) (hv : v∈Icc (10:ℝ) (endPoint C.L+2)) :
      R v≤ENNReal.ofReal C.a*(ENNReal.ofReal (3*v)*K) := by
    change ENNReal.ofReal (τ^2)*V0808GainChronologicalSelectedStatic.profile C H Λ ζ E D r hr k s (max 10 v)≤_
    rw [max_eq_right hv.1]
    exact V0808GainChronologicalSelectedStatic.terminal C H Λ ν hKL ζ E hE.continuous hI.continuous
      D hr hr₁ k hk hs hv.1 hτ
  have hWfin (v : ℝ) (hv : v∈Icc (10:ℝ) (endPoint C.L+2)) : W v≠⊤ := by
    change (∫⁻y,V0808GainChronologicalLengthB2.high C H E ζ u k τ s (max 10 v) y
        ∂observed Λ ζ s (max 10 v) H E)≠⊤
    rw [max_eq_right hv.1]
    exact V0808GainChronologicalB2Finite.actual C H E hE hI hX hCert hShift p.start.property hτ
      p.clock Λ ν hKL ζ u k hk hs hv.1 hu
  have hq₀ : 0≤C.q⁻¹ := by linarith [V0808GainTailNumerics.two_le C]
  have hq₁ : 1≤C.q⁻¹ := by linarith [V0808GainTailNumerics.two_le C]
  have hA₀ : A₀≤A := ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hq₁ (by decide))
  have hF (v : ℝ) (hv : v∈Icc (10:ℝ) (endPoint C.L+2)) : F v≤3*(A*(1+K)) := by
    let L := (radial (h:=C.H-1) C).symm.toContinuousLinearMap
    let cW := cost E (testedVector C (u s)) (b v) (k (α v)) (α v)
    let cH := fun y=>ENNReal.ofReal (‖F₂ v y‖^2)
    have hV : 10≤α v := le_max_left _ _
    obtain ⟨hkS,hkP,_⟩ := hk (α v) hV
    obtain ⟨_,mH,_,_,_⟩ := V0808GainChronologicalFieldBorel.measured (prior C) (sq_pos_of_pos hr) D E hE hI
      (radial C).toContinuousLinearMap L (Fin.last (N C)) k mk
      (fun q hq=>⟨(hk q hq).1,(hk q hq).2.1⟩)
      (fun _ : Unit=>α v) measurable_const (fun _=>hV)
      (fun _=>VisitSparePhysical.precisionGain (α v)) measurable_const (fun _=>b v)
      (fun _=>direction ζ₀ (u s) s (α v)) (fun _=>measurable_const) (fun _=>measurable_const)
    have mJoint : Measurable (fun y : Unit×State d (M C.p (C.H-1))=>F₂ v y.2) := mH
    have mF₂ : Measurable (F₂ v) := measurable_unit_slice (F₂ v) mJoint
    have mcH : Measurable cH := (mF₂.norm.pow_const 2).ennreal_ofReal
    have hF₀ : F v≤9*((∫⁻y,cW y ∂Q v)+(∫⁻y,cH y ∂Q v)) := by
      rw [←lintegral_add_right _ mcH,←lintegral_const_mul' _ _ (by norm_num)]
      apply lintegral_mono
      intro y
      have hM := V0808GainChronologicalHighMarkCharge.point C ζ₀ (u s) hu hs hV (sq_pos_of_pos hr)
        (prior C) D E hE hI hX hD hSp hShift (k (α v)) hkS hkP y
      have hDisp := V0808GainChronologicalDirectRateRead.displacement_read C ζ₀ (u s) s hV (sq_pos_of_pos hr)
        D E hE hI hX hSp hShift hD (k (α v)) hkS hkP y
      dsimp only at hM hDisp
      rw [hDisp] at hM
      exact (ENNReal.ofReal_le_ofReal hM).trans_eq (by
        simp only [cW,cH,cost,F₂,b,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤9),ENNReal.ofReal_ofNat,
          ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)])
    have hWF : (∫⁻y,cW y ∂Q v)≤A₀*(1+K) := by
      change (∫⁻y,cost E (testedVector C (u s)) (column ζ₀ s (max 10 v)) (k (max 10 v)) (max 10 v) y
          ∂observed Λ ζ s (max 10 v) H E)≤_
      rw [max_eq_right hv.1]
      exact (V0808GainChronologicalDisplacementTail.actual C H E hE hI.continuous p.start.property
        p.clock Λ ν hKL ζ (testedVector C (u s)) hu hDis k hk hs hv.1 hv.2).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hq₁ (by decide))) (self_le_add_left _ _))
    have hHF : (∫⁻y,cH y ∂Q v)≤A₀*(1+K) := by
      refine le_trans ?_ (hJCap v hv)
      exact lintegral_mono (fun y=>ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (sq_nonneg _)))
    have h18 : 18*A₀≤3*A := by
      have h6 : (6:ℝ)≤C.q⁻¹^5 := (by norm_num : (6:ℝ)≤2^5).trans
        (pow_le_pow_left₀ (by norm_num) (V0808GainTailNumerics.two_le C) 5)
      have h6' : 6*A₀≤A := by
        change 6*ENNReal.ofReal (C.q⁻¹^590)≤ENNReal.ofReal (C.q⁻¹^595)
        rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤6)]
        exact ENNReal.ofReal_le_ofReal (show 6*C.q⁻¹^590≤C.q⁻¹^595 from
          (mul_le_mul_of_nonneg_right h6 (pow_nonneg hq₀ _)).trans_eq (by ring))
      exact (show 18*A₀=3*(6*A₀) by ring).le.trans (mul_le_mul' le_rfl h6')
    calc
      _≤9*(A₀*(1+K)+A₀*(1+K)) := hF₀.trans (mul_le_mul' le_rfl (add_le_add hWF hHF))
      _=(18*A₀)*(1+K) := by ring
      _≤3*(A*(1+K)) := (mul_le_mul' h18 le_rfl).trans_eq (mul_assoc _ _ _)
  have hG (v : ℝ) (hv : v∈Icc (10:ℝ) (endPoint C.L+2)) :
      G v≤4*(I+Δ v)+(2*ENNReal.ofReal C.a)*(ENNReal.ofReal (3*v)*K)+W v+1 := by
    have he : ε≤1 := by
      unfold ε
      have hL : (0:ℝ)≤C.L := by positivity
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have hM := (mul_le_mul' (show (2:ℝ≥0∞)≤2 from le_rfl) (hR v hv)).trans_eq (mul_assoc _ _ _).symm
    exact add_le_add (add_le_add (add_le_add le_rfl hM) le_rfl) (ENNReal.ofReal_le_one.mpr he)
  have hDom : ∀ᵐ v ∂terminal C,v∈Icc (10:ℝ) (endPoint C.L+2) :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun v hv=>
      ⟨by have hP := hv.1;unfold endPoint at hP;linarith [show (0:ℝ)≤C.L by positivity],hv.2⟩)
  have hW : (∫⁻v,W v ∂terminal C)≤2*(ENNReal.ofReal (C.q⁻¹^100*C.a)*K) :=
    V0808GainChronologicalLengthB2Tail.actual C p E c hMat hE hI hX hShift Λ ν hKL ζ u k hk hs hu
  refine ⟨?_, terminal_pair C F G Δ W I K (hDom.mono hF)
    (hDom.mono (fun v hv=>(hΔ v hv).trans (mul_le_mul' hA₀ le_rfl))) (hDom.mono hG) hW⟩
  intro v hv
  have h1K : 1+K≠⊤ := ENNReal.add_ne_top.mpr ⟨by norm_num,hK⟩
  have nonTop : A*(1+K)≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1K
  exact ⟨ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) nonTop) (hF v hv),
    ne_top_of_le_ne_top nonTop ((hΔ v hv).trans (mul_le_mul' hA₀ le_rfl)),
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK)) (hR v hv),
    hWfin v hv⟩

end
end ColdStartV13.V0808GainChronologicalTerminalUpper
#assert_standard_axioms ColdStartV13.V0808GainChronologicalTerminalUpper.actual
