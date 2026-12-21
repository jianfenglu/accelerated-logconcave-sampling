import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalFreshBudget
import ColdStartV13.VisitDerivativePriceAssembly
import ColdStartV13.VisitActualCurvePositive
import ColdStartV13.V0808OldBracketMeasurable
import ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw
import ColdStartV13.VisitActualNativeMomentumEnergy

/-! Cauchy–Schwarz on the actual fixed precision observation followed by
the original bracket, with the native support and dyadic coefficient.
No exchange of signed integrals is needed. -/
namespace ColdStartV13.V0808GainChronologicalBracketCS
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

private theorem real_energy {Y : Type*} [MeasurableSpace Y] (Γ : Measure Y) (F : Y→X)
    (hF : Measurable F) {B : ℝ} (hB : 0≤B)
    (hCost : (∫⁻ y,ENNReal.ofReal (‖F y‖^2) ∂Γ)≤ENNReal.ofReal B) :
    MemLp (fun y=>‖F y‖) 2 Γ ∧ (∫ y,‖F y‖^2 ∂Γ)≤B := by
  have hFin : (∫⁻ y,ENNReal.ofReal (‖F y‖^2) ∂Γ)<⊤ := hCost.trans_lt ENNReal.ofReal_lt_top
  have hInt : Integrable (fun y=>‖F y‖^2) Γ :=
    ⟨hF.norm.aestronglyMeasurable.pow 2,(hasFiniteIntegral_iff_ofReal
      (ae_of_all _ (fun _=>sq_nonneg _))).mpr hFin⟩
  have hMem : MemLp F 2 Γ := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).2 hInt
  have hEq := ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ (fun _=>sq_nonneg _))
  rw [←hEq] at hCost
  exact ⟨hMem.norm,(ENNReal.ofReal_le_ofReal_iff hB).mp hCost⟩

theorem precision_cap (C : Data d) :
    (∀ᵐ p ∂bracketMeasure C.L,3*max 10 p≤C.q⁻¹^12) := by
  filter_upwards [VisitActualCurvePositive.bracket_support C.L] with p hp
  have hx := V0808GainTailNumerics.two_le C
  have hx1 : (1:ℝ)≤C.q⁻¹ := by linarith
  have hx0 : (0:ℝ)≤C.q⁻¹ := by linarith
  have hL := V0808GainTailNumerics.bits C
  have hP : 3*p≤330*C.q⁻¹^3 := by
    unfold endPoint at hp
    nlinarith only [hp.2,hL,le_self_pow₀ hx1 (by decide : (3:ℕ)≠0),hx]
  have h330 : (330:ℝ)≤C.q⁻¹^9 :=
    (by norm_num : (330:ℝ)≤2^9).trans (pow_le_pow_left₀ (by norm_num) hx 9)
  rw [max_eq_right hp.1.le]
  exact hP.trans ((mul_le_mul_of_nonneg_right h330 (pow_nonneg hx0 3)).trans_eq (by rw [←pow_add]))

/-- Only the fixed-observation fresh fee and genuine phase momentum
second moment enter. The result concerns the original signed bracket,
not the average of replacement Gaussian position integrals. -/
theorem actual (C : Data d) (H : C.H=h+1)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) (s : ℝ)
    (E : State d (M C.p h)≃State d (M C.p h))
    (k : ℝ→Joint X→ℝ) (F : ℝ→State d (M C.p h)→X)
    (mF : ∀ p,Measurable (F p))
    {I K M : ℝ} (hI : 0≤I) (hK : 0≤K) (hM : 0≤M) :
    let ε := Precision.ε₀ C.A C.k
    let T := M+I+Precision.ξ C.A C.k C.κ*K+ε^2
    let b := fun p : ℝ=>column (H ▸ ζ : Reduction C.p (h+1)) s p
    let Γ := fun p : ℝ=>observed Λ ζ s p H E
    let Z := fun p : ℝ=>observedMark (k p) p (b p) E
    let P := fun p : ℝ=>∫ y,⟪F (max 10 p) y,Z (max 10 p) y⟫_ℝ ∂(Γ (max 10 p))
    (∀ p,10≤p→Measurable (Z p)) →
    (∀ p,10≤p→(∫⁻ y,ENNReal.ofReal (‖F p y‖^2) ∂Γ p)≤ENNReal.ofReal (4*ε^4)) →
    (∀ p,10≤p→(∫⁻ y,ENNReal.ofReal (‖Z p y‖^2) ∂Γ p)≤ENNReal.ofReal ((3*p)*K)) →
    AEStronglyMeasurable P (bracketMeasure C.L) →
      Integrable P (bracketMeasure C.L) ∧
      |∫ p,P p ∂bracketMeasure C.L|≤C.a*T := by
  intro ε T b Γ Z P mZ hF hZ mP
  have hξ := V0808GainChronologicalFreshBudget.xi_floor C
  have hε : 0≤ε := (Precision.ε₀_pos (by have := C.k16; omega)).le
  have ha : 0≤C.a := C.pars.1.le
  have hT : 0≤T := by
    dsimp [T]
    positivity [hε.trans hξ,hM,hI,hK]
  let : IsProbabilityMeasure (bracketMeasure C.L) :=
    V0808OldBracketL1.bracket_probability (by exact_mod_cast C.pars.2.2)
  have hDom : ∀ᵐ p ∂bracketMeasure C.L,|P p|≤C.a*T := by
    filter_upwards [precision_cap C] with p hp
    let q := max 10 p
    have hq : 10≤q := le_max_left _ _
    obtain ⟨hA,hA'⟩ := real_energy (Γ q) (F q) (mF q) (by positivity) (hF q hq)
    obtain ⟨hB,hB'⟩ := real_energy (Γ q) (Z q) (mZ q hq)
      (mul_nonneg (by linarith) hK) (hZ q hq)
    let φ := fun y=>⟪F q y,Z q y⟫_ℝ
    have hInner : Measurable (fun z : X×X=>⟪z.1,z.2⟫_ℝ) := continuous_inner.measurable
    have hm : Measurable φ := hInner.comp ((mF q).prodMk (mZ q hq))
    obtain ⟨_,hPaid⟩ := VisitDerivativePriceAssembly.dominate (Γ q) φ
      (fun y=>‖F q y‖) (fun y=>‖Z q y‖) hm.aestronglyMeasurable hA hB
      (ae_of_all _ (fun _=>norm_nonneg _)) (ae_of_all _ (fun _=>norm_nonneg _))
      (ae_of_all _ (fun y=>abs_real_inner_le_norm (F q y) (Z q y)))
    have hP : 0≤C.q⁻¹^12 := by positivity [C.frame.q_pos]
    have hsE := V0808GainChronologicalFreshBudget.epsilon_scale C (by decide : (14:ℕ)≤1000)
    have hTwo := V0808GainTailNumerics.two_le C
    have hFour : (4:ℝ)≤C.q⁻¹^2 :=
      (by norm_num : (4:ℝ)=2^2).le.trans
        (pow_le_pow_left₀ (by norm_num) hTwo 2)
    have hScale : (4*C.q⁻¹^12)*ε≤C.a^2 := by
      calc
        _ ≤ (C.q⁻¹^2*C.q⁻¹^12)*ε :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFour hP) hε
        _ = C.q⁻¹^14*ε := by rw [←pow_add]
        _ ≤ _ := hsE
    have hBudget := V0808GainChronologicalFreshBudget.finish_four hε hξ ha hM hI hK hP
      (integral_nonneg (fun _=>sq_nonneg _)) (integral_nonneg (fun _=>sq_nonneg _))
      hA' (hB'.trans (mul_le_mul_of_nonneg_right hp hK))
      hScale
    change |∫ y,φ y ∂Γ q|≤C.a*T
    have hAbs : |∫ y,φ y ∂Γ q|≤∫ y,|φ y| ∂Γ q := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ:=Γ q) φ)
    exact hAbs.trans (hPaid.trans hBudget)
  have hInt : Integrable P (bracketMeasure C.L) := (integrable_const (C.a*T)).mono' mP
    (by simpa only [Real.norm_eq_abs] using hDom)
  refine ⟨hInt,?_⟩
  calc
    _≤∫ p,|P p| ∂bracketMeasure C.L := by simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ:=bracketMeasure C.L) P)
    _≤∫ _ : ℝ,C.a*T ∂bracketMeasure C.L := integral_mono_ae hInt.abs (integrable_const _) hDom
    _=_ := by simp

end
end ColdStartV13.V0808GainChronologicalBracketCS
#assert_standard_axioms ColdStartV13.V0808GainChronologicalBracketCS.actual
#print axioms ColdStartV13.V0808GainChronologicalBracketCS.actual
