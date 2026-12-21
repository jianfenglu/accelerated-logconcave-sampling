import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainNativePayReceiver
import ColdStartV13.V0808GainPrecisionWindows

/-! Paired original signed window using the native Borel payoff
representatives on their actual supports. -/
namespace ColdStartV13.V0808GainNativePairedWindow
open Set Filter MeasureTheory ProbabilityTheory Real
open GaussianSobolev (V)
open VisitGeneralSideFrame (Frame Regular)
open VisitGeneralGainClock (time)
open VisitGeneralMixedNormalize (price)
open VisitMatrixEntropyEndpoints (dimension)
open scoped ENNReal Gradient
noncomputable section
section Window
variable {Θ I K : Type*} [MeasurableSpace Θ] [Fintype I] [DecidableEq I]
  [Fintype K] [DecidableEq K]
local notation "X" => V I
local notation "Y" => X×X

/-- The exact raw data needed from a single physical high window.
The separate mark, position and curvature bills enter later; no
assertion about a mixed signed derivative is a field here. -/
structure Inputs (P : Measure Θ) [IsProbabilityMeasure P] (high : Kernel Θ Y)
    [IsMarkovKernel high] (rows : Θ→Frame I K) (pay : (Θ×ℝ)×Y→ℝ) (a v C L : ℝ) : Prop where
  highLaw : ∀x,high x=(rows x).μ
  regular : ∀ᵐ x ∂P,Regular (rows x) a v (1/8) (1/2)
  timeMeas : Measurable (fun w : Θ×ℝ=>time (rows w.1).gain v w.2)
  payMeas : Measurable pay
  payRead : ∀ᵐ x ∂P,∀p∈Icc a (a+1),∀y,pay ((x,p),y)=(rows x).pay v p y
  markInt : Integrable (fun w : Θ×Y=>‖(rows w.1).ψ w.2‖^2) (P ⊗ₘ high)
  posInt : Integrable (fun w : Θ×Y=>‖(rows w.1).pos v w.2‖^2) (P ⊗ₘ high)
  curvInt : Integrable (fun w : Θ×Y=>‖(rows w.1).weighted v w.2‖^2) (P ⊗ₘ high)
  fourthInt : Integrable (fun w : Θ×Y=>‖(rows w.1).pos v w.2-gradient (rows w.1).J w.2.1‖^4) (P ⊗ₘ high)
  fourth : (∫w : Θ×Y,‖(rows w.1).pos v w.2-gradient (rows w.1).J w.2.1‖^4 ∂P ⊗ₘ high)≤(2:ℝ)^(L*C)

def markEnergy (P : Measure Θ) (high : Kernel Θ Y) (rows : Θ→Frame I K) : ℝ :=
  ∫w : Θ×Y,‖(rows w.1).ψ w.2‖^2 ∂P ⊗ₘ high

def scoreEnergy (P : Measure Θ) (high : Kernel Θ Y) (rows : Θ→Frame I K) (v : ℝ) : ℝ :=
  ∫w : Θ×Y,‖(rows w.1).pos v w.2‖^2+‖(rows w.1).weighted v w.2‖^2 ∂P ⊗ₘ high

omit [DecidableEq I] [DecidableEq K] in
private theorem scoreEnergy_nonneg (P : Measure Θ) (high : Kernel Θ Y) (rows : Θ→Frame I K) (v : ℝ) :
    0≤scoreEnergy P high rows v :=
  integral_nonneg (fun _=>add_nonneg (sq_nonneg _) (sq_nonneg _))

omit [DecidableEq I] [DecidableEq K] in
private theorem markEnergy_nonneg (P : Measure Θ) (high : Kernel Θ Y) (rows : Θ→Frame I K) :
    0≤markEnergy P high rows :=
  integral_nonneg (fun _=>sq_nonneg _)

/-- Keep the signed N-average inside the absolute value, on the same
physical upper window for both terms. The two occurrences of the
terminal slack are absorbed by `√2`, not by widening the measure or
using a conditional fourth cap. -/
theorem paired {K₂ : Type*} [Fintype K₂] [DecidableEq K₂]
    (P : Measure Θ) [IsProbabilityMeasure P] (high : Kernel Θ Y) [IsMarkovKernel high]
    (D₁ : Θ→Frame I K) (D₂ : Θ→Frame I K₂)
    {a v C L : ℝ} (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (hC : 0≤C) (hL : 1≤L) (hd : 0<dimension I) (hdl : log (dimension I)≤L) (hi : v≤100*L+13)
    (pay₁ pay₂ : (Θ×ℝ)×Y→ℝ)
    (i₁ : Inputs P high D₁ pay₁ a v C L) (i₂ : Inputs P high D₂ pay₂ a v C L)
    (Q b : ℝ→ℝ) (mb : Measurable b) {bMax c : ℝ} (hbMax : 0≤bMax) (hc : 0≤c)
    (hb : ∀p∈Icc a (a+1),0≤b p ∧ b p≤bMax)
    (hQ : ∀ᵐ p ∂((volume : Measure ℝ).restrict (Icc a (a+1))),
      Q p=b p*((∫ x,(D₁ x).E v p ∂P)+c*(∫ x,(D₂ x).E v p ∂P))) :
    let ε := (2:ℝ)^(-4*L)
    let A := markEnergy P high D₁+markEnergy P high D₂
    let B := scoreEnergy P high D₁ v+scoreEnergy P high D₂ v
    IntegrableOn Q (Icc a (a+1)) ∧
      (∫p in Icc a (a+1),|Q p|) ≤
        (bMax*max 1 c*(4*price C L (1/8) (1/2))*√(2:ℝ))*√A*√(B+ε) := by
  intro ε A B
  let μ := (volume : Measure ℝ).restrict (Icc a (a+1))
  let F₁ := markEnergy P high D₁
  let F₂ := markEnergy P high D₂
  let G₁ := scoreEnergy P high D₁ v
  let G₂ := scoreEnergy P high D₂ v
  let S₁ := fun p=>∫x,(D₁ x).E v p ∂P
  let S₂ := fun p=>∫x,(D₂ x).E v p ∂P
  let D := 4*price C L (1/8) (1/2)
  obtain ⟨_,iS₁,hS₁⟩ := V0808GainNativePayReceiver.actual P D₁ high i₁.highLaw
    ha hv hC hL hd hdl hi i₁.regular pay₁ i₁.payMeas i₁.payRead i₁.timeMeas i₁.markInt i₁.posInt i₁.curvInt i₁.fourthInt i₁.fourth
  obtain ⟨_,iS₂,hS₂⟩ := V0808GainNativePayReceiver.actual P D₂ high i₂.highLaw
    ha hv hC hL hd hdl hi i₂.regular pay₂ i₂.payMeas i₂.payRead i₂.timeMeas i₂.markInt i₂.posInt i₂.curvInt i₂.fourthInt i₂.fourth
  change Integrable S₁ μ at iS₁
  change Integrable S₂ μ at iS₂
  change (∫p,|S₁ p| ∂μ)≤D*√F₁*√(G₁+ε) at hS₁
  change (∫p,|S₂ p| ∂μ)≤D*√F₂*√(G₂+ε) at hS₂
  have aeWin : ∀ᵐ p ∂μ,p∈Icc a (a+1) := ae_restrict_mem measurableSet_Icc
  let M := bMax*max 1 c
  have hM : 0≤M := mul_nonneg hbMax (zero_le_one.trans (le_max_left _ _))
  have hDom : ∀ᵐ p ∂μ,‖Q p‖≤M*(|S₁ p|+|S₂ p|) := by
    filter_upwards [aeWin,hQ] with p hp he
    rw [Real.norm_eq_abs,he,abs_mul,abs_of_nonneg (hb p hp).1]
    have hsum : |S₁ p+c*S₂ p|≤max 1 c*(|S₁ p|+|S₂ p|) := by
      calc
        _≤|S₁ p|+|c*S₂ p| := abs_add_le _ _
        _≤_ := by
          rw [abs_mul,abs_of_nonneg hc,mul_add]
          exact add_le_add (le_mul_of_one_le_left (abs_nonneg _) (le_max_left _ _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    exact (mul_le_mul_of_nonneg_left hsum (hb p hp).1).trans (by
      rw [←mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (add_nonneg (abs_nonneg _) (abs_nonneg _))
      exact mul_le_mul_of_nonneg_right (hb p hp).2 (zero_le_one.trans (le_max_left _ _)))
  have hQeq : Q =ᵐ[μ] (fun p=>b p*(S₁ p+c*S₂ p)) := hQ
  have mRep : AEStronglyMeasurable (fun p=>b p*(S₁ p+c*S₂ p)) μ :=
    mb.aestronglyMeasurable.mul
      (iS₁.aestronglyMeasurable.add (iS₂.const_mul c).aestronglyMeasurable)
  have hMeas : AEStronglyMeasurable Q μ := mRep.congr hQeq.symm
  have iMajor : Integrable (fun p=>M*(|S₁ p|+|S₂ p|)) μ := (iS₁.abs.add iS₂.abs).const_mul M
  have iQ : Integrable Q μ := iMajor.mono' hMeas hDom
  refine ⟨iQ,?_⟩
  have hPrice : (∫p,|Q p| ∂μ)≤M*((∫p,|S₁ p| ∂μ)+(∫p,|S₂ p| ∂μ)) := by
    have hd : (fun p=>|Q p|) ≤ᵐ[μ] fun p=>M*(|S₁ p|+|S₂ p|) := by
      filter_upwards [hDom] with p hp
      simpa only [Real.norm_eq_abs] using hp
    have hh := integral_mono_ae iQ.abs iMajor hd
    rw [integral_const_mul,integral_add iS₁.abs iS₂.abs] at hh
    exact hh
  have hε : 0≤ε := by dsimp [ε]; positivity
  have hf₁ : 0≤F₁ := markEnergy_nonneg P high D₁
  have hf₂ : 0≤F₂ := markEnergy_nonneg P high D₂
  have hg₁ : 0≤G₁ := scoreEnergy_nonneg P high D₁ v
  have hg₂ : 0≤G₂ := scoreEnergy_nonneg P high D₂ v
  have hD : 0≤D := by
    unfold D price VisitGeneralMixedNormalize.priceCore VisitGeneralSelectedBudget.cap
    have hL₀ : 0≤L := by linarith
    positivity
  have hs := V0808GainPrecisionWindows.combine_sqrt hf₁ (add_nonneg hg₁ hε) hf₂ (add_nonneg hg₂ hε)
  have hA : F₁+F₂=A := rfl
  have hB : G₁+G₂=B := rfl
  have hT : (G₁+ε)+(G₂+ε)≤2*(B+ε) := by rw [←hB];linarith
  calc
    _ ≤ M*((∫p,|S₁ p| ∂μ)+(∫p,|S₂ p| ∂μ)) := hPrice
    _ ≤ M*(D*√F₁*√(G₁+ε)+D*√F₂*√(G₂+ε)) :=
      mul_le_mul_of_nonneg_left (add_le_add hS₁ hS₂) hM
    _ = (M*D)*(√F₁*√(G₁+ε)+√F₂*√(G₂+ε)) := by ring
    _ ≤ (M*D)*(√A*√(2*(B+ε))) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hM hD)
      apply hs.trans
      rw [hA]
      exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt hT) (sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul (by norm_num : 0≤(2:ℝ))]; ring

end Window
end
end ColdStartV13.V0808GainNativePairedWindow
#assert_standard_axioms ColdStartV13.V0808GainNativePairedWindow.paired
#print axioms ColdStartV13.V0808GainNativePairedWindow.paired
