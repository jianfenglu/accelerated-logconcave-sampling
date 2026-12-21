import ColdStartV13.VisitTerminalAllMarkPolynomial
import ColdStartV13.VisitTerminalRoughLagCard
import ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress

namespace ColdStartV13.VisitTerminalAllMarkShifted
open Set Finset MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.VisitTerminalNativeTail (Choice gaussianAll gaussianInitialScore gaussianInitialDelta gaussianLocal phaseEnergy phaseCap Kex)
open scoped ENNReal ProbabilityTheory
noncomputable section
set_option maxHeartbeats 850000

/-- Put the fixed absolute threshold ahead of the dependent label type.
The root-only and each actual physical row use the same original
Gaussian source conditional and the checked p⋆+6 native bill. -/
theorem uniform :
    ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d), Amin≤C.A →
      ∀ {ι : Type} [Fintype ι] (u : C.ClockChoice) (Λ : Measure (Space d×Space d))
        [IsProbabilityMeasure Λ] (ν : Measure (Space d)) [IsProbabilityMeasure ν]
        (_hKL : klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤)
        (ζ : Reduction C.p C.H) (rows : ι→Choice C) {s t p : ℝ},
      (Fintype.card ι:ℝ)≤(C.q⁻¹)^2 →
      s∈Icc (0:ℝ) (1/16) → t∈Icc (0:ℝ) (1/2) → 10≤p → p≤endPoint C.L+6 →
      phaseEnergy C t u Λ ζ rows s p≤ENNReal.ofReal ((C.q⁻¹)^567)*(1+Kex Λ ν) := by
  obtain ⟨AE,hE⟩ := VisitTerminalAllGaussianOrigins.selected (ι:=Empty)
  obtain ⟨AU,hU⟩ := VisitTerminalAllGaussianOrigins.selected (ι:=Unit)
  refine ⟨max AE AU,?_⟩
  intro d C hA ι _ u Λ _ ν _ hKL ζ rows s t p hn hs ht hp hpMax
  have hre : gaussianInitialScore C t Λ+gaussianInitialDelta C t Λ≤2 := by
    have h := hE C ((le_max_left AE AU).trans hA) u Λ ζ
      (fun e : Empty=>Empty.elim e) s ht hp
    simpa [gaussianAll] using h
  let E := fun j : ι=>gaussianLocal C u Λ (rows j) ζ s p .lag+
    gaussianLocal C u Λ (rows j) ζ s p .vel+gaussianLocal C u Λ (rows j) ζ s p .residual
  have hrow (j : ι) : E j≤5 := by
    have h := hU C ((le_max_right AE AU).trans hA) u Λ ζ (fun _ : Unit=>rows j) s ht hp
    have hj : gaussianInitialScore C t Λ+gaussianInitialDelta C t Λ+E j≤5 := by
      have h' : gaussianInitialScore C t Λ+gaussianInitialDelta C t Λ+E j≤(2:ℝ≥0∞)+3 := by
        simpa [gaussianAll,E] using h
      exact h'.trans_eq (by norm_num)
    exact (le_add_of_nonneg_left (show 0≤gaussianInitialScore C t Λ+gaussianInitialDelta C t Λ from bot_le)).trans hj
  have hGauss : gaussianAll C t u Λ ζ rows s p≤2+5*(Fintype.card ι:ℝ≥0∞) := by
    change gaussianInitialScore C t Λ+gaussianInitialDelta C t Λ+∑ j,E j≤_
    calc
      _≤2+∑ _j : ι,(5:ℝ≥0∞) := add_le_add hre (Finset.sum_le_sum fun j _=>hrow j)
      _=_ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]
  let b:=C.q⁻¹
  let B:=fun k:ℕ=>ENNReal.ofReal (b^k)
  have hb : 2≤b := VisitTerminalRoughLagPolynomial.qInv_ge_two C
  have hb0 : 0≤b := by linarith
  have hb1 : 1≤b := by linarith
  have mono : Monotone B := fun _ _ h=>ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hb1 h)
  have mulB (i j:ℕ) : B i*B j=B (i+j) := by
    unfold B
    rw [←ENNReal.ofReal_mul (pow_nonneg hb0 _),←pow_add]
  have q2 : (2:ℝ)≤b^2 :=
    (by norm_num : (2:ℝ)≤2^2).trans (pow_le_pow_left₀ (by norm_num) hb 2)
  have q6 : (6:ℝ)≤b^3 :=
    (by norm_num : (6:ℝ)≤2^3).trans (pow_le_pow_left₀ (by norm_num) hb 3)
  have hG : (2:ℝ≥0∞)+5*(Fintype.card ι:ℝ≥0∞)≤B 5 := by
    have hk : 2+5*(Fintype.card ι:ℝ)≤b^5 := by
      calc
        _≤6*b^2 := by linarith only [hn,q2]
        _≤b^3*b^2 := mul_le_mul_of_nonneg_right q6 (sq_nonneg b)
        _=b^5 := by rw [←pow_add]
    rw [show (2:ℝ≥0∞)=ENNReal.ofReal (2:ℝ) by norm_num,
      show (5:ℝ≥0∞)=ENNReal.ofReal (5:ℝ) by norm_num,←ENNReal.ofReal_natCast,
      ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤5),
      ←ENNReal.ofReal_add (by norm_num : (0:ℝ)≤2) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hk
  have h2 : (2:ℝ≥0∞)≤B 1 := by
    simpa only [B,pow_one,ENNReal.ofReal_ofNat] using (ENNReal.ofReal_le_ofReal hb)
  have h4 : (4:ℝ≥0∞)≤B 2 := by
    have h : (4:ℝ)≤b^2 := (by norm_num : (4:ℝ)≤2^2).trans
      (pow_le_pow_left₀ (by norm_num) hb 2)
    simpa only [B,ENNReal.ofReal_ofNat] using (ENNReal.ofReal_le_ofReal h)
  have hQ : phaseCap C (Fintype.card ι)≤B 565 := VisitTerminalAllMarkPolynomial.quantitative C _ hn
  let K:=Kex Λ ν
  refine (VisitTerminalNativeTail.native C ht u Λ ν hKL ζ rows hs hp hpMax).trans ?_
  change 2*gaussianAll C t u Λ ζ rows s p+4*phaseCap C (Fintype.card ι)*K≤B 567*(1+K)
  calc
    _≤B 1*B 5+B 2*B 565*K := add_le_add (mul_le_mul' h2 (hGauss.trans hG))
      (mul_le_mul' (mul_le_mul' h4 hQ) le_rfl)
    _=B 6+B 567*K := by rw [mulB,mulB]
    _≤B 567+B 567*K := add_le_add (mono (by decide)) le_rfl
    _=_ := by rw [mul_add,mul_one]

/-- The +2 source-window trigger for the actual full visited labels.
The radius-weighted observed-chart inequality is a separate consumer. -/
theorem actual :
    ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d), Amin≤C.A →
      ∀ (u : C.ClockChoice) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
        (ν : Measure (Space d)) [IsProbabilityMeasure ν]
        (_hKL : klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤)
        (ζ : Reduction C.p C.H) {s t : ℝ},
      s∈Icc (0:ℝ) (1/16) → t∈Icc (0:ℝ) (1/2) →
      let h:=C.H-1
      let H : C.H=h+1 := by
        have hK:=C.k16
        dsimp [h,Data.H]
        omega
      let A := fun w : N C.p h=> (⟨root C w,branch C H w,false⟩ : Choice C)
      let B := ENNReal.ofReal ((C.q⁻¹)^567)*(1+Kex Λ ν)
      ∀ {p : ℝ},p∈Icc (10:ℝ) (endPoint C.L+4) →
        phaseEnergy C t u Λ ζ A s p≤B ∧ phaseEnergy C t u Λ ζ A s (p+2)≤B := by
  obtain ⟨Amin,hAmin⟩ := uniform
  refine ⟨Amin,?_⟩
  intro d C hA u Λ _ ν _ hKL ζ s t hs ht h H A B p hp
  have hc : (Fintype.card (N C.p h):ℝ)≤Fintype.card (Option (N C.p h)) := by
    exact_mod_cast Fintype.card_le_of_injective (Option.some : N C.p h→Option (N C.p h))
      (fun _ _ H=>Option.some.inj H)
  have hn := hc.trans (VisitTerminalRoughLagCard.actual C).2.1
  exact ⟨hAmin C hA u Λ ν hKL ζ A hn hs ht hp.1 (by linarith only [hp.2]),
    hAmin C hA u Λ ν hKL ζ A hn hs ht (by linarith only [hp.1]) (by linarith only [hp.2])⟩

end
end ColdStartV13.VisitTerminalAllMarkShifted
#print axioms ColdStartV13.VisitTerminalAllMarkShifted.uniform
#print axioms ColdStartV13.VisitTerminalAllMarkShifted.actual
