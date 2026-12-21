import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalAngle
import ColdStartV13.V0808GainChronologicalCurvature
import ColdStartV13.V0808GainOmegaAverage

/-! The chronological path consumer on its original Kpath, uniform
gain reductions, survival measure and sampled law. The signed and
fresh endpoint inputs remain separate from the angular allowance. -/
namespace ColdStartV13.V0808GainChronologicalReceiver
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0808GainMaximumReadback (Path t₀ Kpath)
open ColdStartV13.V0808GainChronologicalAngle (coefficient cutoff_angle)
open ColdStartV13.V0808GainChronologicalCurvature
  (scalePath time_scalePath omega_bound av_bound finite_curvature)
open ColdStartV13.VisitLengthEnds (cutoffConstant)
open ColdStartV13.VisitLengthDensity (law hi)
open ColdStartV13.VisitLengthOmega (omega)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure survivalMeasure_mass_le_one)
open ColdStartV13.V0808GainAvTail (bill)
open scoped Interval ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def angleLaw : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)

instance : IsProbabilityMeasure angleLaw :=
  ⟨by rw [angleLaw,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,ENNReal.ofReal_one]⟩

def angleProfile (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (r : Path C) (θ : ℝ) : ℝ :=
  ∫s,Kpath C Λ (scalePath C r θ) s ∂law d step

def angleMean (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (r : Path C) : ℝ :=
  coefficient C r*(∫θ,angleProfile C step Λ r θ ∂angleLaw)

def tailPrice (C : Data d) : ℝ := (V0808GainTailNumerics.coeff C).toReal*C.a

private theorem abs_scale {τ δ u : ℝ} (hτ : 0<τ) (hu : 0≤u) :
    |τ*(δ*u)|=(|δ|/τ)*(τ^2*u) := by
  rw [abs_mul,abs_mul,abs_of_nonneg hτ.le,abs_of_nonneg hu,div_eq_mul_inv]
  calc
    _=(τ * τ⁻¹) * (τ * |δ| * u) := by rw [mul_inv_cancel₀ hτ.ne',one_mul]; ring
    _=_ := by ring

/-- The original leading angular Ω and Av contributions genuinely
cost q²M, plus the a-sized extreme-length tail. -/
theorem angle_paid (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (Ipos : ℝ≥0∞) (hI : Ipos≠⊤) (r : Path C)
    (hKθ : Integrable (angleProfile C step Λ r) angleLaw) :
    let τ := t₀ C r
    let M := (C.maximum step Λ).toReal
    let T := (bill C step Λ ν Ipos).toReal
    |τ*angleMean C step Λ r|+|τ*coefficient C r*omega d step (Kpath C Λ r)|≤
      C.q^2*M+tailPrice C*T := by
  intro τ M T
  let δ := coefficient C r
  let k := Kpath C Λ r
  let f := angleProfile C step Λ r
  have hM : 0≤M := ENNReal.toReal_nonneg
  have hT : 0≤T := ENNReal.toReal_nonneg
  have hTail : 0≤tailPrice C*T := mul_nonneg
    (mul_nonneg ENNReal.toReal_nonneg C.pars.1.le) hT
  by_cases hr : r.row=none
  · have hz : coefficient C r=0 := by simp only [coefficient,hr]
    simpa only [angleMean,hz,zero_mul,mul_zero,abs_zero,add_zero] using
      add_nonneg (mul_nonneg (sq_nonneg C.q) hM) hTail
  have hFloor : 1/(2*(C.n:ℝ))≤τ := V0808GainChronologicalAngle.time_floor C r hr
  have hn : 0<(C.n:ℝ) := by
    have hk : 0<C.k := by have := C.k16; omega
    unfold Data.n Precision.n Precision.M₀
    positivity
  have hτ : 0<τ := (by positivity : 0<1/(2*(C.n:ℝ))).trans_le hFloor
  have hNonneg (z : ℝ) : 0≤f z :=
    integral_nonneg (fun _=>ENNReal.toReal_nonneg)
  have hθ : ∀z,τ^2*f z≤cutoffConstant C.L*M+tailPrice C*T := by
    intro z
    have he := av_bound C step Λ ν hKL Ipos hI (scalePath C r z)
    rw [time_scalePath] at he
    exact he
  have hAvg : τ^2*(∫z,f z ∂angleLaw)≤cutoffConstant C.L*M+tailPrice C*T := by
    have h := integral_mono (hKθ.const_mul (τ^2))
      (integrable_const (cutoffConstant C.L*M+tailPrice C*T)) hθ
    rw [integral_const_mul,integral_const,probReal_univ,one_smul] at h
    exact h
  have hΩ : τ^2*omega d step k≤M := omega_bound C step Λ ν hKL r
  have hΩ₀ : 0≤omega d step k := by
    rw [V0808GainOmegaAverage.exact_omega]
    exact integral_nonneg (fun _=>ENNReal.toReal_nonneg)
  let x := |δ|/τ
  have hx₀ : 0≤x := div_nonneg (abs_nonneg _) hτ.le
  have hC₀ : 0≤cutoffConstant (C.L:ℝ) := by unfold cutoffConstant; positivity
  have hx : (cutoffConstant C.L+1)*x≤C.q^2 := by
    dsimp only [x]
    rw [←mul_div_assoc]
    exact (div_le_iff₀ hτ).2 (cutoff_angle C r hr)
  have hq₁ : C.q≤1 := by
    have hi := (by norm_num : (1:ℝ)≤2).trans (V0808GainTailNumerics.two_le C)
    have hv := (inv_le_inv₀ (show 0<C.q⁻¹ from inv_pos.mpr C.frame.q_pos) zero_lt_one).2 hi
    simpa only [inv_inv,inv_one] using hv
  have hx₁ : x≤1 := calc
    _ ≤ (cutoffConstant C.L+1)*x :=
      (one_mul x).symm.le.trans (mul_le_mul_of_nonneg_right (by linarith only [hC₀]) hx₀)
    _ ≤ C.q^2 := hx
    _ ≤ 1 := pow_le_one₀ C.frame.q_pos.le hq₁
  change |τ*(δ*(∫z,f z ∂angleLaw))|+|τ*δ*omega d step k|≤_
  rw [abs_scale hτ (integral_nonneg hNonneg),mul_assoc τ δ,abs_scale hτ hΩ₀]
  change x*(τ^2*(∫z,f z ∂angleLaw))+x*(τ^2*omega d step k)≤_
  calc
    _ ≤ x*(cutoffConstant C.L*M+tailPrice C*T)+x*M :=
      add_le_add (mul_le_mul_of_nonneg_left hAvg hx₀) (mul_le_mul_of_nonneg_left hΩ hx₀)
    _ = ((cutoffConstant C.L+1)*x)*M+x*(tailPrice C*T) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hx hM) (mul_le_of_le_one_left hTail hx₁)

/-- Literal hGain row on the native pairings, after the two signed
error payments and the actual fresh endpoint are supplied. The angular
allowance and exact maximum readback are derived here, not hypotheses. -/
theorem row (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (Ipos : ℝ≥0∞) (hI : Ipos≠⊤) (r : Path C) (C₀ η : ℝ)
    (pairing anchor E : ℝ→ℝ) (gainError fresh : ℝ)
    (hKθ : Integrable (angleProfile C step Λ r) angleLaw)
    (hE : Measurable E) (hEI : Integrable E (survivalMeasure d step))
    (hC : Integrable pairing (law d step)) (hF : Integrable anchor (law d step)) :
    let τ := t₀ C r
    let δ := coefficient C r
    let T := (bill C step Λ ν Ipos).toReal
    let K := Kpath C Λ r
    ContinuousOn pairing (Icc (0:ℝ) hi) →
    (∀s∈Ioo (0:ℝ) hi,HasDerivAt pairing ((τ+δ)*K s+E s) s) →
    (∀ᵐ s ∂law d step,IntervalIntegrable (fun u=>(τ+δ)*K u+E u) volume 0 s) →
    (∫s,pairing s-anchor s ∂law d step)=angleMean C step Λ r+gainError+fresh →
    |τ*gainError|+|τ*fresh|+|τ*omega d step E|+|τ*(pairing 0-C₀)|≤η*T →
    |τ^2*omega d step K-τ*(∫s,anchor s-C₀ ∂law d step)|≤
      C.q^2*sSup (range (fun j : Path C=>(t₀ C j)^2*omega d step (Kpath C Λ j)))+
        (η+tailPrice C)*T := by
  intro τ δ T K hCont hD hLoc hAv hPaid
  let : IsFiniteMeasure (survivalMeasure d step) :=
    ⟨(survivalMeasure_mass_le_one d step).trans_lt (by norm_num)⟩
  obtain ⟨hKm,hKi⟩ := finite_curvature C Λ ν hKL r (survivalMeasure d step)
  have hΩ := V0808GainOmegaAverage.split d step pairing K E (τ+δ) hKm hE hKi hEI hC hCont hD hLoc
  have hAngle := angle_paid C step Λ ν hKL Ipos hI r hKθ
  have hM := (V0808GainMaximumReadback.actual C step Λ
    (V0808GainTableMaximumFinite.fin C step Λ ν hKL)).2.2
  rw [hM,integral_sub hF (integrable_const _),integral_const,probReal_univ,one_smul]
  rw [integral_sub hC hF] at hAv
  have hEq : τ^2*omega d step K-τ*((∫s,anchor s ∂law d step)-C₀)=
      (τ*angleMean C step Λ r-τ*δ*omega d step K)+
        (((τ*gainError+τ*fresh)-τ*omega d step E)-τ*(pairing 0-C₀)) := by
    have h := congrArg (fun z : ℝ=>τ*z) hΩ
    have h' := congrArg (fun z : ℝ=>τ*z) hAv
    linear_combination h+h'
  rw [hEq]
  have hErr :
      |((τ*gainError+τ*fresh)-τ*omega d step E)-τ*(pairing 0-C₀)| ≤ η*T := by
    calc
      _ ≤ |(τ*gainError+τ*fresh)-τ*omega d step E|+|τ*(pairing 0-C₀)| := abs_sub _ _
      _ ≤ (|τ*gainError+τ*fresh|+|τ*omega d step E|)+|τ*(pairing 0-C₀)| :=
        add_le_add (abs_sub _ _) le_rfl
      _ ≤ (|τ*gainError|+|τ*fresh|+|τ*omega d step E|)+|τ*(pairing 0-C₀)| :=
        add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ ≤ _ := hPaid
  exact ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans hAngle) hErr)).trans_eq (by ring)

#assert_standard_axioms ColdStartV13.V0808GainChronologicalReceiver.angle_paid
#assert_standard_axioms ColdStartV13.V0808GainChronologicalReceiver.row
end
end ColdStartV13.V0808GainChronologicalReceiver
