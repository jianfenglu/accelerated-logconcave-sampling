import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainMaximumReadback
import ColdStartV13.V0808GainAvTail
import ColdStartV13.V0808GainTableMaximumFinite
import ColdStartV13.V0808GainUniformPhysicalTangent

/-! The original chronological curvature budget exposes a sharper
sampled Av bound than the generic gain square bill: keep the term
cutoff * M separate from the exponentially small length tail. -/
namespace ColdStartV13.V0808GainChronologicalCurvature
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0808GainMaximumReadback (Path t₀ rowZ Kpath charge flatten row_read)
open ColdStartV13.VisitLengthDensity (law hi)
open ColdStartV13.VisitLengthOmega (omega)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure survivalMeasure_mass_le_one)
open ColdStartV13.VisitLengthEnds (cutoffConstant)
open ColdStartV13.V0808GainAvTail (bill)
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def scalePath (C : Data d) (r : Path C) (θ : ℝ) : Path C :=
  let θ₀ : Icc (0:ℝ) 1 := ⟨max 0 (min θ 1),
    le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩
  {r with red:=V0808GainUniformPhysicalTangent.uniform r.red θ₀}

theorem time_scalePath (C : Data d) (r : Path C) (θ : ℝ) :
    t₀ C (scalePath C r θ)=t₀ C r := rfl

private theorem time_mem (C : Data d) (r : Path C) : t₀ C r∈Icc (0:ℝ) (1/2) := by
  rcases hr : r.row with _|j
  · simpa only [t₀,hr,Option.elim_none] using r.start.property
  · cases j with
    | none =>
      rw [t₀,hr]
      change (1/2:ℝ)∈Icc 0 (1/2)
      exact ⟨by norm_num,le_rfl⟩
    | some j =>
      have ht := QuadratureError.node_mem_unitInterval ((2^C.p)^2) j.1.val
      rw [t₀,hr]
      change Quadrature.node ((2^C.p)^2) j.1.val/2∈Icc (0:ℝ) (1/2)
      exact ⟨by linarith only [ht.1],by linarith only [ht.2]⟩

private def rough (C : Data d) (Λ : Measure (X×X)) (ν : Measure X) : ℝ≥0∞ :=
  ENNReal.ofReal (5*C.a*VisitCoefficientPrecisionCeiling.cap C)*Data.excess Λ ν

private theorem rough_ne_top (C : Data d) (Λ : Measure (X×X)) (ν : Measure X) :
    rough C Λ ν≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

private theorem row_rough (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (r : Path C) (s : ℝ) : rowZ C Λ r s≤rough C Λ ν :=
  V0808GainTableRowFinite.row C r.start.property r.clock Λ ν hKL r.red r.row s

theorem finite_curvature (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (r : Path C) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable (Kpath C Λ r) ∧ Integrable (Kpath C Λ r) μ := by
  have hm : Measurable (Kpath C Λ r) :=
    (C.measurable_Z r.start.property r.clock Λ r.red r.row).ennreal_toReal
  refine ⟨hm,Integrable.of_bound hm.aestronglyMeasurable (rough C Λ ν).toReal (ae_of_all μ ?_)⟩
  intro s
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤Kpath C Λ r s from ENNReal.toReal_nonneg)]
  exact ENNReal.toReal_mono (rough_ne_top C Λ ν) (row_rough C Λ ν hKL r s)

private theorem rough_price (C : Data d) (Λ : Measure (X×X)) (ν : Measure X) :
    rough C Λ ν≤ENNReal.ofReal (C.q⁻¹^660)*(1+Data.excess Λ ν) := by
  let q := C.q⁻¹
  have hq : 2≤q := V0808GainTailNumerics.two_le C
  have hq₁ : 1≤q := (by norm_num : (1:ℝ)≤2).trans hq
  have h600 : (600:ℝ)≤q^10 :=
    (by norm_num : (600:ℝ)≤2^10).trans (pow_le_pow_left₀ (by norm_num) hq _)
  have h : 5*C.a*VisitCoefficientPrecisionCeiling.cap C≤q^13 := by
    change 5*C.a*(120*q^3)≤q^13
    calc
      _ ≤ 5*1*(120*q^3) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left C.pars.2.1 (by norm_num)) (by positivity)
      _ = 600*q^3 := by ring
      _ ≤ q^10*q^3 := mul_le_mul_of_nonneg_right h600 (by positivity)
      _ = _ := by ring
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (h.trans (pow_le_pow_right₀ hq₁ (by norm_num))))
    (self_le_add_left _ _)

theorem omega_bound (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (r : Path C) :
    (t₀ C r)^2*omega d step (Kpath C Λ r)≤(C.maximum step Λ).toReal := by
  rw [row_read C step Λ (V0808GainTableMaximumFinite.fin C step Λ ν hKL) r]
  apply ENNReal.toReal_mono (V0808GainTableMaximumFinite.fin C step Λ ν hKL)
  rw [flatten C step Λ]
  exact le_iSup _ r

/-- Exact same original sampled-length row. The leading M term is
not replaced by T; only the deterministic far tail is charged to aT. -/
theorem av_bound (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (Ipos : ℝ≥0∞) (hI : Ipos≠⊤) (r : Path C) :
    (t₀ C r)^2*(∫s,Kpath C Λ r s ∂law d step)≤
      cutoffConstant C.L*(C.maximum step Λ).toReal+
      (V0808GainTailNumerics.coeff C).toReal*C.a*(bill C step Λ ν Ipos).toReal := by
  let τ := t₀ C r
  let F := fun s=>ENNReal.ofReal (τ^2)*rowZ C Λ r s
  let M := C.maximum step Λ
  let T := bill C step Λ ν Ipos
  let B := ENNReal.ofReal (C.q⁻¹^660)*(1+Data.excess Λ ν)
  let P := V0808GainTailNumerics.coeff C
  have hm : Measurable F :=
    measurable_const.mul (C.measurable_Z r.start.property r.clock Λ r.red r.row)
  have hτ := time_mem C r
  have hw : ENNReal.ofReal (τ^2)≤1 := ENNReal.ofReal_le_one.mpr (by
    have ht : τ∈Icc (0:ℝ) (1/2) := hτ
    nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)])
  have hF (s : ℝ) : F s≤B := calc
    _ ≤ 1*rough C Λ ν := mul_le_mul' hw (row_rough C Λ ν hKL r s)
    _ ≤ B := (one_mul _).le.trans (rough_price C Λ ν)
  have hΩ : (∫⁻s,F s ∂survivalMeasure d step)≤M := by
    unfold F
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    change charge C step Λ r≤C.maximum step Λ
    rw [flatten C step Λ]
    exact le_iSup _ r
  have hTail : ENNReal.ofReal hi*(ENNReal.ofReal (VisitLengthEnds.tailConstant C.L)*B)≤
      P*ENNReal.ofReal C.a*T := by
    refine (V0808GainAvTail.tail C Λ ν).trans (mul_le_mul' le_rfl ?_)
    change ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*Data.excess Λ ν+
      ENNReal.ofReal (Precision.ε₀ C.A C.k)^2 ≤ T
    unfold T bill
    rw [add_assoc (C.maximum step Λ+Ipos)]
    exact self_le_add_left _ _
  have hCut : (∫⁻s,F s ∂law d step)≤ENNReal.ofReal (cutoffConstant C.L)*M+
      P*ENNReal.ofReal C.a*T :=
    (VisitImpulseLocalAvTail.actual d step (by positivity : 0≤(C.L:ℝ)) F hm B (ae_of_all _ hF)).trans
      (add_le_add (mul_le_mul' le_rfl hΩ) hTail)
  have hM : M≠⊤ := V0808GainTableMaximumFinite.fin C step Λ ν hKL
  have hT : T≠⊤ := by
    unfold T bill
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hM,hI⟩,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩,ENNReal.pow_ne_top ENNReal.ofReal_ne_top⟩
  have hP : P≠⊤ := ENNReal.ofReal_ne_top
  have hNum : ENNReal.ofReal (cutoffConstant C.L)*M+P*ENNReal.ofReal C.a*T≠⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hP ENNReal.ofReal_ne_top) hT⟩
  have hReal := ENNReal.toReal_mono hNum hCut
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hP ENNReal.ofReal_ne_top) hT)] at hReal
  have hCut₀ : 0≤cutoffConstant (C.L:ℝ) := by unfold cutoffConstant; positivity
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hCut₀,ENNReal.toReal_ofReal C.pars.1.le] at hReal
  have hRead : (t₀ C r)^2*(∫s,Kpath C Λ r s ∂law d step)=
      (∫⁻s,F s ∂law d step).toReal := by
    unfold F Kpath
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sq_nonneg τ)]
    apply congrArg (fun x : ℝ=>τ^2*x)
    exact integral_toReal (C.measurable_Z r.start.property r.clock Λ r.red r.row).aemeasurable
      (ae_of_all _ (fun s=>lt_top_iff_ne_top.mpr
        (ne_top_of_le_ne_top (rough_ne_top C Λ ν) (row_rough C Λ ν hKL r s))))
  exact hRead.le.trans hReal

#assert_standard_axioms ColdStartV13.V0808GainChronologicalCurvature.finite_curvature
#assert_standard_axioms ColdStartV13.V0808GainChronologicalCurvature.omega_bound
#assert_standard_axioms ColdStartV13.V0808GainChronologicalCurvature.av_bound
end
end ColdStartV13.V0808GainChronologicalCurvature
