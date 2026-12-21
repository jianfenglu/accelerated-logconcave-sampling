import ColdStartV13.VisitGainTimeInitialDirectCost
import ColdStartV13.VisitGainTimeInitialBstarFinite
import ColdStartV13.VisitGainTimeTableMaximumFinite

/-! Native continuous direct price on the literal initial clock.
The sole input finiteness beyond old phase KL is the original
position Fisher input Ipos; both true curvature budgets are derived. -/
namespace ColdStartV13.VisitGainTimeInitialDirectPrice
open Set MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitGainTimeInitialWindowMeasure (Tape)
open ColdStartV13.VisitGainTimeInitialL2Window (Shared)
open ColdStartV13.VisitGainTimeInitialDirectBorel
open ColdStartV13.VisitGainTimeInitialWindowFields
open ColdStartV13.VisitGainTimeInitialWindowCurvature
open ColdStartV13.VisitGainTimeInitialAvEnergy (polynomial budget)
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def remainder (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (y : Tape C) : ℝ :=
  let q := render C Λ ζ y
  inner ℝ (score C q) (HessRoot C q (perturbation C (clipped q)))

private theorem add_finite {x y : ℝ≥0∞} (hx : x≠⊤) (hy : y≠⊤) : x+y≠⊤ :=
  ENNReal.add_ne_top.mpr ⟨hx,hy⟩

theorem polynomial_finite (C : Data d) : polynomial C≠⊤ := by
  unfold polynomial Data.pricePolynomial
  exact add_finite (by simp)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (add_finite ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp)
        (add_finite (by simp) ENNReal.ofReal_ne_top))
        (add_finite ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)))))

theorem actual : ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d), Amin≤C.A →
    ∀ (_i : Root C.p) (_j : Prefix C.p C.H) (step : ℕ)
    (_u : C.ClockChoice) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
    (ν : Measure (Space d)) [IsProbabilityMeasure ν],
    klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    ∀ (Ipos : ℝ≥0∞),Ipos≠⊤→∀ (ζ : Reduction C.p C.H),
    let T := (budget C step Λ ν Ipos).toReal
    ∃ M : Measure (Tape C), Shared C step Λ ζ M ∧
      let B := ∫⁻ y,lengthSq C (render C Λ ζ y) ∂M
      B≠⊤ ∧ Integrable (remainder C Λ ζ) M ∧
        (∫ y,|remainder C Λ ζ y| ∂M)≤max (2*(polynomial C).toReal) 32*Real.sqrt C.a*(T+B.toReal) := by
  obtain ⟨Amin,hA⟩ := VisitGainTimeInitialL2Window.actual
  refine ⟨Amin,?_⟩
  intro d C hC i j step u Λ hΛ ν hν hKL Ipos hIpos ζ T
  obtain ⟨M,hM,_,_,hV⟩ := hA C hC i j step u Λ ν hKL Ipos ζ
  have hB := VisitGainTimeInitialBstarFinite.fin C step Λ ν hKL ζ M hM
  have hT : budget C step Λ ν Ipos≠⊤ := by
    unfold budget
    exact add_finite (add_finite
      (add_finite (VisitGainTimeTableMaximumFinite.fin C step Λ ν hKL) hIpos)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  let P := (polynomial C).toReal
  have hP : 0≤P := ENNReal.toReal_nonneg
  have hT₀ : 0≤T := ENNReal.toReal_nonneg
  have hR := ENNReal.ofReal_toReal (polynomial_finite C)
  have hRT := ENNReal.ofReal_toReal hT
  have hA₁ : ENNReal.ofReal C.a≤1 := ENNReal.ofReal_le_one.mpr C.pars.2.1
  have hHalf : (4:ℝ≥0∞)*ENNReal.ofReal (1/2:ℝ)=2 := by
    rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
    norm_num
  have hPaid : (∫⁻ y,pertSq C (render C Λ ζ y) ∂M)≤ENNReal.ofReal ((2*P)*T) := by
    refine hV.trans ?_
    change 4*(ENNReal.ofReal (1/2:ℝ)*ENNReal.ofReal C.a*polynomial C*budget C step Λ ν Ipos)≤_
    calc
      _ = (2:ℝ≥0∞)*ENNReal.ofReal C.a*polynomial C*budget C step Λ ν Ipos := by
        rw [←hHalf]
        ring
      _ ≤ (2:ℝ≥0∞)*1*polynomial C*budget C step Λ ν Ipos := by gcongr
      _ = ENNReal.ofReal ((2*P)*T) := by
        rw [mul_one,ENNReal.ofReal_mul (mul_nonneg (by norm_num) hP),
          ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
        change _=ENNReal.ofReal (2:ℝ)*ENNReal.ofReal ((polynomial C).toReal)*
          ENNReal.ofReal ((budget C step Λ ν Ipos).toReal)
        rw [hR,hRT,ENNReal.ofReal_ofNat]
  refine ⟨M,hM,hB,?_⟩
  exact VisitGainTimeInitialDirectCost.actual C step Λ ζ M hM (2*P) T
    (by positivity) hT₀ hPaid hB

#print axioms polynomial_finite
#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialDirectPrice
