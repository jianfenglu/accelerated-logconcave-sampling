import ColdStartV13.V0106SeedNativeRoot
import ColdStartV13.V0106SeedSignedClock
import ColdStartV13.V0106PreNoiseBill
import ColdStartV13.KineticSeedScoreIdentity
import ColdStartV13.V0106PhysicalHeatTarget

/-! The all-stage literal aggregate bill: the root and the local
errors at the seed are priced on the actual seed, independently of
the positive-stage conditional densities used subsequently. -/
namespace ColdStartV13.V0106PhysicalBill
open Set MeasureTheory ProbabilityTheory InformationTheory
open VisitArrayConditioning ClockScheduledHstarPrice ScheduledComparisonLaw
open KineticCanonicalFisherHistory KineticLengthHistoryLaw RandomLengthDisintegration KineticActualHistoryAveraging
open VisitEdropInitialPaidSignedQ VisitImpulseClockEstimates VisitImpulseNativeRootAvLog
open ModerateInitializationEntropy ModerateInitializationMoments ComparisonEntropySchedule
open OuterTableColumns GibbsCurvature V0106NativeSourceEntropy
open scoped ENNReal NNReal
noncomputable section

theorem actual : ∃ N : ℕ,∀ {d h : ℕ} (C : Data d), N≤C.A → h+1=C.H → h≤C.k →
    ∀ {θ : ℝ}, 0<θ → ∀ (hist : ℕ→ℝ×ℝ) (j _t step : ℕ), C.U 0=0 → (∀x,C.U 0≤C.U x) →
    letI : IsProbabilityMeasure (ref C) := prior_probability C
    let V := J (scaledPotential C.U C.a)
    let ν := gibbs V
    let Λ := phaseLaw C.frame h θ hist j
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h θ hist j).1
    let k := pastLengths j hist
    let A := fun s=>preNoiseEntropy C.frame h θ (ref C) j (k,s)
    let H := sourcePhaseEntropy C.frame h θ j ν k
    let I := canonicalFisher C.frame h θ V j k
    let Q := ∫s,∫r,VisitEdropInitialCompactSigned.value (h:=h) C.frame Λ (s,r)
      ∂bracketMeasure C.L ∂lengthScalarLaw
    H≠⊤ →
    (∫s,(A s).toReal ∂lengthScalarLaw)-H.toReal ≤ Q+
      (clockPrice C*ENNReal.ofReal (Real.sqrt C.a)*budget C step Λ ν 0).toReal+6000*C.a*I := by
  obtain ⟨N₁,K₁⟩ := V0106SeedNativeRoot.aggregate
  obtain ⟨N₂,K₂⟩ := V0106PreNoiseBill.actual
  refine ⟨max N₁ N₂,?_⟩
  intro d h C hA hH hh θ hθ hist j t step h0 hMode V ν Λ k A H I Q hFin
  let : IsProbabilityMeasure (ref C) := prior_probability C
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h θ hist j).1
  let : IsProbabilityMeasure ν := by rw [show ν=HeatTail.heatLaw (ref C) 1 from (physical_heat_target C).symm];exact HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  cases j with
  | zero =>
    let G := scaledPotential C.U C.a
    let γ := stdGaussian (Space d)
    have he : phaseLaw C.frame h θ hist 0=γ.prod γ := rfl
    have hG : Integrable (fun x=>Real.exp (-G x)) volume := scaled_integrable C.pars.1
      (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode)
    have hI : I=∫x:Space d,‖positionRelativeScore G x‖^2 ∂γ := by
      change (HeatPosteriorUpper.gibbsFisher (ExactLMCMixing.quadratic 1) (J G) γ).toReal=_
      rw [KineticSeedScoreIdentity.gibbsFisher_seed_score G hG]
      unfold ModerateInitializationEntropy.law
      simpa only [probReal_univ,one_smul] using (integral_fun_fst
        (μ:=stdGaussian (Space d)) (ν:=stdGaussian (Space d))
        (fun x : Space d=>‖positionRelativeScore G x‖^2))
    have hz : Q=0 := by
      change (∫s,∫r,VisitEdropInitialCompactSigned.value (h:=h) C.frame (γ.prod γ) (s,r)
        ∂bracketMeasure C.L ∂lengthScalarLaw)=0
      calc
        _ = ∫ _s : ℝ,(0:ℝ) ∂lengthScalarLaw := by
          apply integral_congr_ae (ae_of_all _ (fun s=>?_))
          calc
            _ = ∫ _r : ℝ,(0:ℝ) ∂bracketMeasure C.L :=
              integral_congr_ae (ae_of_all _ (fun r=>V0106SeedSignedClock.actual (h:=h) C.frame γ s r))
            _ = _ := integral_zero _ _
        _ = _ := integral_zero _ _
    have hH' : H=klDiv (γ.prod γ) (ν.prod γ) := by
      change klDiv (pastKernel C.frame h θ 0 (pastLengths 0 hist)) (ν.prod γ)=_
      rw [pastKernel_eq_frozenPhase,he]
    have hbudget := VisitEdropClockBillFinite.budget_finite C step Λ ν 0 (by simp)
      (by change klDiv (γ.prod γ) (ν.prod γ)≠⊤;rwa [←hH'])
    have hpay := K₁ C ((le_max_left _ _).trans hA) hH hh θ step k h0 hMode
    simp only [physical_heat_target C] at hpay
    have hW : clockPrice C * ENNReal.ofReal (Real.sqrt C.a) * budget C step Λ ν 0 ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (VisitEdropClockBillFinite.price_finite C) ENNReal.ofReal_ne_top) hbudget
    have hsmall : C.a≤Real.sqrt C.a := (Real.le_sqrt C.pars.1.le C.pars.1.le).2
      (by nlinarith only [mul_nonneg C.pars.1.le (sub_nonneg.mpr C.pars.2.1)])
    have hWle := ENNReal.toReal_mono hW (mul_le_mul' (mul_le_mul' (le_refl (clockPrice C))
      (ENNReal.ofReal_le_ofReal hsmall)) (le_refl (budget C step Λ ν 0)))
    rw [hz,zero_add,hH',hI]
    exact hpay.trans (add_le_add hWle le_rfl)
  | succ j =>
    have hPaid := K₂ C ((le_max_right _ _).trans hA) hH hh hθ hist j t step hFin
    have hI : 0≤I := canonicalFisher_nonneg C.frame h θ V (j+1) k
    exact hPaid.trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) C.pars.1.le) hI))

end
end ColdStartV13.V0106PhysicalBill
#assert_standard_axioms ColdStartV13.V0106PhysicalBill.actual

#print axioms ColdStartV13.V0106PhysicalBill.actual
