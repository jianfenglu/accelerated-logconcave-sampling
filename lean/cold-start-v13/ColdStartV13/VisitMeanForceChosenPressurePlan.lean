import ColdStartV13.VisitMeanForceChosenGainSpec
import ColdStartV13.VisitMeanForceNativeZeroGainPlan
import ColdStartV13.VisitMeanForceSameRawPressureCost
import ColdStartV13.GainFieldLipschitz

/-! Original fitted/reference same-raw coupling with a paid dynamic
gain action and the already proved static zero-gain comparison.
The plan is needed only pointwise, not as a measurable optimizer. -/
namespace ColdStartV13.VisitMeanForceChosenPressurePlan
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitMeanForceSourceWeak (rawLaw)
open ColdStartV13.VisitMeanForceChosenGainSpec (physical Q)
open ColdStartV13.VisitCoefficientFreshPhysicalCenter (center center_cont)
open ColdStartV13.VisitMeanForceZeroGainReferenceLaws (reference)
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitCoefficientPhysicalDyadic (base)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.ComparisonPosteriorForce (v13_meanForce_lipschitz)
open ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree
open scoped ENNReal NNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem psi_lip (C : Data d) (i : Root C.p) (l : List (Clock C.p))
    (ξ : ℝ) (hξ : 0≤ξ) (hξ₁ : ξ≤1) :
    LipschitzWith 2 (fun z : X=>ξ • z+Q C i l z) := by
  let r := radius C.q i.val l
  have hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let a₀ : ℝ≥0 := ⟨C.a,C.pars.1.le⟩
  let F := scaledPotential C.U C.a
  have hF : ContDiff ℝ 1 F := C.hU.comp (contDiff_id.const_smul (Real.sqrt _))
  have hGrad := GainFieldLipschitz.lipschitz_scaled_gradient (C.hU.differentiable one_ne_zero) C.hlip a₀
  have hZ := scaled_integrable C.pars.1 (gibbs_integrable_of_mode
    (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode)
  have hQ : Q C i l = meanForce (gibbs F) F r :=
    funext (fun x=>(meanForce_eq_gradient_smoothed hF hGrad hZ hr.1 x).symm)
  have hL : LipschitzWith a₀ (Q C i l) := by
    rw [hQ]
    exact v13_meanForce_lipschitz C.hk C.pars.1 C.hsc C.hU C.hlip C.x₀ C.hmode hr.1 hr.2
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [dist_eq_norm,NNReal.coe_ofNat]
  rw [show ξ • x+Q C i l x-(ξ • y+Q C i l y)=
    ξ • (x-y)+(Q C i l x-Q C i l y) by rw [smul_sub]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg hξ]
  have h := hL.norm_sub_le x y
  change ‖Q C i l x-Q C i l y‖≤C.a*‖x-y‖ at h
  have h₁ := mul_le_mul_of_nonneg_right hξ₁ (norm_nonneg (x-y))
  have h₂ := mul_le_mul_of_nonneg_right C.pars.2.1 (norm_nonneg (x-y))
  linarith

theorem actual : ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d), Amin≤C.A →
    ∀ (ζ : Reduction C.p C.H) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
      (i : Root C.p) (l : List (Clock C.p)), l.length≤C.H-1 →
      ∀ (ξ : ℝ), 0≤ξ → ξ≤1 →
      ∃ u : C.ClockChoice, ∀ (x : Space d) {S p : ℝ}, S∈Icc (0:ℝ) (1/16) → 10≤p →
        let β := gain p
        let ρ := fun s=>rawLaw (Λ.condKernel x) β (full β (retained C.p C.H ζ s))
        let Φ := physical C i l ξ x
        let B := ENNReal.ofReal (16*Real.exp 1*C.q⁻¹^2*C.a*((base C)⁻¹)^2)
        ∃ J : Measure (ArraySpace (Total C.p C.H+1) d × Space d),
          IsProbabilityMeasure J ∧ J.fst=ρ S ∧ J.snd=reference C i l x ∧
          (∫⁻z,ENNReal.ofReal (‖Φ z.1-(ξ • z.2+Q C i l z.2)‖^2) ∂J) ≤
            2*(ENNReal.ofReal S*(∫⁻s in Ioc (0:ℝ) S,VisitMeanForcePaidGainEnvelope.price C u ζ Λ ξ (s,x,p)))+8*B := by
  obtain ⟨Amin,hZero⟩ := VisitMeanForceNativeZeroGainPlan.actual 2 le_rfl
  refine ⟨Amin,?_⟩
  intro d C hA ζ Λ hΛ i l hl ξ hξ hξ₁
  obtain ⟨u,hGain⟩ := VisitMeanForceChosenGainSpec.actual C ζ Λ i l hl ξ hξ hξ₁
  refine ⟨u,?_⟩
  intro x S p hS hp β ρ Φ B
  obtain ⟨T,hT,hPush,hAct⟩ := hGain x hS hp
  obtain ⟨π,hπP,hπ₀,hπ₁,hStatic⟩ := hZero C hA (Λ.condKernel x) ζ hp i l hl x
  let f : ArraySpace (Total C.p C.H+1) d→Space d := center (H:=C.H) C.frame x i.val l
  let ψ := fun z : Space d=>ξ • z+Q C i l z
  have hf : Measurable f := (center_cont (H:=C.H) C.frame x i.val l).measurable
  have hΨ : LipschitzWith 2 ψ := psi_lip C i l ξ hξ hξ₁
  let _ : IsProbabilityMeasure π := hπP
  let _ : IsProbabilityMeasure (ρ 0) := VisitImpulseLocalRawMoments.probability
    (Λ.condKernel x) β (full β (retained C.p C.H ζ 0))
  have hπ : π.fst=(ρ 0).map f := hπ₀
  obtain ⟨J,hJ,hJ₀,hJ₁,hCost⟩ := VisitMeanForceSameRawPressureCost.actual
    (ρ 0) f hf T hT ψ hΨ π hπ _ B hAct hStatic
  refine ⟨J,hJ,hJ₀.trans hPush,hJ₁.trans hπ₁,?_⟩
  have hΦ (y : ArraySpace (Total C.p C.H+1) d) : Φ y = ψ (f y) := rfl
  have hEq (z : ArraySpace (Total C.p C.H+1) d × Space d) :
      Φ z.1-(ξ • z.2+Q C i l z.2) = ψ (f z.1)-ψ z.2 :=
    congrArg (fun v : Space d=>v-ψ z.2) (hΦ z.1)
  refine (lintegral_congr (fun z=>congrArg (fun v : Space d=>ENNReal.ofReal (‖v‖^2)) (hEq z))).trans_le ?_
  simpa only [show ENNReal.ofReal (2*((2:ℝ≥0):ℝ)^2)=8 by norm_num] using hCost

end
end ColdStartV13.VisitMeanForceChosenPressurePlan
#print axioms ColdStartV13.VisitMeanForceChosenPressurePlan.actual
