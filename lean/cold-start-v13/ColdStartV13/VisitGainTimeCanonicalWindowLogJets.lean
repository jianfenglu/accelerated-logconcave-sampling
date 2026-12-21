import ColdStartV13.VisitGainTimeHilbertUnitLogJets
import ColdStartV13.VisitGainTimeWhiteOperatorWindow
import ColdStartV13.VisitGainTimeQuadraticHeatJets

/-! Original old-phase likelihood's finite spatial log jets, uniformly
on the true compact precision window. The physical whitening determinant
is a precision-only constant and is never spatially differentiated. -/
namespace ColdStartV13.VisitGainTimeCanonicalWindowLogJets
open Set Filter MeasureTheory ProbabilityTheory WithLp ContinuousLinearMap InnerProductSpace
open scoped ContDiff
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (latentWhite)
open ColdStartV13.VisitObservedPhaseDensityEnvelope (observationWhiteEquiv)
open ColdStartV13.VisitActualCanonicalPhaseLikelihood (canonical canonical_eq noise whiteLinear whiteLinear_eq)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos)
open ColdStartV13.HeatEquation (density gaussian_density_contDiff_pos)
open ColdStartV13.VisitGainTimeQuadraticHeatJets (gaussLog gaussConstant gaussLogAnalytic gaussLog_jet)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Y" => Joint X

theorem actual (P : Measure (X×X)) [IsProbabilityMeasure P] {b ξ a v : ℝ}
    (hb : 0<b) (hξ : 0<ξ) (ha : 10≤a) (n : ℕ) :
    ∃ C≥1,∀p∈Icc a v, ∀ j : ℕ,1≤j→j≤n→∀ y : Y,
      ‖iteratedFDeriv ℝ j (fun y=>Real.log (canonical P b ξ p y)) y‖≤
        C*(1+‖y‖)^(3*n+1) := by
  obtain ⟨R,m,hR,hm,hBall⟩ := VisitGainTimePhaseBallMass.actual (v:=v) P b hξ ha
  obtain ⟨M,hM,hM'⟩ := VisitGainTimeWhiteOperatorWindow.actual (d:=d) b hξ
    (hi:=v) ha
  obtain ⟨C,hC,hHeat⟩ := VisitGainTimeHilbertUnitLogJets.actual (E:=Y) n hR hm
  obtain ⟨D,hD,hG⟩ := gaussLog_jet (E:=Y) n
  let k := 3*n+1
  let B := C*M^(k+n)
  have hB : 1≤B := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hM)
  refine ⟨B+D,by linarith,?_⟩
  intro p hp j hj hjn y
  let η := noise ξ p
  have hη : 0<η := VisitGainTimeWhiteOperatorWindow.noise_pos hξ (ha.trans hp.1)
  let W := (observationWhiteEquiv (E:=X) hb hη).toContinuousLinearMap
  let ρ := P.map (latentWhite b ξ (precisionGain p) η)
  have hMap : Measurable (latentWhite (E:=X) b ξ (precisionGain p) η) :=
    (WithLp.measurable_toLp _ _).comp (by fun_prop)
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hMap.aemeasurable).2 inferInstance
  let G := fun x : Y=>Real.log (density ρ 1 x)
  obtain ⟨hG₀,hG'⟩ := hHeat ρ (hBall p hp)
  have hN : ∀x,0<density ρ 1 x := (gaussian_density_contDiff_pos ρ zero_lt_one).2
  have hW : ‖W‖≤M := by
    change ‖(observationWhiteEquiv (E:=X) hb hη).toContinuousLinearMap‖≤M
    rw [←whiteLinear_eq hb hη]
    exact hM' _ hp
  have hW' : W.det≠0 := by
    change LinearMap.det (observationWhiteEquiv (E:=X) hb hη).toLinearEquiv.toLinearMap≠0
    simpa only [LinearEquiv.coe_det] using ((observationWhiteEquiv (E:=X) hb hη).toLinearEquiv.det : ℝˣ).ne_zero
  have hStd (x : Y) : Real.log (stdDensity x)=gaussLog x := by
    unfold gaussLog stdDensity gaussConstant
    rw [Real.log_mul (by positivity [Real.pi_pos]) (Real.exp_pos _).ne',Real.log_exp]
    ring
  have hEq : (fun y=>Real.log (canonical P b ξ p y))=
      ((fun _ : Y=>Real.log |W.det|)+(G ∘ W))-gaussLog := by
    funext z
    rw [canonical_eq P hb hη]
    change Real.log (abs W.det * density ρ 1 (W z) / stdDensity z)=_
    rw [Real.log_div (mul_pos (abs_pos.mpr hW') (hN _)).ne' (stdDensity_pos _).ne',
      Real.log_mul (abs_pos.mpr hW').ne' (hN _).ne',hStd]
    rfl
  have hCw : ContDiff ℝ (j:WithTop ℕ∞) (G ∘ W) :=
    ((hG₀.comp W.contDiff).of_le (by simp))
  have hCq : ContDiff ℝ (j:WithTop ℕ∞) (gaussLog (E:=Y)) := gaussLogAnalytic.of_le (by simp)
  have hwJet : ‖iteratedFDeriv ℝ j (G ∘ W) y‖≤B*(1+‖y‖)^k := by
    rw [W.iteratedFDeriv_comp_right (hG₀.of_le (show (j:WithTop ℕ∞)≤ω from by simp)) y le_rfl]
    refine ((iteratedFDeriv ℝ j G (W y)).norm_compContinuousLinearMap_le _).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    have hYn : 1+‖W y‖≤M*(1+‖y‖) := by
      have hWy := (W.le_opNorm y).trans (mul_le_mul_of_nonneg_right hW (norm_nonneg _))
      nlinarith only [hWy,hM]
    have hYn' := pow_le_pow_left₀ (by positivity : 0≤1+‖W y‖) hYn k
    have hOp : ‖W‖^j≤M^n :=
      (pow_le_pow_left₀ (norm_nonneg _) hW j).trans (pow_le_pow_right₀ hM hjn)
    refine (mul_le_mul (hG' j hj hjn (W y)) hOp (pow_nonneg (norm_nonneg _) _) (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hYn' (by linarith)) (by positivity)).trans_eq ?_
    dsimp [B]
    rw [mul_pow,pow_add]
    ring
  let F : Y→ℝ := fun _=>Real.log (abs W.det)
  have hF : ContDiff ℝ (j:WithTop ℕ∞) F := contDiff_const
  have hSub : iteratedFDeriv ℝ j ((F+(G ∘ W))-gaussLog) y =
      iteratedFDeriv ℝ j (F+(G ∘ W)) y-iteratedFDeriv ℝ j gaussLog y :=
    iteratedFDeriv_sub_apply (hF.add hCw).contDiffAt hCq.contDiffAt
  have hAdd : iteratedFDeriv ℝ j (F+(G ∘ W)) y =
      iteratedFDeriv ℝ j F y+iteratedFDeriv ℝ j (G ∘ W) y :=
    iteratedFDeriv_add_apply hF.contDiffAt hCw.contDiffAt
  have hConst : iteratedFDeriv ℝ j F y=0 :=
    congrFun (iteratedFDeriv_const_of_ne (𝕜:=ℝ) (E:=Y)
      (by omega : j≠0) (Real.log (abs W.det))) y
  rw [hEq]
  change ‖iteratedFDeriv ℝ j ((F+(G ∘ W))-gaussLog) y‖≤_
  rw [hSub,hAdd,hConst,zero_add,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add hwJet
    ((hG j hj hjn y).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by linarith [norm_nonneg y]) (by omega)) (by linarith))))

#print axioms actual
end
end ColdStartV13.VisitGainTimeCanonicalWindowLogJets
