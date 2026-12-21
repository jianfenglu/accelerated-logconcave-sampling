import ColdStartV13.VisitActualPhysicalCurvature
import ColdStartV13.OuterTableColumnBridges

namespace ColdStartV13.VisitActualCurvePositive
open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Set Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.OUGradientBudget
open ColdStartV13.VisitActualPathHessianPrice ColdStartV13.OuterTableColumns
open ColdStartV13.VisitPrecisionAverage ColdStartV13.VisitPathCurvatureMaximum
open ColdStartV13.VisitActualPhysicalCurvature
open ColdStartV13.VisitLengthOmega ColdStartV13.VisitLengthDensity
open ColdStartV13.KineticPhaseEntropyBudget
open scoped ENNReal ProbabilityTheory ContDiff
noncomputable section
variable {I Y T : Type*} [Fintype I] [Fintype T]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "X" => V I
local notation "γ" => (stdGaussian X)

theorem bracket_support (L : ℝ) : ∀ᵐ p ∂bracketMeasure L,p∈Ioc (10:ℝ) (endPoint L) := by
  unfold bracketMeasure
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

theorem bracket_first (L : ℝ) (hL : 1≤L) :
    (∫⁻ p, ENNReal.ofReal (max 0 p) ∂bracketMeasure L) ≤ ENNReal.ofReal (11*exp 1) := by
  have hP : (10:ℝ)≤endPoint L := by unfold endPoint; linarith
  have hm : Measurable (fun p : ℝ=>max 0 p) :=
    (measurable_const : Measurable (fun _ : ℝ=> (0:ℝ))).max measurable_id
  rw [bracket_as_lintegral hL (fun p : ℝ=>max 0 p) hm (fun _=>le_max_left _ _)
    ((by fun_prop : Continuous (fun p : ℝ=>exp (-p)*max 0 p)).intervalIntegrable _ _)]
  apply ENNReal.ofReal_le_ofReal
  have h : VisitPrecisionAverage.average L (fun p => max 0 p) = VisitPrecisionAverage.average L id := by
    unfold VisitPrecisionAverage.average
    congr 1
    apply intervalIntegral.integral_congr
    intro p hp
    rw [uIcc_of_le hP] at hp
    change exp (-p)*max 0 p = exp (-p)*p
    rw [max_eq_right (show 0≤p by linarith [hp.1])]
  rw [h]
  exact precision_first_moment hL

theorem survival_mass_le (n step : ℕ) : survivalMeasure n step univ ≤ 1 := by
  unfold survivalMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc
    _ ≤ ∫⁻ _ in Ioo 0 hi, (1:ℝ≥0∞) := by
      apply lintegral_mono
      intro s
      simpa using ENNReal.ofReal_le_ofReal (timeWeight_le_one n step s)
    _ ≤ _ := by
      rw [lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter,
        Real.volume_Ioo,sub_zero]
      exact (ENNReal.ofReal_le_ofReal (show hi≤1 by norm_num [hi])).trans_eq ENNReal.ofReal_one

set_option maxHeartbeats 480000 in
theorem actual_M_positive {Paths : Type*} [Nonempty Paths]
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (νX : Measure X) [IsProbabilityMeasure νX] (hPhase : klDiv Λ (νX.prod γ)≠⊤)
    {κ a L : ℝ} (hκ : 1≤κ) (ha : 0<a) (hL : 1≤L) (n step : ℕ)
    {U : X→ℝ} (hU : ContDiff ℝ 1 U) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hMode : ∀ x,U x₀≤U x)
    (J : Paths→ℝ→X→L[ℝ]Y) (hJ : ∀ j s,(J j s).adjoint.comp (J j s)=ContinuousLinearMap.id ℝ X)
    (r : Paths→ℝ→ℝ) (hr : ∀ j s,(r j s)^2≤1/128)
    (d : Paths→ℝ→T→ℝ) (hd : ∀ j s,(∑ i,(d j s i)^2)<1)
    (A' : Paths→ℝ→X→Y→T→X)
    (hA' : ∀ j s x i,Measurable (fun y=>A' j s x y i))
    (t : Paths→ℝ) (ht : ∀ j,(t j)^2≤1) :
    let k := fun (j : Paths) (s p : ℝ) =>
      actualPathMarkEnergy Λ (J j s) (r j s)
        (path_potential_regular hκ ha (hd j s) hU hSC hLip x₀ hMode).1 (A' j s) p
    sSup (Set.range (fun j => (t j)^2*(∫⁻ s,∫⁻ p, k j s p ∂bracketMeasure L
          ∂survivalMeasure n step).toReal)) ≤
      (55*Real.exp 1)*a*((klDiv Λ (νX.prod γ)).toReal-(klDiv Λ.fst νX).toReal) := by
  intro k
  let K := ((klDiv Λ (νX.prod γ)).toReal-(klDiv Λ.fst νX).toReal)
  have hK : 0≤K := by
    dsimp [K]
    rw [← (phase_conditional_entropy_eq Λ νX γ hPhase).2.2]
    exact ENNReal.toReal_nonneg
  let B := 55*exp 1*a*K
  have hB : 0≤B := by dsimp [B]; positivity
  have h5 : 0≤5*a*K := by positivity
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨j,rfl⟩
  have hpoint (s p : ℝ) (hp : 10≤p) : k j s p≤ENNReal.ofReal (5*a*K)*ENNReal.ofReal (max 0 p) := by
    have h := actual_path_mark_energy Λ νX hPhase (J j s) (hJ j s) (hr j s) hκ ha hU hSC hLip
      x₀ hMode (d j s) (hd j s) (A' j s) (hA' j s) hp
    rw [←ENNReal.ofReal_mul h5,max_eq_right (show 0≤p by linarith)]
    have hpa := ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl : 5*a*p*K≤5*a*K*p)
    exact h.trans (by rwa [←ENNReal.ofReal_mul (by positivity : 0≤5*a*p)])
  have hJp (s : ℝ) : (∫⁻ p,k j s p ∂bracketMeasure L)≤ ENNReal.ofReal B := by
    calc
      _ ≤ ∫⁻ p,ENNReal.ofReal (5*a*K)*ENNReal.ofReal (max 0 p) ∂bracketMeasure L := by
        apply lintegral_mono_ae
        filter_upwards [bracket_support L] with p hp
        exact hpoint s p hp.1.le
      _ ≤ _ := by
        have hm : Measurable (fun p : ℝ=>ENNReal.ofReal (max 0 p)) :=
          ((measurable_const : Measurable (fun _ : ℝ=> (0:ℝ))).max measurable_id).ennreal_ofReal
        rw [lintegral_const_mul _ hm]
        refine (mul_le_mul_right (bracket_first L hL) _).trans ?_
        rw [←ENNReal.ofReal_mul h5]
        apply ENNReal.ofReal_le_ofReal
        dsimp [B]; ring_nf; exact le_rfl
  have hJ₀ : (∫⁻ s,∫⁻ p,k j s p ∂bracketMeasure L ∂survivalMeasure n step)≤ENNReal.ofReal B := by
    calc
      _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal B ∂survivalMeasure n step := lintegral_mono hJp
      _ ≤ _ := by
        rw [lintegral_const]
        exact mul_le_of_le_one_right' (survival_mass_le n step)
  calc
    _ ≤ (∫⁻ s,∫⁻ p,k j s p ∂bracketMeasure L ∂survivalMeasure n step).toReal :=
      mul_le_of_le_one_left ENNReal.toReal_nonneg (ht j)
    _ ≤ _ := by simpa only [ENNReal.toReal_ofReal hB] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hJ₀

#print axioms actual_M_positive
end
end ColdStartV13.VisitActualCurvePositive
