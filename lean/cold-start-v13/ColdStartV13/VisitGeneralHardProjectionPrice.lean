import ColdStartV13.VisitHardProjectedOUPrice
import ColdStartV13.VisitGeneralActualEasyRead
namespace ColdStartV13.VisitGeneralHardProjectionPrice
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.OUGradientBudget ColdStartV13.VisitMomentumClock
open ColdStartV13.VisitRawShiftedDerivativeEnergy ColdStartV13.VisitLiteralShiftedEasyTerm
open ColdStartV13.VisitActualGibbsMixedEasy (physical_actual_projection_derivative)
open ColdStartV13.OUProjection (integral_sq_norm_sub_condExp memLp_condExp)
open private high_forget from ColdStartV13.VisitActualWeightedShiftedWindow
open scoped MeasureTheory ProbabilityTheory RealInnerProductSpace
noncomputable section
variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "S" => (X×X)
local notation "Ω" => X×(X×X)
local notation "Γ" => stdGaussian X
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]


open ColdStartV13.VisitGeneralGainClock
set_option maxHeartbeats 650000
theorem actual_projected_value_and_jac (ν : Measure X) [IsProbabilityMeasure ν]
    (κ : Kernel X X) [IsMarkovKernel κ] (F : S→Y) (f : ℝ→S→Y) (hm : StronglyMeasurable F)
    (hF : MemLp F 2 (ν ⊗ₘ κ)) {gain dg : ℝ→ℝ} {a v m : ℝ} (wg : Window gain dg a v m)
    (htM : Measurable (time gain v)) {R : ℝ} (hR : 0≤R) :
    let ζ := (volume : Measure ℝ).restrict (Set.Icc a (a+1))
    let μ := ν ⊗ₘ κ.prod (Kernel.const X Γ)
    let t := time gain v
    let Z := fun p (z : Ω) => (z.1,observedPair (t p) z.2)
    let W := fun (s : ℝ×Ω) => ‖f s.1 (Z s.1 s.2)‖^2
    let D := fun (s : ℝ×Ω) => ∑ i, ‖fderiv ℝ (fun o => f s.1 (s.2.1,o)) (Z s.1 s.2).2
      (EuclideanSpace.basisFun I ℝ i)‖^2
    (∀ᵐ p ∂ζ, ∀ᵐ x ∂ν, Continuous (fun o => f p (x,o))) →
    (∀ᵐ p ∂ζ, μ[fun z : Ω => F (z.1,z.2.1) | (inferInstance : MeasurableSpace S).comap (Z p)]
      =ᵐ[μ] fun z => f p (Z p z)) →
    AEStronglyMeasurable W (ζ.prod μ) → Measurable D →
    Integrable W (ζ.prod μ) ∧ Integrable D (ζ.prod μ) ∧
    (∫ s, (1+4*R)*W s+D s ∂ζ.prod μ) ≤
      (1+4*R+v^2/m/2)*(∫ z, ‖F z‖^2 ∂ν ⊗ₘ κ) := by
  intro ζ μ t Z W D hfc hce hWM hDM
  have hhi := high_forget ν κ Γ
  let fhi := fun z : Ω => F (z.1,z.2.1)
  have hfhi : MemLp fhi 2 μ := hF.comp_measurePreserving hhi
  have hu : (∫ z, ‖fhi z‖^2 ∂μ) = ∫ z, ‖F z‖^2 ∂ν ⊗ₘ κ := by
    let H : Ω→S := fun z => (z.1,z.2.1)
    have hMap : μ.map H = ν ⊗ₘ κ := hhi.map_eq
    rw [←hMap]
    exact (integral_map hhi.measurable.aemeasurable (hm.norm.pow 2).aestronglyMeasurable).symm
  let E₀ := ∫ z, ‖F z‖^2 ∂ν ⊗ₘ κ
  have hW : ∀ᵐ p ∂ζ, Integrable (fun z => W (p,z)) μ ∧ (∫ z, W (p,z) ∂μ) ≤ E₀ := by
    filter_upwards [hce] with p hCE
    have hobs : Measurable (observedPair (E:=X) (t p)) := by unfold observedPair; fun_prop
    have hZ : Measurable (Z p) := measurable_fst.prodMk (hobs.comp measurable_snd)
    have hm' := hZ.comap_le
    let m := (inferInstance : MeasurableSpace S).comap (Z p)
    change μ[fhi | m] =ᵐ[μ] fun z => f p (Z p z) at hCE
    have hC : MemLp (fun z => f p (Z p z)) 2 μ := (memLp_condExp hm' hfhi).ae_eq hCE
    refine ⟨hC.integrable_norm_pow (p:=2) (by norm_num),?_⟩
    have he := hCE.mono fun z hz => congrArg (fun y : Y => ‖y‖^2) hz
    have hpy := integral_sq_norm_sub_condExp hm' hfhi
    have hnn : 0 ≤ ∫ z, ‖fhi z-μ[fhi | m] z‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    change (∫ z, ‖f p (Z p z)‖^2 ∂μ) ≤ _
    rw [←integral_congr_ae he]
    change (∫ z, ‖μ[fhi | m] z‖^2 ∂μ) ≤ _
    change (∫ z, ‖μ[fhi | m] z‖^2 ∂μ) ≤ ∫ z, ‖F z‖^2 ∂ν ⊗ₘ κ
    rw [←hu]
    linarith only [hpy,hnn]
  have hM : AEStronglyMeasurable (fun p => ∫ z, W (p,z) ∂μ) ζ := hWM.integral_prod_right'
  have hI : Integrable (fun p => ∫ z, W (p,z) ∂μ) ζ :=
    (integrable_const E₀).mono' hM (hW.mono fun p hp => by
      rw [Real.norm_of_nonneg (integral_nonneg (fun z => sq_nonneg ‖f p (Z p z)‖))]
      exact hp.2)
  have hWI : Integrable W (ζ.prod μ) := (integrable_prod_iff hWM).2 ⟨hW.mono fun _ hp => hp.1, by
    simpa only [W,Real.norm_of_nonneg (sq_nonneg _)] using hI⟩
  have hWcap : (∫ s, W s ∂ζ.prod μ) ≤ E₀ := by
    rw [integral_prod W hWI]
    refine (integral_mono_ae hI (integrable_const E₀) (hW.mono fun _ hp => hp.2)).trans_eq ?_
    rw [integral_const]
    have hmass : ζ.real Set.univ=1 := by simp [ζ, Measure.real, Real.volume_Icc]
    rw [hmass,one_smul]
  have htraw := VisitGeneralRawDerivativeEnergy.raw_shifted_derivative_integrable ν κ F hm hF wg htM
  have ht : ∀ᵐ p ∂ζ, 0<t p := (ae_restrict_mem measurableSet_Icc).mono (fun p hp =>
    (attenuation wg hp).1)
  have heD : ∀ᵐ p ∂ζ, ∀ᵐ q ∂μ, D (p,q) = VisitGeneralRawDerivativeEnergy.rawDerivativeEnergy κ F t (p,q) := by
    filter_upwards [hfc,hce,ht] with p hcont hCE htp
    have e := VisitGeneralActualEasyRead.generic_projection_derivative ν κ F (f p) hm (hF.integrable (by norm_num)) t p htp hcont hCE
    filter_upwards [e] with q hq
    change (∑ i, ‖fderiv ℝ (fun o => f p (q.1,o)) (Z p q).2 (EuclideanSpace.basisFun I ℝ i)‖^2) = _
    rw [hq,hsSq_basis]
    rfl
  have hRawM : Measurable (VisitGeneralRawDerivativeEnergy.rawDerivativeEnergy κ F t) := by
    obtain ⟨hM, _⟩ := VisitGeneralRawDerivativeEnergy.raw_energy_identity ν κ F hm (hF.integrable (by norm_num)) t htM ζ
    have he (s : ℝ×Ω) : (ENNReal.ofReal (2*VisitGeneralRawDerivativeEnergy.rawDerivativeEnergy κ F t s)).toReal / 2 =
        VisitGeneralRawDerivativeEnergy.rawDerivativeEnergy κ F t s := by
      have hn : 0 ≤ VisitGeneralRawDerivativeEnergy.rawDerivativeEnergy κ F t s := GaussianHilbertSchmidt.hsSq_nonneg _
      rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0:ℝ)≤2) hn)]
      ring
    have eq : (fun s : ℝ×Ω => (ENNReal.ofReal (2*VisitGeneralRawDerivativeEnergy.rawDerivativeEnergy κ F t s)).toReal/2) =
        VisitGeneralRawDerivativeEnergy.rawDerivativeEnergy κ F t := funext he
    exact eq ▸ (hM.ennreal_toReal.div_const 2)
  have hDa : D =ᵐ[ζ.prod μ] VisitGeneralRawDerivativeEnergy.rawDerivativeEnergy κ F t :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hDM hRawM)).2 heD
  have hDI : Integrable D (ζ.prod μ) := htraw.1.congr hDa.symm
  refine ⟨hWI,hDI,?_⟩
  rw [integral_add (hWI.const_mul _) hDI,integral_const_mul,integral_congr_ae hDa]
  calc
    _ ≤ (1+4*R)*E₀+v^2/m/2*E₀ := add_le_add (mul_le_mul_of_nonneg_left hWcap (by linarith)) htraw.2
    _ = _ := by dsimp [E₀]; ring
end
end ColdStartV13.VisitGeneralHardProjectionPrice
#print axioms ColdStartV13.VisitGeneralHardProjectionPrice.actual_projected_value_and_jac
