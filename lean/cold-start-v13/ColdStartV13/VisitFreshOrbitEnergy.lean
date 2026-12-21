import ColdStartV13.VisitFreshInvariantWork
open private inner_integrable from ColdStartV13.KineticRefreshCurrent
open Set Filter MeasureTheory ProbabilityTheory Real
open scoped ContDiff
namespace ColdStartV13.VisitFreshOrbitEnergy
open ColdStartV13.VisitFreshAutonomy ColdStartV13.VisitFreshActualSkew
noncomputable section
variable {W H : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
private local instance : CompleteSpace W := FiniteDimensional.complete ℝ W
/-- The actual two signed-work factors from the mark table and genuine fit
are all the integrability needed. In particular there is no separate price
for the entire gradient of either the exact or the fitted field. -/
theorem signed (γ : Measure W) [IsProbabilityMeasure γ] (V : W→W) (hV : ContDiff ℝ 1 V)
    (Ψ : ℝ→W→W) (h0 : ∀ z,Ψ 0 z=z)
    (hJ : ContinuousOn (fun p : ℝ×W=>Ψ p.1 p.2) (Icc (0:ℝ) 1 ×ˢ univ))
    (hprev : ∀ t∈Icc (0:ℝ) 1, γ.map (Ψ t)=γ ∧ ContDiff ℝ 1 (Ψ t) ∧
      ∀ z, HasDerivAt (fun u=>Ψ u z) (V (Ψ t z)) t ∧
        fderiv ℝ (Ψ t) z (V z)=V (Ψ t z))
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (χ Φ dΦ : W→H)
    (hχ : ContDiff ℝ 1 χ) (hΦ : ContDiff ℝ 2 Φ) (hdΦ : ContDiff ℝ 1 dΦ) :
    let P := χ ∘ Ψ t
    let dP := fun a=>fderiv ℝ χ (Ψ t a) (V (Ψ t a))
    let D := fun a=>Φ a-P a
    let dD := fun a=>dΦ a-dP a
    let Δ := fun a=>dΦ a-fderiv ℝ Φ a (V a)
    (∀ z, HasDerivAt (fun u=>χ (Ψ u z)) (dP z) t) ∧
    (∀ a, Δ a=dD a-fderiv ℝ D a (V a)) ∧
    (MemLp Δ 2 γ → MemLp dD 2 γ → MemLp D 2 γ → MemLp (fun a=>fderiv ℝ Δ a (V a)) 2 γ →
     (∫ a, ‖Δ a‖^2 ∂γ) ≤ sqrt (∫ a,‖Δ a‖^2 ∂γ)*sqrt (∫ a,‖dD a‖^2 ∂γ)
       +sqrt (∫ a,‖D a‖^2 ∂γ)*sqrt (∫ a,‖fderiv ℝ Δ a (V a)‖^2 ∂γ)) := by
  intro P dP D dD Δ
  obtain ⟨_,hC,hA⟩ := hprev t ht
  have ha (a) : Δ a=dD a-fderiv ℝ D a (V a) :=
    residual V (Ψ t) χ Φ dΦ a (hC.differentiable one_ne_zero _) (hχ.differentiable one_ne_zero _)
      (hΦ.differentiable (by norm_num) _) (hA a).2
  refine ⟨fun z=>(hχ.differentiable one_ne_zero (Ψ t z)).hasFDerivAt.comp_hasDerivAt t (hA z).1, ha,?_⟩
  intro hΔ2 hd2 hD2 hVΔ
  have hD : ContDiff ℝ 1 D := (hΦ.of_le (by norm_num : (1:ℕ∞ω)≤2)).sub (hχ.comp hC)
  have hΔ : ContDiff ℝ 1 Δ := hdΦ.sub ((hΦ.fderiv_right (m:=1) (by norm_num)).clm_apply hV)
  let g := fun a=>inner ℝ (D a) (Δ a)
  have hg : ContDiff ℝ 1 g := hD.inner ℝ hΔ
  have hp (a : W) : fderiv ℝ g a (V a) =
      inner ℝ (Δ a) (dD a)+inner ℝ (D a) (fderiv ℝ Δ a (V a))-‖Δ a‖^2 := by
    have he : fderiv ℝ D a (V a)=dD a-Δ a := by rw [ha a];abel
    rw [show fderiv ℝ g a (V a)=_ from fderiv_inner_apply ℝ (hD.differentiable one_ne_zero a) (hΔ.differentiable one_ne_zero a) (V a),he]
    simp only [inner_sub_left,real_inner_self_eq_norm_sq]
    rw [real_inner_comm (dD a) (Δ a)]
    ring
  have hi1 := inner_integrable γ hΔ2 hd2
  have hi2 := inner_integrable γ hD2 hVΔ
  have hi3 : Integrable (fun a=>‖Δ a‖^2) γ := hΔ2.integrable_norm_pow (by norm_num)
  have hG : Integrable (fun a=>fderiv ℝ g a (V a)) γ := by
    simp_rw [hp]
    exact (hi1.add hi2).sub hi3
  have hz := VisitFreshInvariantWork.work γ V hV.continuous Ψ h0 hJ
    (fun u hu=>⟨(hprev u hu).2.1.continuous.measurable,(hprev u hu).1⟩)
    (fun u hu z=>((hprev u hu).2.2 z).1) g hg (inner_integrable γ hD2 hΔ2) hG
  simp_rw [hp] at hz
  rw [integral_sub (show Integrable (fun a=> inner ℝ (Δ a) (dD a)+inner ℝ (D a) (fderiv ℝ Δ a (V a))) γ from hi1.add hi2) hi3,integral_add hi1 hi2] at hz
  have he : (∫ a, ‖Δ a‖^2 ∂γ)= (∫ a,inner ℝ (Δ a) (dD a) ∂γ) + ∫ a,inner ℝ (D a) (fderiv ℝ Δ a (V a)) ∂γ := by linarith
  exact he.le.trans (add_le_add (work_le γ hΔ2 hd2) (work_le γ hD2 hVΔ))
#print axioms signed
end
end ColdStartV13.VisitFreshOrbitEnergy
