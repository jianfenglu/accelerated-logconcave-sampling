import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808ZeroClockProduct
import ColdStartV13.VisitGaussianArrayLikelihood
import ColdStartV13.VisitRetainedKernelLaw
import ColdStartV13.VisitPositiveFibreScoreUniqueness
import ColdStartV13.ParametricRetainedLikelihood
import ColdStartV13.VisitFullMomentumHeatScore

/-! Identifying the actual old conditional zβ with the compact
literal likelihood gradient. This is fixed-p disintegration only;
it does not import or claim any unconditional score price. -/
namespace ColdStartV13.V0808OldMomentumIdentity
open Set Filter MeasureTheory ProbabilityTheory WithLp InnerProductSpace
open scoped ENNReal ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw observeMomentum)
open ColdStartV13.VisitRetainedKernelLaw (lowerMomentumKernel lowerMomentumKernel_apply retained_lower_measure_disintegration)
open ColdStartV13.VisitRetainedOUProjection (retainedRead)
open ColdStartV13.OUGradientBudget (observedPair observedPair_eq_ou)
open ColdStartV13.VisitGaussianArrayLikelihood (gaussian_pair_to_L2)
open ColdStartV13.VisitJointPhaseDensityPullback (map_density_pullback)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_contDiff stdDensity_pos stdGaussian_eq_densityLaw)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitFullMomentumHeatScore (normalizedMomentumScore)
open ColdStartV13.RetainedWarmLikelihood (ell ell_contDiff retainedLaw retainedLaw_eq_tilted_reference_density)
open ColdStartV13.ParametricRetainedLikelihood (parametric_ell_measurable)
open ColdStartV13.VisitPositiveFibreScoreUniqueness (proportional log_derivative)
open ColdStartV13.VisitAmbientGainPDE (mid)
open ColdStartV13.V0808ZeroClockProduct (momentum)
open ColdStartV13.VisitSparePhysical (precisionGain)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X
local notation "Γ" => stdGaussian X

private theorem read_ou {β : ℝ} (hβ : 0<β) (hβ₁ : β≤1) (z : S) :
    observedPair (-Real.log β) z=β • z.1+√(1-β^2) • z.2 := by
  let t := -Real.log β
  have ht : 0≤t := neg_nonneg.mpr (Real.log_nonpos hβ.le hβ₁)
  have hE : Real.exp (-t)=β := by simp [t,Real.exp_log hβ]
  have hE₂ : Real.exp (-2*t)=β^2 := by
    rw [show -2*t=(-t)+(-t) by ring,Real.exp_add,hE,pow_two]
  exact (observedPair_eq_ou ht z).trans (by rw [hE,hE₂])

theorem disintegration (Λ : Measure S) [IsProbabilityMeasure Λ] {β : ℝ}
    (hβ : 0<β) (hβ₁ : β≤1) :
    momentumObservedLaw Λ β (√(1-β^2))=
      Λ.fst ⊗ₘ lowerMomentumKernel Λ.condKernel (-Real.log β) := by
  let t := -Real.log β
  have hEq : observeMomentum β (√(1-β^2))=retainedRead (I:=Fin d) t := by
    funext w
    exact Prod.ext rfl (read_ou hβ hβ₁ (w.1.2,w.2)).symm
  have hh := retained_lower_measure_disintegration Λ.fst Λ.condKernel t
  rw [Λ.disintegrate Λ.condKernel] at hh
  exact (congrArg ((Λ.prod Γ).map) hEq).trans hh

private theorem relative_density (ν : Measure S) (k : Joint X→ℝ) (hk : Measurable k)
    (hν : ν.map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k) :
    ν=densityLaw ((Γ).prod Γ) (k ∘ WithLp.toLp 2) := by
  let T : S→Joint X := WithLp.toLp 2
  let U : Joint X→S := WithLp.ofLp
  let g : Joint X→ℝ≥0∞ := fun x=>ENNReal.ofReal (k x)
  have hT : Measurable T := WithLp.measurable_toLp 2 _
  have hU : Measurable U := WithLp.measurable_ofLp 2 _
  have hm : (densityLaw ((Γ).prod Γ) (k ∘ T)).map T=densityLaw (stdGaussian (Joint X)) k := by
    have h := map_density_pullback ((Γ).prod Γ) hT (show Measurable g from hk.ennreal_ofReal)
    rw [show ((Γ).prod Γ).map T=stdGaussian (Joint X) from gaussian_pair_to_L2] at h
    exact h
  have he := congrArg (fun m : Measure (Joint X)=>m.map U) (hν.trans hm.symm)
  rw [Measure.map_map hU hT,Measure.map_map hU hT,show U ∘ T=id from rfl,Measure.map_id,Measure.map_id] at he
  exact he

private theorem std_open : (stdGaussian (Space d)).IsOpenPosMeasure := by
  rw [stdGaussian_eq_densityLaw]
  unfold densityLaw
  have hM := (stdDensity_contDiff (E:=X)).continuous.measurable.ennreal_ofReal
  have hP : ∀ᵐ x : X ∂(volume : Measure X),ENNReal.ofReal (stdDensity x)≠0 :=
    ae_of_all _ (fun x=>(ENNReal.ofReal_pos.mpr (stdDensity_pos x)).ne')
  exact (withDensity_absolutelyContinuous' hM.aemeasurable hP).isOpenPosMeasure

theorem actual (Λ : Measure S) [IsProbabilityMeasure Λ] {p : ℝ} (hp : 10≤p)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)=
      densityLaw (stdGaussian (Joint X)) k) :
    let ν := momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))
    (fun y=>momentum k (precisionGain p) y)=ᵐ[ν]
      (fun y=>(toDual ℝ X).symm (normalizedMomentumScore (Λ.condKernel y.1) p y.2)) := by
  intro ν
  let β := precisionGain p
  obtain ⟨hβ,_,hβsq⟩ := precisionGain_bounds hp
  have hβ₁ : β≤1 := (sq_le_sq₀ hβ.le zero_le_one).mp (by simpa using hβsq)
  have hβlt : β^2<1 := by
    change (Real.sqrt (p/(1+p)))^2<1
    have hd : 0<1+p := by linarith
    rw [Real.sq_sqrt (div_nonneg (by linarith) hd.le)]
    exact (div_lt_one₀ hd).2 (by linarith)
  let K := lowerMomentumKernel Λ.condKernel (-Real.log β)
  let : IsMarkovKernel K := by
    constructor
    intro x
    change IsProbabilityMeasure (lowerMomentumKernel Λ.condKernel (-Real.log β) x)
    rw [lowerMomentumKernel_apply]
    have hm : Measurable (observedPair (E:=X) (-Real.log β)) := by unfold observedPair; fun_prop
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  let f : S→ℝ := k ∘ WithLp.toLp 2
  let g := fun y : S=>Real.exp (ell (Λ.condKernel y.1) β y.2)
  let : (stdGaussian X).IsOpenPosMeasure := std_open
  have hF : Continuous f := hk.continuous.comp (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.continuous
  have hG : Measurable g := (parametric_ell_measurable Λ.condKernel (measurable_const (a:=β))).exp
  have hK (x : X) : K x=(Γ).withDensity (fun y=>ENNReal.ofReal (g (x,y))) := by
    have he : K x=retainedLaw (Λ.condKernel x) β := by
      unfold K
      rw [lowerMomentumKernel_apply,retainedLaw]
      exact congrArg (((Λ.condKernel x).prod Γ).map) (funext (read_ou hβ hβ₁))
    rw [he,retainedLaw_eq_tilted_reference_density _ hβlt]
  have hD : ν=Λ.fst ⊗ₘ K := disintegration Λ hβ hβ₁
  have hh := proportional Γ Λ.fst Γ K f g hF.measurable hG
    (fun x=>hF.comp (continuous_const.prodMk continuous_id))
    (fun x=>Real.continuous_exp.comp (ell_contDiff (Λ.condKernel x) hβlt).continuous)
    (fun y=>hkP _) (fun y=>Real.exp_pos _) hK (hD.symm.trans (relative_density ν k hk.continuous.measurable hLaw))
  have hm : ν.fst=Λ.fst := by
    rw [hD]
    exact Measure.fst_compProd Λ.fst K
  rw [←hm] at hh
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hh] with y hy
  obtain ⟨b,hb,hbEq⟩ := hy
  have hLog : Real.log ∘ (fun u=>g (y.1,u))=ell (Λ.condKernel y.1) β := by
    funext u
    exact Real.log_exp _
  have hd : DifferentiableAt ℝ (Real.log ∘ (fun u=>g (y.1,u))) y.2 := by
    rw [hLog]
    exact (ell_contDiff (Λ.condKernel y.1) hβlt).differentiable (by norm_num) y.2
  have h := log_derivative (fun u=>f (y.1,u)) (fun u=>g (y.1,u))
    (fun _=>Real.exp_pos _) hb hbEq y.2 hd
  rw [hLog] at h
  have h' : fderiv ℝ (fun u=>mid k (y.1,u)) y.2=fderiv ℝ (ell (Λ.condKernel y.1) β) y.2 := h
  unfold momentum normalizedMomentumScore
  rw [h']

end
end ColdStartV13.V0808OldMomentumIdentity

#assert_standard_axioms ColdStartV13.V0808OldMomentumIdentity.disintegration
#print axioms ColdStartV13.V0808OldMomentumIdentity.disintegration
#assert_standard_axioms ColdStartV13.V0808OldMomentumIdentity.actual
#print axioms ColdStartV13.V0808OldMomentumIdentity.actual
