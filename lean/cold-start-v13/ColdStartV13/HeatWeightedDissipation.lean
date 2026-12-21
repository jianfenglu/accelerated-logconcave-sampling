import ColdStartV13.StandardAxiomAudit
import ColdStartV13.HeatDissipationSpatial
import ColdStartV13.HeatLagrangianDerivative
import ColdStartV13.HeatProbabilityTransport

/-! Interior reverse-heat weighted dissipation for the actual heat-flow
pushforward and the true backward Gaussian semigroup. -/
namespace ColdStartV13.HeatWeightedDissipation
open Set Filter Topology MeasureTheory InnerProductSpace
open ColdStartV13.RelativeDeBruijn
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.HeatWeakMovingTest
open ColdStartV13.GibbsCurvature ColdStartV13.HeatFlowVelocity ColdStartV13.HeatFlowPulledHJ
open ColdStartV13.TransportFromLSI ColdStartV13.HopfLaxGeometry
open ColdStartV13.BoundedBackwardHeat ColdStartV13.BoundedHeatPDE ColdStartV13.BoundedHeatBounds
open ColdStartV13.HeatDissipationSpatial ColdStartV13.HeatLagrangianDerivative
open scoped Laplacian NNReal BoundedContinuousFunction
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private theorem exp_two_lip {M u v : ℝ} (hu : |u| ≤ M) (hv : |v| ≤ M) :
    ‖Real.exp (2*u)-Real.exp (2*v)‖ ≤ (2*Real.exp (2*M))*‖u-v‖ := by
  refine (convex_Icc (-M) M).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => ((hasDerivAt_id' z).const_mul 2).exp.hasDerivWithinAt) (fun z hz => ?_)
    (abs_le.mp hv) (abs_le.mp hu)
  rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,mul_one,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hz.2])) (by norm_num)).trans_eq (mul_comm _ _)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gradient_cross_square (ψ g : E → ℝ) (y : E) :
    ‖gradient g y + g y • gradient ψ y‖^2 = ‖fderiv ℝ g y‖^2 +
      2*g y*fderiv ℝ ψ y (gradient g y) + g y^2*‖fderiv ℝ ψ y‖^2 := by
  rw [norm_add_sq_real,inner_smul_right,norm_smul,← (toDual ℝ E).norm_map (gradient g y),
    ← (toDual ℝ E).norm_map (gradient ψ y),toDual_gradient,toDual_gradient]
  rw [← toDual_gradient (f:=ψ) (x:=y)]
  have h : inner ℝ (gradient g y) (gradient ψ y) =
      (toDual ℝ E (gradient ψ y)) (gradient g y) := real_inner_comm _ _
  rw [h]
  rw [mul_pow,Real.norm_eq_abs,sq_abs]
  ring

set_option maxHeartbeats 1500000 in
/-- The actual interior integral dissipation inequality in v13. The
bounded terminal test is arbitrary, so the manuscript's exponential
terminal test is a specialization of this stronger calculation. -/
theorem weighted_reverse_heat_dissipation {U : E → ℝ}
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (T : ℝ → E ≃ E) (φ h : E →ᵇ ℝ) {b s : ℝ} (hs : s ∈ Ioo 0 b)
    (hTco : ∀ u ∈ Ioo 0 b, Continuous (T u : E → E))
    (hwco : Continuous (heatVelocity U s))
    (hT : ∀ u ∈ Ioo 0 b, ∀ x, HasDerivAt (fun τ => T τ x) (heatVelocity U u (T u x)) u)
    (hTi : LipschitzWith 1 (T s).symm)
    (hmap : Measure.map (T s) (gibbs U) = heatLaw (gibbs U) s)
    (M : E → ℝ) (hM : Integrable M (gibbs U)) (hM0 : ∀ x, 0 ≤ M x)
    (hvel : ∀ u ∈ Ioo 0 b, ∀ x, ‖heatVelocity U u (T u x)‖ ≤ M x) :
    let ψ := hopfLaxAt φ (b-s) ∘ (T s).symm
    let g := applyHeat h (b-s)
    let D := ∫ x, lagrangianRate T (heatVelocity U) φ h b s x ∂gibbs U
    HasDerivAt (fun u => ∫ x, lagrangianIntegrand T φ h b u x ∂gibbs U) D s ∧
      (∫ y, Real.exp (2*ψ y)*‖gradient g y+g y • gradient ψ y‖^2 ∂heatLaw (gibbs U) s) ≤ D := by
  intro ψ g
  let q := gibbs U
  let ν := heatLaw q s
  let w := heatVelocity U s
  let : IsProbabilityMeasure q := gibbs_probability hi
  let : IsProbabilityMeasure ν := HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  have hmap' : Measure.map (T s) q = ν := hmap
  have hq : q ≪ volume := tilted_absolutelyContinuous _ _
  have hν : ν ≪ volume := by
    rw [show ν = densityLaw volume (density q s) from heatLaw_eq_densityLaw q hs.1]
    exact withDensity_absolutelyContinuous _ _
  have hTm : Measurable (T s) := (hTco s hs).measurable
  have hr := sub_pos.mpr hs.2
  obtain ⟨L,hL⟩ := hopfLax_spatial_lipschitz φ hr
  have hψL : LipschitzWith L ψ := (hL.comp hTi).weaken (by simp)
  have hψb (y : E) : |ψ y| ≤ ‖φ‖ := abs_le.mpr (hopfLax_bounds φ hr ((T s).symm y))
  have hg : ContDiff ℝ 2 g := applyHeat_spatial_contDiff h hr
  obtain ⟨C,hC,hCb⟩ := bounded_heat_jet_window h hr le_rfl
  have hgD (y : E) : ‖fderiv ℝ g y‖ ≤ C := (hCb (b-s) ⟨le_rfl,le_rfl⟩ y).1
  have hgL : LipschitzWith ⟨C,hC⟩ g := lipschitzWith_of_nnnorm_fderiv_le
    (hg.differentiable (by norm_num)) (fun y => hgD y)
  have hgB (y : E) : ‖g y‖ ≤ ‖h‖ := norm_applyHeat_le h _ _
  have hgLap (y : E) : ‖(Δ g) y‖ ≤ (Module.finrank ℝ E:ℝ)*C := (hCb (b-s) ⟨le_rfl,le_rfl⟩ y).2.2
  let A := fun y => Real.exp (2*ψ y)
  let B := Real.exp (2*‖φ‖)
  have hAB (y : E) : ‖A y‖ ≤ B := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hψb y)) (by norm_num))
  have hAC : Continuous A := Real.continuous_exp.comp ((continuous_const (y:=(2:ℝ))).mul hψL.continuous)
  let F : E →ᵇ ℝ := ⟨⟨fun y => A y*g y,hAC.mul hg.continuous⟩, 2*B*‖h‖,fun x y => by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by
      rw [norm_mul,norm_mul]
      nlinarith only [mul_le_mul (hAB x) (hgB x) (norm_nonneg _) (Real.exp_pos _).le,
        mul_le_mul (hAB y) (hgB y) (norm_nonneg _) (Real.exp_pos _).le])⟩
  have hFB (y : E) : ‖F y‖ ≤ B*‖h‖ := by
    change ‖A y * g y‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hAB y) (hgB y) (norm_nonneg _) (Real.exp_pos _).le
  let LF := 2*B*(L:ℝ)*‖h‖+B*C
  have hLF : 0 ≤ LF := by dsimp [LF,B]; positivity
  have hFL : LipschitzWith ⟨LF,hLF⟩ F := by
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    simp only [dist_eq_norm]
    change ‖A y*g y-A z*g z‖ ≤ LF*‖y-z‖
    rw [show A y*g y-A z*g z = (A y-A z)*g y + A z*(g y-g z) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    have hh := exp_two_lip (hψb y) (hψb z)
    have hdist := hψL.dist_le_mul y z
    rw [dist_eq_norm,dist_eq_norm] at hdist
    have hA := hh.trans (mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ 2*B))
    have hgdist := hgL.dist_le_mul y z
    rw [dist_eq_norm,dist_eq_norm] at hgdist
    change ‖g y-g z‖ ≤ C*‖y-z‖ at hgdist
    refine (add_le_add (mul_le_mul hA (hgB y) (norm_nonneg _) (by positivity))
      (mul_le_mul (hAB z) hgdist (norm_nonneg _) (Real.exp_pos _).le)).trans_eq ?_
    dsimp [LF]
    ring
  have hemap (x : E) : ψ (T s x) = hopfLaxAt φ (b-s) x := by
    change hopfLaxAt φ (b-s) ((T s).symm (T s x)) = _
    rw [Equiv.symm_apply_apply]
  obtain ⟨hI,hDeriv⟩ := lagrangian_hasDerivAt q hq T (heatVelocity U) φ h hs hTco hwco hT
    M hM hM0 hvel
  refine ⟨hDeriv,?_⟩
  let S := fun y => A y * ‖gradient g y + g y • gradient ψ y‖^2
  let P₁ := fun x => A (T s x)*‖fderiv ℝ (hopfLaxAt φ (b-s)) x‖^2*g (T s x)^2
  let P₂ := fun y => F y*(-(Δ g) y)
  let P₃ := fun y => 2*F y*fderiv ℝ g y (w y)
  let P₄ := fun y => fderiv ℝ F y (gradient g y)
  have hgC : Continuous (gradient g) := by
    exact (toDual ℝ E).symm.continuous.comp (hg.fderiv_right (m:=0) (by norm_num)).continuous
  have hLapC : Continuous (Δ g) := by
    let c := stdOrthonormalBasis ℝ E
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g c]
    exact continuous_finsetSum _ fun _ _ =>
      Continuous.eval (hg.continuous_iteratedFDeriv (by norm_num)) continuous_const
  have hP₁m : Measurable P₁ :=
    (((hAC.comp (hTco s hs)).measurable.mul
      ((measurable_fderiv ℝ (hopfLaxAt φ (b-s))).norm.pow_const 2)).mul
      ((hg.continuous.comp (hTco s hs)).measurable.pow_const 2))
  have hP₂c : Continuous P₂ := F.continuous.mul hLapC.neg
  have hP₃c : Continuous P₃ := ((continuous_const (y:=(2:ℝ))).mul F.continuous).mul
    ((hg.fderiv_right (m:=0) (by norm_num)).continuous.clm_apply hwco)
  have hP₄m : Measurable P₄ := by
    let A' := fun y => (fderiv ℝ F y,gradient g y)
    have hc : Continuous (fun z : (E →L[ℝ] ℝ)×E => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    exact hc.measurable.comp ((measurable_fderiv ℝ F).prodMk hgC.measurable)
  have hP₁I : Integrable P₁ q := by
    refine Integrable.of_bound hP₁m.aestronglyMeasurable (B*(L:ℝ)^2*‖h‖^2)
      (Filter.Eventually.of_forall fun x => ?_)
    change ‖A (T s x)*‖fderiv ℝ (hopfLaxAt φ (b-s)) x‖^2*g (T s x)^2‖ ≤ _
    rw [norm_mul,norm_mul,norm_pow,norm_pow,Real.norm_of_nonneg (norm_nonneg _)]
    exact mul_le_mul (mul_le_mul (hAB _) (pow_le_pow_left₀ (norm_nonneg _)
      (norm_fderiv_le_of_lipschitz ℝ hL) 2) (sq_nonneg _) (Real.exp_pos _).le)
      (pow_le_pow_left₀ (norm_nonneg _) (hgB _) 2) (sq_nonneg _) (by positivity)
  have hP₂I : Integrable P₂ ν := by
    refine Integrable.of_bound hP₂c.aestronglyMeasurable (B*‖h‖*((Module.finrank ℝ E:ℝ)*C))
      (Filter.Eventually.of_forall fun y => ?_)
    exact (norm_mul (F y) _).le.trans (mul_le_mul (hFB y)
      (by simpa only [norm_neg] using hgLap y) (norm_nonneg _) (by positivity))
  have hP₃I' : Integrable (P₃ ∘ T s) q := by
    refine (hM.const_mul (2*(B*‖h‖)*C)).mono'
      (hP₃c.comp (hTco s hs)).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    change ‖2*F (T s x)*fderiv ℝ g (T s x) (w (T s x))‖ ≤ _
    simp only [norm_mul,Real.norm_ofNat]
    have hG' := ((fderiv ℝ g (T s x)).le_opNorm _).trans
      (mul_le_mul (hgD _) (hvel s hs x) (norm_nonneg _) hC)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hFB _) (by norm_num : (0:ℝ) ≤ 2)) hG'
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hP₃I : Integrable P₃ ν := by
    rw [← hmap']
    exact (integrable_map_measure hP₃c.aestronglyMeasurable hTm.aemeasurable).mpr hP₃I'
  have hP₄I : Integrable P₄ ν := by
    refine Integrable.of_bound hP₄m.aestronglyMeasurable (LF*C)
      (Filter.Eventually.of_forall fun y => ?_)
    refine ((fderiv ℝ F y).le_opNorm _).trans (mul_le_mul
      (norm_fderiv_le_of_lipschitz ℝ hFL) ?_ (norm_nonneg _) hLF)
    rw [← (toDual ℝ E).norm_map (gradient g y),toDual_gradient]
    exact hgD y
  have hSp : (∫ y, P₂ y ∂ν)+(∫ y, P₃ y ∂ν) = ∫ y, P₄ y ∂ν := by
    have He := heat_velocity_laplacian_cancel hi F h hFL hs.1 hr
    simp only at He
    change (∫ y, P₂ y ∂heatLaw q s)+(∫ y, P₃ y ∂heatLaw q s) = ∫ y, P₄ y ∂heatLaw q s
    simp_rw [integral_heatLaw_eq q hs.1]
    unfold P₂ P₃ P₄ w
    have h₁ (x : E) : density q s x*(F x*(-(Δ g) x)) = F x*(density q s x*(-(Δ g) x)) := by ring
    have h₂ (x : E) : density q s x*(2*F x*fderiv ℝ g x (heatVelocity U s x)) =
        2*F x*density q s x*fderiv ℝ g x (heatVelocity U s x) := by ring
    simp only [h₁,h₂]
    exact He
  have hsplit (x : E) : lagrangianRate T (heatVelocity U) φ h b s x =
      P₁ x+P₂ (T s x)+P₃ (T s x) := by
    simp only [P₁,P₂,P₃,lagrangianRate,w,F,BoundedContinuousFunction.coe_mk,g]
    unfold A
    rw [hemap]
    ring
  have hP₂I' : Integrable (P₂ ∘ T s) q :=
    (integrable_map_measure hP₂c.aestronglyMeasurable hTm.aemeasurable).mp (by rwa [hmap])
  have hP₄I' : Integrable (P₄ ∘ T s) q :=
    (integrable_map_measure hP₄m.aestronglyMeasurable hTm.aemeasurable).mp (by rwa [hmap])
  have hRate :
      (∫ x, lagrangianRate T (heatVelocity U) φ h b s x ∂q) =
      (∫ x, P₁ x ∂q)+(∫ x, P₄ (T s x) ∂q) := by
    simp_rw [hsplit]
    change (∫ x, (P₁+(P₂ ∘ T s)+(P₃ ∘ T s)) x ∂q) =
      (∫ x, P₁ x ∂q)+(∫ x, (P₄ ∘ T s) x ∂q)
    have H₁ : (∫ x, (P₁+(P₂ ∘ T s)+(P₃ ∘ T s)) x ∂q) =
        (∫ x, (P₁+P₂ ∘ T s) x ∂q) + ∫ x, (P₃ ∘ T s) x ∂q :=
      integral_add (hP₁I.add hP₂I') hP₃I'
    have H₂ : (∫ x, (P₁+P₂ ∘ T s) x ∂q) =
        (∫ x, P₁ x ∂q)+(∫ x, (P₂ ∘ T s) x ∂q) := integral_add hP₁I hP₂I'
    rw [H₁,H₂,add_assoc]
    have tr (g : E → ℝ) (hg : Measurable g) :
        (∫ x, (g ∘ T s) x ∂q) = ∫ y, g y ∂ν := by
      rw [← hmap']
      exact (integral_map hTm.aemeasurable hg.aestronglyMeasurable).symm
    rw [tr P₂ hP₂c.measurable,tr P₃ hP₃c.measurable,tr P₄ hP₄m,hSp]
  have hS_m : Measurable S :=
    hAC.measurable.mul
      ((hgC.measurable.add (hg.continuous.measurable.smul
        ((toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ ψ)))).norm.pow_const 2)
  have hSI : Integrable S ν := by
    refine Integrable.of_bound hS_m.aestronglyMeasurable (B*(C+‖h‖*(L:ℝ))^2)
      (Filter.Eventually.of_forall fun y => ?_)
    have hN (f : E → ℝ) : ‖gradient f y‖ = ‖fderiv ℝ f y‖ := by
      rw [← (toDual ℝ E).norm_map (gradient f y),toDual_gradient]
    have hh : ‖gradient g y+g y • gradient ψ y‖ ≤ C+‖h‖*(L:ℝ) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [hN]; exact hgD y
      · rw [norm_smul,hN]
        exact mul_le_mul (hgB y) (norm_fderiv_le_of_lipschitz ℝ hψL) (norm_nonneg _) (norm_nonneg _)
    change ‖A y*‖gradient g y+g y • gradient ψ y‖^2‖ ≤ _
    rw [norm_mul,norm_pow,Real.norm_of_nonneg (norm_nonneg _)]
    exact mul_le_mul (hAB y) (pow_le_pow_left₀ (norm_nonneg _) hh _)
      (sq_nonneg _) (Real.exp_pos _).le
  have hSI' : Integrable (S ∘ T s) q :=
    (integrable_map_measure hS_m.aestronglyMeasurable hTm.aemeasurable).mp (by rwa [hmap])
  change (∫ y, S y ∂ν) ≤ ∫ x, lagrangianRate T (heatVelocity U) φ h b s x ∂q
  rw [hRate,← hmap',integral_map hTm.aemeasurable hS_m.aestronglyMeasurable]
  have HP : (∫ x, P₁ x+P₄ (T s x) ∂q) =
      (∫ x, P₁ x ∂q)+(∫ x, P₄ (T s x) ∂q) := integral_add hP₁I hP₄I'
  rw [← HP]
  refine integral_mono_ae hSI' (hP₁I.add hP₄I') ?_
  have hψAE : ∀ᵐ x ∂q, DifferentiableAt ℝ ψ (T s x) := by
    apply ae_of_ae_map hTm.aemeasurable
    rw [hmap']
    exact hν.ae_le (hψL.ae_differentiableAt (μ:=volume))
  filter_upwards [hψAE,hq.ae_le (hL.ae_differentiableAt (μ:=volume))] with x hψ hQ
  let y := T s x
  have hEng := pullback_spatial_energy_le φ (T s) hTi (b-s) x hQ
  have hFDeriv := ((hψ.hasFDerivAt.const_mul 2).exp).mul (hg.differentiable (by norm_num) y).hasFDerivAt
  have hF' : fderiv ℝ F y = A y • fderiv ℝ g y +
      g y • (A y • (2:ℝ) • fderiv ℝ ψ y) := hFDeriv.fderiv
  have hS' := gradient_cross_square ψ g y
  have hG : fderiv ℝ g y (gradient g y) = ‖fderiv ℝ g y‖^2 := by
    rw [← toDual_gradient (f:=g) (x:=y)]
    change inner ℝ (gradient g y) (gradient g y) = ‖toDual ℝ E (gradient g y)‖^2
    rw [(toDual ℝ E).norm_map,real_inner_self_eq_norm_sq]
  change S y ≤ P₁ x + P₄ y
  unfold S P₁ P₄
  rw [hS',hF']
  simp only [add_apply,smul_apply,smul_eq_mul,hG]
  have hEg : ‖fderiv ℝ ψ y‖^2 ≤ ‖fderiv ℝ (hopfLaxAt φ (b-s)) x‖^2 := hEng
  have hA0 : 0 ≤ A y := (Real.exp_pos _).le
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hEg (sq_nonneg (g y))) hA0
  change A y*(‖fderiv ℝ g y‖^2+2*g y*fderiv ℝ ψ y (gradient g y)+g y^2*‖fderiv ℝ ψ y‖^2) ≤
    A y*‖fderiv ℝ (hopfLaxAt φ (b-s)) x‖^2*g y^2+
      (A y*‖fderiv ℝ g y‖^2+g y*(A y*(2*fderiv ℝ ψ y (gradient g y))))
  nlinarith only [hh]

end
end ColdStartV13.HeatWeightedDissipation

#assert_standard_axioms ColdStartV13.HeatWeightedDissipation.weighted_reverse_heat_dissipation
#print axioms ColdStartV13.HeatWeightedDissipation.weighted_reverse_heat_dissipation
