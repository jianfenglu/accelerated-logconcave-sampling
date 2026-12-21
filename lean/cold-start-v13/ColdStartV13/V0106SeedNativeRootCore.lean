import ColdStartV13.V0106SeedRootPrice
import ColdStartV13.V0106SeedCoercivity
import ColdStartV13.VisitGaussianPhysicalLeafPrice
import ColdStartV13.VisitCoefficientLocalCPrecision
import ColdStartV13.VisitImpulseNativeStaticRootPack
import ColdStartV13.ScheduledInitialCoordinates
import ColdStartV13.KineticCanonicalFisherHistoryCore
import ColdStartV13.ComparisonMomentStep
import ColdStartV13.V0106SeedPrior
import ColdStartV13.StandardAxiomAudit

namespace ColdStartV13.V0106SeedNativeRoot
open Set MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open VisitArrayConditioning ClockScheduledHstarPrice VisitImpulseNativeRootAvLog
open VisitImpulseNativeStaticRootPack
open ScheduledComparisonLaw ScheduledInitialCoordinates ComparisonTableBounds
open ComparisonTableTree InitialBlockCoordinates VisitRankOneGaussian
open VisitNativeAncestralDensity ExponentialSquareMoment GibbsCurvature ComparisonMomentStep
open ModerateInitializationBudget ModerateInitializationEntropy ModerateInitializationMoments
open ApproxLMCTransfer V0106NativeSourceEntropy VisitImpulseScheduledFibrePrice
open KineticCanonicalFisherHistory HeatPosteriorUpper ExactLMCMixing VisitSparePhysical
open VisitGaussianSupply ComparisonTableBounds VisitController VisitGrid
open scoped ENNReal NNReal
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace n d
local notation "γ" => stdGaussian X

theorem actual (C : Data d) (h0 : C.U 0=0) (hm : ∀x,C.U 0≤C.U x)
    (J₀ : X→L[ℝ]Y) (hJ : J₀.adjoint.comp J₀=ContinuousLinearMap.id ℝ X) :
    let μ := (γ).prod (stdGaussian Y)
    let raw := rootDefect C.frame (ref C) J₀
    let G := scaledPotential C.U C.a
    let I := ∫x:X,‖positionRelativeScore G x‖^2 ∂γ
    Integrable raw μ ∧ (∫z,raw z ∂μ)≤6000*C.a*I := by
  intro μ raw G I
  let F := C.frame
  let a : NNReal := ⟨C.a,C.pars.1.le⟩
  have a₀ : 0<a := by exact_mod_cast C.pars.1
  have hA : 90≤C.A := by have := C.hA;omega
  obtain ⟨hrow,ha⟩ := scheduled_root_residual_constants hA C.k16 (s:=C.s) rfl C.cut
  have hL : (F.lip:ℝ)=C.a := (VisitCoefficientLocalCPrecision.frame_price C).1
  have hRoot : (F.rootBound:ℝ)=rowBound C.p C.q := by
    unfold F Data.frame posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hA C.k16 (s:=C.s) rfl C.cut=hD
    rcases hD with ⟨_,_,_,_,_,_,_⟩
    rfl
  have hpar : (F.lip:ℝ)*F.rootBound≤7/8 := by rw [hL,hRoot];exact hrow
  have hF (r : ℝ) (hr : 0<r) (_ : r≤1) : ContDiff ℝ 1 (F.force r) :=
    (VisitImpulseScheduledFibrePrice.scheduled (r:=1) hA C.k16 rfl C.cut C.hk one_pos le_rfl C.hU C.hsc C.hlip C.x₀ C.hmode).2.1 r hr
  have hsmall := root_small hA C.k16 rfl C.cut C.hk C.hU C.hsc C.hlip C.x₀ C.hmode
  let : IsProbabilityMeasure (ref C) := prior_probability C
  obtain ⟨_,_,_,_,hi,_⟩ := VisitImpulseNativeStaticRootPack.actual F C.p1 hsmall hF (ref C) J₀ hJ μ
    (prod_hasMoment std_hasMoment std_hasMoment)
  have hLip : LipschitzWith 1 (gradient C.U) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    change ‖(toDual ℝ X).symm (fderiv ℝ C.U x) - (toDual ℝ X).symm (fderiv ℝ C.U y)‖ ≤ _
    rw [← map_sub, (toDual ℝ X).symm.norm_map]
    exact C.hlip x y
  obtain ⟨hD,hsc,hmode,hg,hlo,hhi⟩ := scaled_initial_assumptions C.hU.differentiable_one a₀ C.hk C.hsc hLip h0 hm
  have hI : Integrable (fun x=>Real.exp (-G x)) volume := scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode)
  have hd : (d:ℝ)≤4*I := by
    have base := V0106SeedCoercivity.actual (E:=X) (F:=G) (a:=a) hD ha
      (div_pos C.pars.1 (zero_lt_one.trans_le C.hk)) hsc hmode hg
    have hrank : (Module.finrank ℝ X:ℝ)=(d:ℝ) := by rw [finrank_euclideanSpace_fin]
    rw [hrank] at base
    exact base
  have hOrg (i:Clock C.p) : ‖F.force (rootRadius C.p i) 0‖≤2*(F.lip:ℝ)*Real.sqrt (Module.finrank ℝ X:ℝ) := by
    rw [hL,finrank_euclideanSpace_fin]
    simpa only [norm_zero,zero_add] using (VisitGaussianPhysicalLeafPrice.pointwise_both C hm
      (rootRadius_bounds C.p i).1 (rootRadius_bounds C.p i).2 (0:X) 0).1
  let g := fun z:X×Y=>‖z.1‖^2+‖J₀.adjoint z.2‖^2+(d:ℝ)
  have hp (z:X×Y) : raw z≤500*C.a*g z := by
    have hG0 (x:X) : 0≤G x := by
      change 0≤C.U (Real.sqrt C.a • x)
      simpa only [h0] using hm (Real.sqrt C.a • x)
    have hGj (x:X) : G x≤(F.lip:ℝ)*‖x‖^2/2 := by
      rw [hL]
      have hh := hhi x
      change G x≤C.a/2*‖x‖^2 at hh
      linarith
    change rootDefect F (gibbs G) J₀ z≤500*C.a*(‖z.1‖^2+‖J₀.adjoint z.2‖^2+(d:ℝ))
    dsimp only [rootDefect,VisitImpulseInitialBlockRN.defect]
    simpa only [hL,finrank_euclideanSpace_fin] using V0106SeedRootPrice.point (E:=X) (G:=G) F C.p1 hF hpar
      (hL.trans_le ha) hOrg hD.continuous hI hG0 hGj z.1 (J₀.adjoint z.2)
  have hx := stdGaussian_squared_norm (E:=X)
  have hπ : MeasurePreserving J₀.adjoint (stdGaussian Y) γ :=
    ⟨J₀.adjoint.continuous.measurable,projection_stdGaussian J₀ hJ⟩
  let h := fun x:X=>‖x‖^2
  have hxm : Measurable h := by unfold h;fun_prop
  have hxJ : Integrable (fun y:Y=>‖J₀.adjoint y‖^2) (stdGaussian Y) := hπ.integrable_comp_of_integrable hx.1
  have ez : (∫y:Y,‖J₀.adjoint y‖^2 ∂stdGaussian Y)=(d:ℝ) := by
    rw [←integral_map hπ.measurable.aemeasurable hxm.aestronglyMeasurable,hπ.map_eq,hx.2,finrank_euclideanSpace_fin]
  have hgI : Integrable g μ :=
    ((hx.1.comp_fst (ν:=stdGaussian Y)).add (hxJ.comp_snd (μ:=γ))).add (integrable_const _)
  have eg := integral_mono hi (hgI.const_mul (500*C.a)) hp
  change (∫z,raw z ∂μ)≤∫z,500*C.a*g z ∂μ at eg
  rw [integral_const_mul] at eg
  let gx : X×Y→ℝ := fun z=>‖z.1‖^2
  let gy : X×Y→ℝ := fun z=>‖J₀.adjoint z.2‖^2
  have ix : Integrable gx μ := hx.1.comp_fst (ν:=stdGaussian Y)
  have iy : Integrable gy μ := hxJ.comp_snd (μ:=γ)
  have ex : (∫z,gx z ∂μ)=(d:ℝ) := by
    change (∫z:X×Y,(fun x:X=>‖x‖^2) z.1 ∂(γ).prod (stdGaussian Y))=_
    exact (integral_fun_fst (μ:=γ) (ν:=stdGaussian Y) (fun x:X=>‖x‖^2)).trans
      (by rw [probReal_univ,one_smul,hx.2,finrank_euclideanSpace_fin])
  have ey : (∫z,gy z ∂μ)=(d:ℝ) := by
    change (∫z:X×Y,(fun y:Y=>‖J₀.adjoint y‖^2) z.2 ∂(γ).prod (stdGaussian Y))=_
    exact (integral_fun_snd (μ:=γ) (ν:=stdGaussian Y) (fun y:Y=>‖J₀.adjoint y‖^2)).trans
      (by rw [probReal_univ,one_smul,ez])
  have he : (∫z,g z ∂μ)=3*d := by
    change (∫z,(gx z+gy z)+(d:ℝ) ∂μ)=3*(d:ℝ)
    rw [integral_add (f:=fun z=>gx z+gy z) (g:=fun _=>(d:ℝ)) (ix.add iy) (integrable_const _),
      integral_add ix iy,ex,ey,integral_const,probReal_univ,one_smul]
    ring
  rw [he] at eg
  exact ⟨hi,by nlinarith only [eg,mul_le_mul_of_nonneg_left hd C.pars.1.le]⟩


end
end ColdStartV13.V0106SeedNativeRoot
#assert_standard_axioms ColdStartV13.V0106SeedNativeRoot.actual

