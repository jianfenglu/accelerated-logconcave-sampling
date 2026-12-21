import ColdStartV13.VisitCoefficientLocalVelocityPrice

namespace ColdStartV13.VisitCoefficientNativeThetaMean
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.GainSkewScalar
open ColdStartV13.VisitFreshFittedClock ColdStartV13.VisitCoefficientZeroSkewOrbit
open ColdStartV13.VisitCoefficientLocalZeroVelocity ColdStartV13.VisitCoefficientLocalVelocityPrice
open ColdStartV13.VisitCoefficientLocalZeroFibre
open scoped ContDiff ENNReal
noncomputable section
variable {d:ℕ}
local notation "E" => V (Fin d)
local notation "Z" => E×E
local notation "Γ" => Measure.prod (stdGaussian E) (stdGaussian E)

/-- Actual local entropy-clock observation, not a reference derivative or
an extra fitted variable. Both coordinates and either terminal flag. -/
def dotTheta (C:Data d) (u:C.ClockChoice) (i:Root C.p) (a:Prefix C.p C.H)
    (term b:Bool) (x:E) (z:Z):E:=
  let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
  deriv (fun v=>clock b term C.frame hr.1 hr.2 x v z) (u i a)

theorem rows (C:Data d) (u:C.ClockChoice) (i:Root C.p) (a:Prefix C.p C.H)
    (term:Bool) (x:E) (b:Bool):
    MemLp (Δ C u i a term b x) 2 Γ ∧ Integrable (dotTheta C u i a term b x) Γ ∧
    ‖∫z,dotTheta C u i a term b x z ∂Γ‖^2≤∫z,‖Δ C u i a term b x z‖^2 ∂Γ:=by
  let r:=radius C.q i.val (List.ofFn a.2)
  let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
  let g:=endpoint (C.q^2)
  let μ:=gibbs (scaledPotential C.U C.a)
  let t:ℝ:=u i a
  let Φ:=clock b term C.frame hr.1 hr.2 x
  let v:=velocity C x hr.1 hr.2
  have hA:90≤C.A:=by have:=C.hA;omega
  obtain ⟨S,φ,hφ,hS,Ψ,_,H⟩:=VisitFreshSignedEndpoint.actual hA C.k16 rfl C.cut C.hk hr.1 hr.2
    C.hU C.hsc C.hlip C.x₀ C.hmode x
  obtain ⟨hM,hw⟩:=VisitCoefficientZeroSkewOrbit.read C hr.1 hr.2 x S hS φ hφ
  let M:=fun w=>-((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun c=>S (c,w) g) x))
  let Q:=fun w=>axisForce μ (scaledPotential C.U C.a) r x g (φ w)
  let v₀:=fun y:Z=>(1/2:ℝ) • (M y.1 y.2,meanForce μ (scaledPotential C.U C.a) r x-Q y.1)
  have hv:v=v₀:=by
    funext y
    simp [v,v₀,M,Q,velocity,driftV,hM,hw,r,g,μ,ContinuousLinearMap.comp_apply]
  have hSigned:=((H t (u i a).property).2.2 b term)
  have hSmooth:ContDiff ℝ 1 (dotTheta C u i a term b x):=
    (VisitFreshFittedClock.rows hA C.k16 rfl C.cut C.hk hr.1 hr.2 C.hU C.hsc
      C.hlip C.x₀ C.hmode b term x (u i a).property).2.1.of_le (by simp)
  obtain ⟨B,hB⟩:∃B:ℝ,∀z:Z,‖fderiv ℝ (dotTheta C u i a term b x) z‖≤B:=by
    let σ:=r*(C.q^2/2)
    let B:=3*VisitLocalAugmentedReadoutJets.velocityScale C.p C.q (C.L:ℝ)*
      (C.a*ComparisonTableBounds.rowBound C.p C.q*(16*r)^1*σ/σ^1)
    refine ⟨B,fun z=>?_⟩
    exact (VisitFreshNativeClockCaps.native hA C.k16 rfl C.cut C.hk hr.1 hr.2 C.hU C.hsc
      C.hlip C.x₀ C.hmode b term x (u i a).property z).2.2
  have hInt:=VisitFreshSignedMean.of_slope Γ (dotTheta C u i a term b x)
    (hSmooth.differentiable one_ne_zero) B hB
  have hMem:MemLp (Δ C u i a term b x) 2 Γ:=by
    change MemLp (fun z=>dotTheta C u i a term b x z-fderiv ℝ (Φ t) z (v z)) 2 Γ
    rw [hv]
    exact hSigned.2.2.2.1
  refine ⟨hMem,hInt,?_⟩
  change ‖∫z,dotTheta C u i a term b x z ∂Γ‖^2≤
    ∫z,‖dotTheta C u i a term b x z-fderiv ℝ (Φ t) z (v z)‖^2 ∂Γ
  rw [hv]
  exact hSigned.2.2.2.2.1

theorem of_fibre (C:Data d) (u:C.ClockChoice) (i:Root C.p) (a:Prefix C.p C.H)
    (term:Bool) (x:E) {e:ℝ} (he:0≤e) (h:fibre C u i a term x≤ENNReal.ofReal e) (b:Bool):
    Integrable (dotTheta C u i a term b x) Γ ∧ ‖∫z,dotTheta C u i a term b x z ∂Γ‖^2≤e:=by
  obtain ⟨hM,hI,hRow⟩:=rows C u i a term x b
  let F:=fun z:Z=>‖Δ C u i a term b x z‖^2
  let G:=fun z:Z=>‖Δ C u i a term false x z‖^2+‖Δ C u i a term true x z‖^2
  have hF:Integrable F Γ:=(memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).mp hM
  have hG:Integrable G Γ:=
    ((memLp_two_iff_integrable_sq_norm (rows C u i a term x false).1.aestronglyMeasurable).mp
      (rows C u i a term x false).1).add
    ((memLp_two_iff_integrable_sq_norm (rows C u i a term x true).1.aestronglyMeasurable).mp
      (rows C u i a term x true).1)
  have hin:(∫⁻z,ENNReal.ofReal (G z) ∂Γ)=fibre C u i a term x:=by
    unfold fibre
    rw [lintegral_prod (fun z:Z=>ENNReal.ofReal (G z)) hG.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    apply lintegral_congr; intro w
    apply lintegral_congr; intro g
    exact congrArg ENNReal.ofReal (VisitCoefficientLocalZeroVelocity.energy C u i a term x (w,g)).symm
  have hcmp(z:Z):F z≤G z:=by
    cases b
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  refine ⟨hI,(ENNReal.ofReal_le_ofReal_iff he).mp ?_⟩
  calc
    _≤ENNReal.ofReal (∫z,F z ∂Γ):=ENNReal.ofReal_le_ofReal hRow
    _=(∫⁻z,ENNReal.ofReal (F z) ∂Γ):=ofReal_integral_eq_lintegral_ofReal hF (ae_of_all _ (fun _=>sq_nonneg _))
    _≤(∫⁻z,ENNReal.ofReal (G z) ∂Γ):=lintegral_mono (fun z=>ENNReal.ofReal_le_ofReal (hcmp z))
    _=fibre C u i a term x:=hin
    _≤_:=h
end
end ColdStartV13.VisitCoefficientNativeThetaMean
#print axioms ColdStartV13.VisitCoefficientNativeThetaMean.rows
#print axioms ColdStartV13.VisitCoefficientNativeThetaMean.of_fibre
