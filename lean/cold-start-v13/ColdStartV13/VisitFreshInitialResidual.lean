import ColdStartV13.VisitFreshObservationMoments
import ColdStartV13.VisitFreshQuantAngle
import ColdStartV13.VisitFreshScalarLaw
import ColdStartV13.VisitFreshPhysicalVelocity
import ColdStartV13.VisitInitialOutputMarkedEnergy
namespace ColdStartV13.VisitFreshInitialResidual
open Set Real MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing
open ColdStartV13.ComparisonMomentStep ColdStartV13.ComparisonImpulseGrowth
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.Quadrature ColdStartV13.QuadratureError
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame ColdStartV13.ComparisonTableBounds
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.VisitInitialMarkedReadWeights ColdStartV13.ImplicitRowMap
open ColdStartV13.GainActualForwardClock ColdStartV13.GainSkewScalar ColdStartV13.ScheduledComparisonLaw
open scoped NNReal BigOperators
noncomputable section
variable {d p : ℕ} {q L : ℝ}
private theorem weight_tape (F : Frame p q L (V (Fin d))) (x : V (Fin d)) (w : Clock p→ℝ) :
    let γ := stdGaussian (V (Fin d))
    let Y := fun z=>(∑ j,w j • F.force (rootRadius p j) (F.rootSolve x z j))
    Measurable Y ∧ MemLp Y 2 γ := by
  intro γ Y
  have hX : LipschitzWith 0 (fun _ : V (Fin d)=>x) := LipschitzWith.const _
  have hZ : LipschitzWith 1 (id : V (Fin d)→V (Fin d)) := LipschitzWith.id
  have hright := rootRight_lipschitz (p:=p) hX hZ
  have hS := solve_lipschitz _ _ F.root_force_lip F.root_row F.root_contract
  let f := fun (j : Clock p) (z : V (Fin d))=>F.force (rootRadius p j) (F.rootSolve x z j)
  have hrow (j : Clock p) : ∃ k : ℝ≥0,LipschitzWith k (f j) :=
    ⟨_,(F.root_force_lip j).comp ((pi_eval_lipschitz j).comp (hS.comp hright))⟩
  refine ⟨Finset.measurable_sum _ (fun j _=>((hrow j).choose_spec.continuous.measurable).const_smul (w j)),?_⟩
  exact memLp_finsetSum Finset.univ (fun j _=>(VisitFreshAutomaticRMS.of_lip γ (f j) (hrow j).choose_spec).const_smul (w j))

private theorem comp_fin {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    {Ω : Type*} [MeasurableSpace Ω] (γ : Measure Ω) [IsProbabilityMeasure γ]
    {f : X→Y} {z : Ω→X} {k : ℝ≥0} (hf : LipschitzWith k f) (hz : MemLp z 2 γ) :
    MemLp (fun ω=>f (z ω)) 2 γ := by
  have hf' : LipschitzWith k (fun a=>f a-f 0) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_eq_norm,sub_sub_sub_cancel_right] using hf.dist_le_mul x y
  have hh := hf'.comp_memLp (sub_self (f 0)) hz
  have hconst : MemLp (fun _ : Ω=>f 0) 2 γ := memLp_const _
  have he : ((fun a=>f a-f 0) ∘ z)+(fun _ : Ω=>f 0)=fun u=>f (z u) := by
    funext u
    exact sub_add_cancel _ _
  exact he ▸ hh.add hconst

/-- Scheduled initial residual with genuine time derivatives on both paths,
including both endpoints, not a derivative of an arbitrary interval extension. -/
theorem actual {d B K s : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ) (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x) :
    let E := V (Fin d)
    let γ := stdGaussian E
    let a := Precision.a B K
    let U' := scaledPotential U a
    let μ := gibbs U'
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    ∃ S : E×E→ℝ→E, (∀ v,S v 0=v.2) ∧ ∀ x t, t∈Icc (0:ℝ) (1/2)→
      let A := fun z=>S (x,z) t
      let f := axisForce μ U' 1 x t
      let Bfit := VisitInitialOutputMarkedEnergy.B F t x
      let dotB := fun z=>deriv (fun v=>VisitInitialOutputMarkedEnergy.B F v x z) t
      let dotA := fun z=>deriv (S (x,z)) t
      let Δ := fun z=>dotB z+f (Bfit z)
      (∀ z,HasDerivAt (S (x,z)) (-f (A z)) t) ∧
      (∀ z,HasDerivAt (fun v=>VisitInitialOutputMarkedEnergy.B F v x z) (dotB z) t) ∧
      MemLp Δ 2 γ ∧ (∫ z,‖Δ z‖^2 ∂γ)≤
        2*a^2*(∫ z,‖Bfit z-A z‖^2 ∂γ)+2*(∫ z,‖dotB z-dotA z‖^2 ∂γ) := by
  intro E γ a U' μ F
  have ha : 0<a := Precision.a_pos (by omega)
  have hK' (b : ℝ) (hb : 0<b) (hb1 : b≤1) : LipschitzWith (NNReal.mk a ha.le) (meanForce μ U' b) :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode b hb hb1
  obtain ⟨e,b,_,_,he,hb,P,_,hP0,_,_,hDt⟩ := VisitFreshQuantAngle.same_explicit_tube (r:=1) (s:=(1/2:ℝ))
    zero_lt_one (by norm_num) (by norm_num) (meanForce μ U') (actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 1)
    (NNReal.mk a ha.le) hK'
  let S := fun (v : E×E) t=>P t 0 v.1 v.2
  have hS0 (v : E×E) : S v 0=v.2 := hP0 0 _ _
  have hSD (x z : E) (t : ℝ) (ht : t∈Icc (0:ℝ) (1/2)) :
      HasDerivAt (S (x,z)) (-axisForce μ U' 1 x t (S (x,z) t)) t := by
    have h := hDt t ⟨by linarith [ht.1],ht.2.trans_lt hb⟩ 0 (by simpa using he.le) x z
    simpa [S,axisForce] using h
  have hS (v : E×E) : S v 0=v.2 ∧ ∀ t∈Icc (0:ℝ) (1/2),HasDerivWithinAt (S v)
      (-(1:ℝ) • axisForce μ U' 1 v.1 t (S v t)) (Icc (0:ℝ) (1/2)) t := by
    refine ⟨hS0 v,fun t ht=>?_⟩
    simpa using (hSD v.1 v.2 t ht).hasDerivWithinAt (s:=Icc (0:ℝ) (1/2))
  refine ⟨S,hS0,fun x t ht=>?_⟩
  intro A f Bfit dotB dotA Δ
  have heqA : dotA=fun z=>-f (A z) := funext fun z=>(hSD x z t ht).deriv
  let P' := s*B
  have hB' (z : E) := initialB_time_derivative F x z t
  have heqB : dotB=fun z=>∑ j,rate P' t j • F.force (rootRadius P' j) (F.rootSolve x z j) :=
    funext fun z=>(hB' z).deriv
  refine ⟨fun z=>hSD x z t ht,fun z=>((hB' z).congr_deriv (hB' z).deriv.symm),?_⟩
  let : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode))
  have hRef := VisitFreshScalarLaw.any_axis hk ha (r:=1) zero_lt_one le_rfl hU hsc hLip x₀ hmode
    (s:=(1/2:ℝ)) (by norm_num) (by norm_num) S hS x t ht
  have hb0 : 0<1-t^2 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hvar : (sqrt (1-t^2))^2+t^2=1 := by rw [sq_sqrt hb0.le];ring
  have hA := VisitFreshObservationMoments.scalar μ x zero_lt_one (sqrt_pos.mpr hb0) hvar A hRef.1 hRef.2
  have hBp := weight_tape F x (initialWeight P' (2*t))
  have hdB := weight_tape F x (rate P' t)
  rw [←heqB] at hdB
  have hBf : MemLp Bfit 2 γ := (IsGaussian.memLp_id γ 2 (by norm_num)).add hBp.2
  have hBm : Measurable Bfit := measurable_id.add hBp.1
  have htf : t<1 := ht.2.trans_lt (by norm_num)
  have hfl := VisitFreshPhysicalVelocity.axis_lip hk ha (r:=1) zero_lt_one le_rfl hU hsc hLip x₀ hmode ht.1 htf x
  have hdot : MemLp (fun z=>-f (A z)) 2 γ := (comp_fin γ hfl hA).neg
  rw [heqA]
  exact VisitFreshPhysicalVelocity.initial hk ha hU hsc hLip x₀ hmode ht.1 htf x Bfit A dotB hBm hdB.1
    (hBf.sub hA) (hdB.2.sub hdot)
#print axioms actual
end
end ColdStartV13.VisitFreshInitialResidual
