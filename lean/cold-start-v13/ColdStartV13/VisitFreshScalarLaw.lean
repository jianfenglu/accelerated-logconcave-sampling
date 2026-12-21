import ColdStartV13.GainSkewScalar
import ColdStartV13.GainBackward
import ColdStartV13.GainActualForwardClock
open private moveAncillary rotate_apply from ColdStartV13.GaussianObservationTwo
open private axisGain_c1 deriv_axisGain actualVelocity_axis from ColdStartV13.GainSkewScalar
namespace ColdStartV13.VisitFreshScalarLaw
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.GainFlow ColdStartV13.GainPath ColdStartV13.GainFieldLipschitz ColdStartV13.GainBackward ColdStartV13.GainSkewScalar
open scoped NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The first row of the actual two-row axis observation retains exactly
the one-row law, including at gain zero. -/
theorem axis_marginal (μ : Measure E) [IsProbabilityMeasure μ] (x : E) {r t : ℝ}
    (hr : 0<r) (ht : 0≤t) :
    ((pairObservationJoint μ x r t 0).fst).fst = (linearObservationJoint μ x r t (sqrt (1-t^2))).fst := by
  have hg : gainNorm t 0=t := by simp [gainNorm,Real.sqrt_sq ht]
  have hc : rowCos t 0=1 := by
    simp only [rowCos,hg]
    split_ifs with h
    · rfl
    · exact div_self h
  have hd : rowSin t 0=0 := by simp [rowSin,hg]
  rw [pairObservationJoint_eq_rotate_scalar μ x t 0 hr]
  simp only [hc,hd,noiseScale,hg]
  let ν := linearObservationJoint μ x r t (sqrt (1-t^2))
  let γ := stdGaussian E
  let m := moveAncillary (A:=E) (B:=E) (C:=E)
  have hm : Measurable m := by unfold m moveAncillary;fun_prop
  have hid : (fun p : (E×E)×E=>(rotate (1:ℝ) 0 p.1,p.2))=id := by
    funext p;simp [rotate_apply]
  rw [hid,Measure.map_id]
  change Measure.map Prod.fst (Measure.map Prod.fst ((ν.prod γ).map m))=Measure.map Prod.fst ν
  rw [Measure.map_map measurable_fst measurable_fst,Measure.map_map (measurable_fst.comp measurable_fst) hm]
  change Measure.map (Prod.fst ∘ Prod.fst) (ν.prod γ)=Measure.map Prod.fst ν
  rw [← Measure.map_map measurable_fst measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]

/-- Every actual scalar gain trajectory with the same initial tape has
the exact one-row observation law, simultaneously for all centers and
all times. The witness need not be independently reselected at each center. -/
theorem any_axis_pair {U : E→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : E) (hmode : ∀ x,U x₀≤U x)
    (hs : 0<s) (hs1 : s<1) (S : E×E→ℝ→E)
    (hS : ∀ p,S p 0=p.2 ∧ ∀ t∈Icc 0 s,HasDerivWithinAt (S p)
      (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r p.1 t (S p t)) (Icc 0 s) t)
    : ∀ x t,t∈Icc 0 s → ((stdGaussian E).prod (stdGaussian E)).map (fun z : E×E=>(S (x,z.1) t,z.2))=
      (pairObservationJoint (gibbs (scaledPotential U a)) x r t 0).fst := by
  intro x t ht
  let μ := gibbs (scaledPotential U a)
  let F := scaledPotential U a
  let γ := stdGaussian E
  have hDisk (u : ℝ) (hu : u∈Icc 0 s) : axisGain u∈disk := by
    change u^2+(0:ℝ)^2<1
    nlinarith [mul_pos (sub_pos.mpr (hu.2.trans_lt hs1)) (show 0<1+u by linarith [hu.1])]
  obtain ⟨Y,h0,hY,hLw⟩ := v13_gain_transport_from_zero hk ha hr hr1 hU hsc hLip x₀ hmode x axisGain axisGain_c1 hs hDisk rfl
  let a₀ : ℝ≥0 := ⟨a,ha.le⟩
  let K : ℝ≥0 := 2 * ‖r‖₊^2 * a₀ * ‖((1,0):ℝ×ℝ)‖₊
  have hLipV (u : ℝ) (hu : u∈Icc 0 s) : LipschitzWith K (actualVelocity μ F r x axisGain u) := by
    exact (v13_gainField_space_uniform hk ha hr hr1 hU hsc hLip x₀ hmode x (hDisk u hu) (deriv axisGain u)).weaken
      (by simp [K,deriv_axisGain,a₀])
  let B := fun (z : E×E) (u : ℝ)=>(S (x,z.1) u,z.2)
  have hB (z : E×E) (u : ℝ) (hu : u∈Icc 0 s) :
      HasDerivWithinAt (B z) (actualVelocity μ F r x axisGain u (B z u)) (Icc 0 s) u := by
    rw [actualVelocity_axis]
    exact ((hS (x,z.1)).2 u hu).prodMk (hasDerivWithinAt_const u (Icc 0 s) z.2)
  have heq (z : E×E) : EqOn (Y z) (B z) (Icc 0 s) :=
    ODE_solution_unique_of_mem_Icc_right (s:=fun _=>univ)
      (fun u hu=>(hLipV u (Ico_subset_Icc_self hu)).lipschitzOnWith)
      (fun u hu=>(hY z u hu).continuousAt.continuousWithinAt)
      (fun u hu=>(hY z u (Ico_subset_Icc_self hu)).hasDerivWithinAt) (fun _ _=>mem_univ _)
      (fun u hu=>(hB z u hu).continuousWithinAt)
      (fun u hu=>(hB z u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu))
      (fun _ _=>mem_univ _) ((h0 z).trans (by simp [B,(hS (x,z.1)).1]))
  have hYB : (fun z=>Y z t)=fun z=>B z t := funext (fun z=>heq z ht)
  rw [show (fun z : E×E=>(S (x,z.1) t,z.2))=fun z=>Y z t from hYB.symm]
  exact hLw t ht

/-- Every actual scalar gain trajectory with the same initial tape has
the exact one-row observation law, simultaneously for all centers and
all times. The witness need not be independently reselected at each center. -/
theorem any_axis {U : E→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : E) (hmode : ∀ x,U x₀≤U x)
    (hs : 0<s) (hs1 : s<1) (S : E×E→ℝ→E)
    (hS : ∀ p,S p 0=p.2 ∧ ∀ t∈Icc 0 s,HasDerivWithinAt (S p)
      (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r p.1 t (S p t)) (Icc 0 s) t)
    :
    ∀ x t, t∈Icc 0 s→Measurable (fun w=>S (x,w) t) ∧ (stdGaussian E).map (fun w=>S (x,w) t)=
      (linearObservationJoint (gibbs (scaledPotential U a)) x r t (sqrt (1-t^2))).fst := by
  intro x t ht
  let μ := gibbs (scaledPotential U a)
  let F := scaledPotential U a
  let γ := stdGaussian E
  obtain ⟨Y,hY,hYC,_⟩ := v13_scalar_skew_weak_stationary hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1
  let f := meanForce μ F
  let K : ℝ≥0 := ⟨a,ha.le⟩
  have hK (b : ℝ) (hb : 0<b) (hb1 : b≤r) : LipschitzWith K (f b) :=
    GainActualForwardClock.actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode b hb (hb1.trans hr1)
  have hag (p : E×E) := GainForwardClock.axis_paths_agree S Y f hr hs hs1 K hK hS hY p t ht
  have hsc' : ContDiff ℝ 1 (fun w=>S (x,w) t) := by
    rw [show (fun w=>S (x,w) t)=fun w=>Y (x,w) t from funext (fun w=>hag (x,w))]
    exact (hYC t ht).comp (contDiff_const.prodMk contDiff_id)
  have hm := hsc'.continuous.measurable
  refine ⟨hm,?_⟩
  let B := fun (z : E×E) (u : ℝ)=>(S (x,z.1) u,z.2)
  have hBt : Measurable (fun z=>B z t) := (hm.comp measurable_fst).prodMk measurable_snd
  have hLaw := congrArg Measure.fst (any_axis_pair hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 S hS x t ht)
  change Measure.map Prod.fst (Measure.map (fun z=>B z t) (γ.prod γ))=((pairObservationJoint μ x r t 0).fst).fst at hLaw
  rw [Measure.map_map measurable_fst hBt] at hLaw
  change Measure.map ((fun w=>S (x,w) t) ∘ Prod.fst) (γ.prod γ)=_ at hLaw
  rw [← Measure.map_map hm measurable_fst,Measure.map_fst_prod,measure_univ,one_smul] at hLaw
  let : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode))
  exact hLaw.trans (axis_marginal μ x hr ht.1)
#print axioms axis_marginal
#print axioms any_axis_pair
#print axioms any_axis
end
end ColdStartV13.VisitFreshScalarLaw
