import ColdStartV13.GainSkew
import ColdStartV13.Reuse.Samplinglib.IsotropicGaussianDensity

/-! Scalar specialization of the Gaussian skew stationarity identity. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open scoped ENNReal NNReal Topology

namespace ColdStartV13.GainSkewScalar

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private theorem positive_gaussian_bump :
    ∃ χ : E→ℝ, ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧
      0 < ∫ z, χ z ∂(stdGaussian E) := by
  let χ : ContDiffBump (0:E) := ⟨1,2,by norm_num,by norm_num⟩
  refine ⟨χ,χ.contDiff,χ.hasCompactSupport,?_⟩
  have hM := Reuse.Samplinglib.IsotropicGaussianDensity.map_sqrt_smul_stdGaussian_eq_withDensity
    (E:=E) 1 zero_lt_one
  let c := ((Real.sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ E
  let d := fun z : E => ENNReal.ofReal (c*Real.exp (-‖z‖^2/2))
  have hD : stdGaussian E = (volume : Measure E).withDensity d := by
    simpa only [d,c,Real.sqrt_one,one_smul,Measure.map_id',mul_one] using hM
  have hc : 0 < c := by dsimp [c]; positivity
  have hd : Measurable d := by dsimp [d]; fun_prop
  apply (integral_pos_iff_support_of_nonneg (fun z => χ.nonneg (x:=z))
    (χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport)).2
  rw [hD]
  have habs : (volume : Measure E) ≪ (volume : Measure E).withDensity d :=
    withDensity_absolutelyContinuous' hd.aemeasurable
      (ae_of_all _ fun z => (ENNReal.ofReal_pos.mpr (mul_pos hc (Real.exp_pos _))).ne')
  by_contra! h
  have hz : volume (Function.support (⇑χ)) = 0 := habs (nonpos_iff_eq_zero.mp h)
  have hS : Metric.ball (0:E) 1 ⊆ Function.support (⇑χ) := by
    intro z hz
    change χ z ≠ 0
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)]
    norm_num
  have hP := Metric.measure_ball_pos (volume : Measure E) (0:E) zero_lt_one
  exact hP.ne' (measure_mono_null hS hz)

private def deleteMiddle : ((E×E)×E) →L[ℝ] (E×E) :=
  ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.fst ℝ (E×E) E)).prod
    (ContinuousLinearMap.snd ℝ (E×E) E)

private def middle : ((E×E)×E) →L[ℝ] E :=
  (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.fst ℝ (E×E) E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem deleteMiddle_apply (p : (E×E)×E) : deleteMiddle p = (p.1.1,p.2) := rfl
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem middle_apply (p : (E×E)×E) : middle p = p.1.2 := rfl

/-- A stationary skew field with an unchanged Gaussian auxiliary row
can be tested after deleting that row. Positive compact masks justify
passage from compact triple tests to compact tests on the two active rows. -/
theorem weak_stationarity_drop_ancillary (V : E×E→E×E) (V₃ : (E×E)×E→(E×E)×E)
    (hV : ∀ p, deleteMiddle (V₃ p) = V (deleteMiddle p))
    (hZ : ∀ p, middle (V₃ p) = 0)
    (hStat : ∀ φ : (E×E)×E→ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∫ p, fderiv ℝ φ p (V₃ p) ∂(((stdGaussian E).prod (stdGaussian E)).prod (stdGaussian E))) = 0) :
    ∀ ψ : E×E→ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
      (∫ p, fderiv ℝ ψ p (V p) ∂((stdGaussian E).prod (stdGaussian E))) = 0 := by
  intro ψ hψ hψs
  obtain ⟨χ,hχ,hχs,hχpos⟩ := positive_gaussian_bump (E:=E)
  let Γ := stdGaussian E
  let φ := fun p => ψ (deleteMiddle p) * χ (middle p)
  have hφ : ContDiff ℝ 2 φ := (hψ.comp deleteMiddle.contDiff).mul (hχ.comp middle.contDiff)
  let e : ((E×E)×E) ≃ᵐ (E×E)×E :=
    MeasurableEquiv.trans (MeasurableEquiv.trans
      (MeasurableEquiv.prodAssoc : (E×E)×E ≃ᵐ E×(E×E))
      ((MeasurableEquiv.refl E).prodCongr (MeasurableEquiv.prodComm : E×E ≃ᵐ E×E)))
      (MeasurableEquiv.prodAssoc : (E×E)×E ≃ᵐ E×(E×E)).symm
  have he (p : (E×E)×E) : e p = (deleteMiddle p,middle p) := rfl
  have he' (q : (E×E)×E) : e.symm q = ((q.1.1,q.2),q.1.2) := rfl
  have heC : Continuous e.symm := by
    rw [show (⇑e.symm : ((E×E)×E)→(E×E)×E) = fun q => ((q.1.1,q.2),q.1.2) from funext he']
    fun_prop
  have heμ : MeasurePreserving e ((Γ.prod Γ).prod Γ) ((Γ.prod Γ).prod Γ) :=
    ((measurePreserving_prodAssoc Γ Γ Γ).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id Γ).prod (Measure.measurePreserving_swap (μ:=Γ) (ν:=Γ))).comp
      (measurePreserving_prodAssoc Γ Γ Γ))
  have hφs : HasCompactSupport φ := by
    refine HasCompactSupport.intro ((hψs.prod hχs).image heC) (fun p hp => ?_)
    by_cases h₁ : deleteMiddle p ∈ tsupport ψ
    · have h₂ : middle p ∉ tsupport χ := by
        intro h
        exact hp ⟨e p,by exact ⟨h₁,h⟩,e.symm_apply_apply p⟩
      simp [φ,image_eq_zero_of_notMem_tsupport h₂]
    · simp [φ,image_eq_zero_of_notMem_tsupport h₁]
  have hD (p : (E×E)×E) :
      fderiv ℝ φ p (V₃ p) = (fderiv ℝ ψ (deleteMiddle p) (V (deleteMiddle p))) * χ (middle p) := by
    have h₁ := ((hψ.differentiable (by norm_num) (deleteMiddle p)).hasFDerivAt).comp p
      (deleteMiddle (E:=E)).hasFDerivAt
    have h₂ := ((hχ.differentiable (by norm_num) (middle p)).hasFDerivAt).comp p
      (middle (E:=E)).hasFDerivAt
    have h := (h₁.mul h₂).fderiv
    change fderiv ℝ φ p = _ at h
    rw [h]
    simp [hV p,hZ p,mul_comm]
  have h := hStat φ hφ hφs
  have he'μ := heμ.integral_comp'
    (fun q : (E×E)×E => (fderiv ℝ ψ q.1 (V q.1)) * χ q.2)
  calc
    (∫ p, fderiv ℝ ψ p (V p) ∂(Γ.prod Γ)) = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_right hχpos.ne'
      rw [← integral_prod_mul,← he'μ]
      exact (integral_congr_ae (ae_of_all _ fun p => by rw [he,hD])).symm.trans h

section Axis

open ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.GainPath ColdStartV13.GainFlow ColdStartV13.GainGlobal
open ColdStartV13.GainFieldLipschitz ColdStartV13.CurvatureBridge ColdStartV13.GainCenterField
open ColdStartV13.GainCenterWeak ColdStartV13.ForceMixing
open ColdStartV13.GainSkew

def axisGain (t : ℝ) : Gain := (t,0)

private theorem axisGain_c1 : ContDiff ℝ 1 axisGain :=
  contDiff_id.prodMk contDiff_const

private theorem deriv_axisGain (t : ℝ) : deriv axisGain t = (1,0) :=
  ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0:ℝ))).deriv

/-- The local-clock endpoint in Eq. (skew) lies strictly inside the
scalar gain disk and leaves exactly the chosen radius fraction. -/
theorem local_clock_gain {R : ℝ} (hR : 0 < R) (hR2 : R ≤ 1/2) :
    let s := Real.sqrt (1-R^2)
    0 < s ∧ s < 1 ∧ Real.sqrt (1-s^2) = R := by
  intro s
  have h : 0 < 1-R^2 := by
    nlinarith [mul_pos hR (show 0 < 1-R by linarith),
      mul_nonneg (sub_nonneg.mpr hR2) hR.le]
  have hs : 0 < s := Real.sqrt_pos.2 h
  have h2 : s^2 = 1-R^2 := Real.sq_sqrt h.le
  refine ⟨hs,?_,?_⟩
  · by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ s+1 by positivity),sq_pos_of_pos hR]
  · rw [h2,sub_sub_cancel,Real.sqrt_sq hR.le]

def axisForce (μ : Measure E) (F : E→ℝ) (r : ℝ) (x : E) (t : ℝ) (y : E) : E :=
  meanForce μ F (r*Real.sqrt (1-t^2)) (x + (r*t) • y)

omit [BorelSpace E] in
private theorem pairForce_axis (μ : Measure E) (F : E→ℝ) (r : ℝ) (x : E) (t : ℝ) (z : E×E) :
    pairForce μ F r x (axisGain t) z = axisForce μ F r x t z.1 := by
  simp [pairForce,axisForce,axisGain,radius,mul_smul]

omit [BorelSpace E] in
private theorem actualVelocity_axis (μ : Measure E) (F : E→ℝ) (r : ℝ) (x : E)
    (t : ℝ) (z : E×E) :
    actualVelocity μ F r x axisGain t z = (-r • axisForce μ F r x t z.1,0) := by
  simp [actualVelocity,deriv_axisGain,pairForce_axis]

omit [BorelSpace E] in
private theorem axis_path_split {μ : Measure E} {F : E→ℝ} {r a b : ℝ}
    (_hab : a < b) {K : ℝ≥0}
    (hL : ∀ x t, t ∈ Icc a b → LipschitzWith K (actualVelocity μ F r x axisGain t))
    (Y : State E → ℝ → E×E)
    (hY : ∀ p, Y p a = p.2 ∧ ∀ t ∈ Icc a b, HasDerivWithinAt (Y p)
      (actualVelocity μ F r p.1 axisGain t (Y p t)) (Icc a b) t) :
    ∀ x (z : E×E) t, t ∈ Icc a b → Y (x,z) t = ((Y (x,(z.1,0)) t).1,z.2) := by
  intro x z t ht
  let y := fun s : ℝ => ((Y (x,(z.1,0)) s).1,z.2)
  have hy₀ : y a = z := by simp [y,(hY (x,(z.1,0))).1]
  have hy (s : ℝ) (hs : s ∈ Icc a b) : HasDerivWithinAt y
      (actualVelocity μ F r x axisGain s (y s)) (Icc a b) s := by
    have h := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt s
      ((hY (x,(z.1,0))).2 s hs)
    have hh := h.prodMk (hasDerivWithinAt_const s (Icc a b) z.2)
    rw [actualVelocity_axis] at hh ⊢
    exact hh
  have hEq : EqOn (Y (x,z)) y (Icc a b) :=
    ODE_solution_unique_of_mem_Icc_right (s:=fun _ => Set.univ)
      (fun s hs => (hL x s (Ico_subset_Icc_self hs)).lipschitzOnWith)
      (fun s hs => ((hY (x,z)).2 s hs).continuousWithinAt)
      (fun s hs => ((hY (x,z)).2 s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs)) (fun _ _ => mem_univ _)
      (fun s hs => (hy s hs).continuousWithinAt)
      (fun s hs => (hy s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs)) (fun _ _ => mem_univ _)
      ((hY (x,z)).1.trans hy₀.symm)
  exact hEq ht

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem split_equiv (Φ : (E×E)≃(E×E)) (A : E→E)
    (hΦ : ∀ z, Φ z = (A z.1,z.2)) :
    ∃ φ : E≃E, (∀ w, φ w = A w) ∧ ∀ z, Φ.symm z = (φ.symm z.1,z.2) := by
  have hA : Function.Bijective A := by
    constructor
    · intro w₁ w₂ h
      have hh : Φ (w₁,0) = Φ (w₂,0) := by rw [hΦ,hΦ,h]
      exact congrArg Prod.fst (Φ.injective hh)
    · intro t
      obtain ⟨z,hz⟩ := Φ.surjective (t,0)
      exact ⟨z.1,by rw [hΦ] at hz; exact congrArg Prod.fst hz⟩
  let φ := Equiv.ofBijective A hA
  refine ⟨φ,fun _ => rfl,?_⟩
  intro z
  apply Φ.injective
  rw [Φ.apply_symm_apply,hΦ]
  change z = (φ (φ.symm z.1),z.2)
  rw [φ.apply_symm_apply]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem split_inverse_contDiff (Φ : (E×E)≃(E×E)) (φ : E≃E)
    (hΦI : ContDiff ℝ 1 Φ.symm) (hSplit : ∀ z, Φ.symm z = (φ.symm z.1,z.2)) :
    ContDiff ℝ 1 φ.symm := by
  have h : (⇑φ.symm : E→E) = fun w => (Φ.symm (w,0)).1 := by
    funext w
    rw [hSplit]
  rw [h]
  exact contDiff_fst.comp (hΦI.comp (contDiff_id.prodMk contDiff_const))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem split_gain_M (Φ : (E×E)≃(E×E)) (φ : E≃E)
    (A : E×E→E) (Y : State E→E×E) (x : E)
    (hA : ContDiff ℝ 1 A) (hφ : ContDiff ℝ 1 φ.symm)
    (hSplit : ∀ z, Φ.symm z = (φ.symm z.1,z.2))
    (hY : ∀ p, Y p = (A (p.1,p.2.1),p.2.2))
    (hFA : ∀ z, Φ z = (A (x,z.1),z.2)) (hφA : ∀ w, φ w = A (x,w)) :
    ∀ (z : E×E) (g : E),
      (-((fderiv ℝ Φ.symm (Φ z)).comp (fderiv ℝ (fun u => Y (u,z)) x))) g =
      ((-((fderiv ℝ φ.symm (φ z.1)).comp (fderiv ℝ (fun u => A (u,z.1)) x))) g,0) := by
  intro z g
  have A₁ : HasFDerivAt (fun u : E => A (u,z.1))
      (fderiv ℝ (fun u : E => A (u,z.1)) x) x :=
    ((hA.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero x).hasFDerivAt
  have D₁ : fderiv ℝ (fun u => Y (u,z)) x =
      (fderiv ℝ (fun u : E => A (u,z.1)) x).prod (0:E→L[ℝ]E) := by
    simp_rw [hY]
    exact (A₁.prodMk (hasFDerivAt_const (𝕜:=ℝ) z.2 x)).fderiv
  have D₂ : fderiv ℝ (⇑Φ.symm) (Φ z) =
      ((fderiv ℝ (⇑φ.symm) (φ z.1)).comp (ContinuousLinearMap.fst ℝ E E)).prod
      (ContinuousLinearMap.snd ℝ E E) := by
    have he : (Φ z).1 = φ z.1 := by rw [hFA,hφA]
    rw [show (⇑Φ.symm : E×E→E×E) = fun p => (φ.symm p.1,p.2) from funext hSplit]
    have H : HasFDerivAt (⇑φ.symm : E→E) (fderiv ℝ (⇑φ.symm) (φ z.1)) (Φ z).1 := by
      rw [he]
      exact (hφ.differentiable one_ne_zero _).hasFDerivAt
    have H₁ := H.comp (Φ z) (ContinuousLinearMap.fst ℝ E E).hasFDerivAt
    exact (H₁.prodMk (ContinuousLinearMap.snd ℝ E E).hasFDerivAt).fderiv
  rw [D₁,D₂]
  simp


set_option maxHeartbeats 800000 in
/-- Exact two-active-row, one-gain form of the weak Gaussian
stationarity assertion in v13 Eq. (skew). The deleted coordinate is a
genuine Gaussian ancillary row with zero velocity. The derivative
defining M uses the scalar gain transport itself. -/
theorem v13_scalar_skew_weak_stationary {U : E→ℝ} {κ a r s : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (hs : 0 < s) (hs1 : s < 1) :
    let F := scaledPotential U a
    let μ := gibbs F
    let Γ := stdGaussian E
    ∃ A : E×E→ℝ→E,
      (∀ p, A p 0 = p.2 ∧ ∀ t ∈ Icc 0 s, HasDerivWithinAt (A p)
        (-r • axisForce μ F r p.1 t (A p t)) (Icc 0 s) t) ∧
      (∀ t ∈ Icc 0 s, ContDiff ℝ 1 (fun p => A p t)) ∧
      ∀ t ∈ Icc 0 s, ∀ x : E, ∃ φ : E≃E, (∀ w, φ w = A (x,w) t) ∧
        ContDiff ℝ 1 φ ∧ ContDiff ℝ 1 φ.symm ∧
        let M := fun w => -((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun b => A (b,w) t) x))
        let S := fun w => axisForce μ F r x t (φ w) - meanForce μ F r x
        Continuous M ∧ Continuous S ∧ ∀ δ : ℝ, ∀ ψ : E×E→ℝ, ContDiff ℝ 2 ψ →
          HasCompactSupport ψ →
          (∫ p, fderiv ℝ ψ p (δ • (M p.1 p.2,-S p.1)) ∂(Γ.prod Γ)) = 0 := by
  intro F μ Γ
  have hDisk (t : ℝ) (ht : t ∈ Icc 0 s) : axisGain t ∈ disk := by
    change t^2+(0:ℝ)^2 < 1
    have hh : t < 1 := ht.2.trans_lt hs1
    nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < 1+t by linarith [ht.1])]
  obtain ⟨Y,hY,hYC,hΦ⟩ := v13_gain_skew_weak_stationary hk ha hr hr1 hU hsc hLip x₀ hmode
    axisGain axisGain_c1 hs hDisk rfl
  let a₀ : ℝ≥0 := ⟨a,ha.le⟩
  let K : ℝ≥0 := 2 * ‖r‖₊^2 * a₀ * ‖((1,0):Gain)‖₊
  have hLo (x : E) (t : ℝ) (ht : t ∈ Icc 0 s) :
      LipschitzWith K (actualVelocity μ F r x axisGain t) := by
    exact (v13_gainField_space_uniform hk ha hr hr1 hU hsc hLip x₀ hmode x (hDisk t ht)
        (deriv axisGain t)).weaken (by simp [K,deriv_axisGain,a₀])
  let A := fun (p : E×E) (t : ℝ) => (Y (p.1,(p.2,0)) t).1
  have hDecomp (p : State E) (t : ℝ) (ht : t ∈ Icc 0 s) :
      Y p t = (A (p.1,p.2.1) t,p.2.2) :=
    axis_path_split hs hLo Y hY p.1 p.2 t ht
  have hAC (t : ℝ) (ht : t ∈ Icc 0 s) : ContDiff ℝ 1 (fun p => A p t) :=
    contDiff_fst.comp ((hYC t ht).comp
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)))
  refine ⟨A,fun p => ?_,hAC,fun t ht x => ?_⟩
  · refine ⟨by simp [A,(hY (p.1,(p.2,0))).1],fun t ht => ?_⟩
    have h := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t
      ((hY (p.1,(p.2,0))).2 t ht)
    rw [actualVelocity_axis] at h
    exact h
  obtain ⟨Φ,hΦY,hΦC,hΦI,hM,hS,hStat⟩ := hΦ t ht x
  have hF (z : E×E) : Φ z = (A (x,z.1) t,z.2) := (hΦY z).trans (hDecomp (x,z) t ht)
  obtain ⟨φ,hφA,hφs⟩ := split_equiv Φ (fun w => A (x,w) t) hF
  have hφC : ContDiff ℝ 1 φ := by
    have hEq : (⇑φ : E→E) = fun w => A (x,w) t := funext hφA
    rw [hEq]
    exact (hAC t ht).comp (contDiff_const.prodMk contDiff_id)
  have hφI := split_inverse_contDiff Φ φ hΦI hφs
  let M := fun w => -((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun b => A (b,w) t) x))
  let S := fun w => axisForce μ F r x t (φ w)-meanForce μ F r x
  let M₃ := fun z => -((fderiv ℝ Φ.symm (Φ z)).comp (fderiv ℝ (fun b => Y (b,z) t) x))
  let S₃ := fun z => pairForce μ F r x (axisGain t) (Φ z)-meanForce μ F r x
  have hMM (z : E×E) (g : E) : M₃ z g = (M z.1 g,0) :=
    split_gain_M Φ φ (fun p => A p t) (fun p => Y p t) x (hAC t ht) hφI
      hφs (fun p => hDecomp p t ht) hF hφA z g
  have hSS (z : E×E) : S₃ z = S z.1 := by
    simp only [S₃,S,pairForce_axis,hF,hφA]
  have hMC : Continuous M := by
    have hEq (w : E) : M w = (ContinuousLinearMap.fst ℝ E E).comp (M₃ (w,0)) := by
      ext g
      exact (congrArg Prod.fst (hMM (w,0) g)).symm
    rw [show M = _ from funext hEq]
    exact continuous_const.clm_comp (hM.comp (continuous_id.prodMk continuous_const))
  have hSC : Continuous S := by
    rw [show S = fun w => S₃ (w,0) from funext fun w => (hSS (w,0)).symm]
    exact hS.comp (continuous_id.prodMk continuous_const)
  refine ⟨φ,hφA,hφC,hφI,hMC,hSC,fun δ => ?_⟩
  apply weak_stationarity_drop_ancillary (fun p => δ • (M p.1 p.2,-S p.1))
    (fun p => δ • (M₃ p.1 p.2,-S₃ p.1))
  · intro p
    simp only [map_smul,deleteMiddle_apply,hMM,hSS]
  · intro p
    simp only [map_smul,middle_apply,hMM,smul_zero]
  · exact hStat δ

end Axis

end
end ColdStartV13.GainSkewScalar
