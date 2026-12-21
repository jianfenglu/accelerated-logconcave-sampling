import ColdStartV13.OUGradientBudget

/-! Nonlinear postprocessing of the actual Gaussian OU clock.

The entropy decrement is a premise until the matrix root, log, and
nested conditional source law are supplied; the increment, factor 2,
coupling, and Fatou limit themselves use the actual Gaussian paths.
-/
namespace ColdStartV13.VisitTransformedOU
open MeasureTheory ProbabilityTheory Filter Set
open ColdStartV13.OUJointMark ColdStartV13.HeatMarkCoupling
open ColdStartV13.OUIntegratedMark
open scoped ENNReal Topology MeasureTheory ProbabilityTheory
noncomputable section

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

local notation "Ω" => (E×E)×E

open private timeStep timeStep_pos timeStep_to_zero strictMono_clock clock_pos
  hasDerivAt_clock continuous_clock continuous_early ouMark_fderiv from ColdStartV13.OUIntegratedMark

theorem postprocessed_heat_limit {p : Measure E} [IsProbabilityMeasure p]
    {f : E → F} (hf : Integrable f p) {v : ℝ} (hv : 0 < v) (y Z : E)
    (φ : F → G) (hφ : DifferentiableAt ℝ φ (heatMark p f (v,y))) :
    Tendsto (fun r : ℝ =>
      ‖φ (heatMark p f (v+r^2,y+r • Z))-φ (heatMark p f (v,y))‖^2/r^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (‖fderiv ℝ (fun x => φ (heatMark p f (v,x))) y Z‖^2)) := by
  let M := fun z : ℝ × E => φ (heatMark p f z)
  let L := fderiv ℝ M (v,y)
  have hD : HasFDerivAt M L (v,y) :=
    (hφ.comp (v,y) (heatMark_differentiableAt hf hv)).hasFDerivAt
  have hv' : HasDerivAt (fun r : ℝ => v+r^2) 0 0 := by
    simpa [id_eq] using (((hasDerivAt_id (0:ℝ)).pow 2).const_add v)
  have hy' : HasDerivAt (fun r : ℝ => y+r • Z) Z 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const Z).const_add y
  have hPath := hv'.prodMk hy'
  have hDpath : HasDerivAt (fun r : ℝ => M (v+r^2,y+r • Z)) (L (0,Z)) 0 :=
    hD.comp_hasDerivAt_of_eq 0 hPath (by simp)
  have hY : HasFDerivAt (fun x : E => (v,x))
      ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) y :=
    (hasFDerivAt_const v y).prodMk (hasFDerivAt_id y)
  have hSlope := hDpath.tendsto_slope_zero
  simp only [zero_add,zero_pow (by norm_num : 2 ≠ 0),zero_smul,add_zero] at hSlope
  have hPr : fderiv ℝ (fun x => φ (heatMark p f (v,x))) y Z = L (0,Z) := by
    change fderiv ℝ (M ∘ Prod.mk v) y Z = _
    rw [(hD.comp y hY).fderiv]
    rfl
  rw [hPr]
  refine (hSlope.norm.pow 2).congr' (Eventually.of_forall fun r => ?_)
  simp only [M,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,div_eq_mul_inv,mul_comm]

theorem postprocessed_ou_increment {p : Measure E} [IsProbabilityMeasure p] {f : E→F}
    (hf : Integrable f p) {t : ℝ} (ht : 0 < t) (z : Ω) (φ : F → G)
    (hφ : DifferentiableAt ℝ φ (ouMark p f t (ouObserved t z))) :
    Tendsto (fun n => ‖φ (heatMark p f (clock (t+timeStep n),
        late (clock t) (clock (t+timeStep n)-clock t) z)) -
          φ (heatMark p f (clock t,early (clock t) z))‖^2 / timeStep n)
      atTop (𝓝 (2*‖fderiv ℝ (fun x => φ (ouMark p f t x)) (ouObserved t z) z.2‖^2)) := by
  let v := clock t
  let y := early v z
  let u := fun n => clock (t+timeStep n)-v
  let r := fun n => Real.sqrt (u n)
  have hu (n : ℕ) : 0 < u n := sub_pos.mpr (strictMono_clock (lt_add_of_pos_right t (timeStep_pos n)))
  have hT : Tendsto timeStep atTop (𝓝 (0:ℝ)) := (tendsto_nhdsWithin_iff.mp timeStep_to_zero).1
  have hU : Tendsto u atTop (𝓝 (0:ℝ)) := by
    have hC := continuous_clock.continuousAt.tendsto.comp (tendsto_const_nhds.add hT :
      Tendsto (fun n => t+timeStep n) atTop (𝓝 (t+0)))
    simpa only [add_zero,sub_self,u,v,Function.comp_apply] using hC.sub_const v
  have hR : Tendsto r atTop (𝓝[≠] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun n => (Real.sqrt_pos.mpr (hu n)).ne'⟩
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hU
    change Tendsto r atTop (𝓝 (Real.sqrt 0)) at hh
    simpa only [Real.sqrt_zero] using hh
  have hEq : ouMark p f t (ouObserved t z) = heatMark p f (v,y) := by
    rw [ouMark,ouObserved,smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]
  rw [hEq] at hφ
  have h1 := (postprocessed_heat_limit hf (clock_pos ht) y z.2 φ hφ).comp hR
  have h2 : Tendsto (fun n => u n/timeStep n) atTop (𝓝 (2*Real.exp (2*t))) := by
    have hh := (hasDerivAt_clock t).tendsto_slope_zero.comp timeStep_to_zero
    have hEq' : (fun n => u n/timeStep n) =
        (fun d : ℝ => d⁻¹ • (clock (t+d)-clock t)) ∘ timeStep := by
      funext n
      change u n/timeStep n = (timeStep n)⁻¹ * u n
      rw [div_eq_inv_mul]
    exact hEq' ▸ hh
  have hPair : HasFDerivAt (fun x : E => (clock t,x))
      ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) y :=
    (hasFDerivAt_const (clock t) y).prodMk (hasFDerivAt_id y)
  have hMD : DifferentiableAt ℝ (fun x => heatMark p f (v,x)) y :=
    ((heatMark_differentiableAt hf (z:=(v,y)) (clock_pos ht)).hasFDerivAt.comp
      y hPair).differentiableAt
  have hOD : DifferentiableAt ℝ (ouMark p f t) (ouObserved t z) := by
    have hh : Real.exp t • ouObserved t z = y := by
      rw [ouObserved,smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]
    rw [←hh] at hMD
    exact hMD.comp _ ((hasFDerivAt_id _).const_smul (Real.exp t)).differentiableAt
  have hDeriv : fderiv ℝ (fun x => φ (ouMark p f t x)) (ouObserved t z) z.2 =
      Real.exp t • fderiv ℝ (fun x => φ (heatMark p f (v,x))) y z.2 := by
    change fderiv ℝ (φ ∘ ouMark p f t) (ouObserved t z) z.2 =
      Real.exp t • fderiv ℝ (φ ∘ (fun x => heatMark p f (v,x))) y z.2
    have hAnchor : DifferentiableAt ℝ φ (ouMark p f t (ouObserved t z)) := hEq.symm ▸ hφ
    rw [fderiv_comp (ouObserved t z) hAnchor hOD,
      ContinuousLinearMap.comp_apply,ouMark_fderiv hf ht z,
      ContinuousLinearMap.map_smul,fderiv_comp y hφ hMD,ContinuousLinearMap.comp_apply,hEq]
  rw [hDeriv,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow,← Real.exp_nat_mul]
  have hI (n : ℕ) : v+r n^2 = clock (t+timeStep n) := by
    rw [Real.sq_sqrt (hu n).le]
    dsimp [u,v]
    ring
  convert h1.mul h2 using 1
  · funext n
    simp only [Function.comp_apply]
    rw [hI,Real.sq_sqrt (hu n).le]
    rw [div_mul_div_comm,mul_comm _ (u n),mul_div_mul_left _ _ (hu n).ne']
    rfl
  · congr 1
    push_cast
    ring

/-- The finite statistical price may be supplied by any one-step
conditional entropy inequality, such as matrix Klein for PSD marks.
Neither an entropy derivative nor uniform score smoothness is assumed. -/
def postprocessedStepSquared {p : Measure E} (f : E → F) (φ : F → G)
    (t s : ℝ) (z : Ω) : ℝ :=
  ‖φ (heatMark p f (clock (t+s),late (clock t) (clock (t+s)-clock t) z)) -
    φ (heatMark p f (clock t,early (clock t) z))‖^2

theorem transformed_direction_budget {p : Measure E} [IsProbabilityMeasure p] {f : E→F}
    (hf : Integrable f p) (φ : F → G)
    (hφ : ∀ v : ℝ, 0 < v → ∀ y : E, DifferentiableAt ℝ φ (heatMark p f (v,y)))
    (e : ℝ → ℝ) (M : ℝ) (he : Measurable e)
    (hE : ∀ t ∈ Ici (0:ℝ), 0 ≤ e t ∧ e t ≤ M)
    (hAnt : AntitoneOn e (Ici 0))
    (hStep : ∀ t : ℝ, 0 < t → ∀ s : ℝ, 0 < s →
      (∫⁻ z : Ω, ENNReal.ofReal (postprocessedStepSquared (p := p) f φ t s z/s) ∂(coupledLaw p))
        ≤ ENNReal.ofReal ((e t-e (t+s))/s)) :
    (∫⁻ t in Ioi (0:ℝ), ∫⁻ z : Ω,
      ENNReal.ofReal (2*‖fderiv ℝ (fun x => φ (ouMark p f t x)) (ouObserved t z) z.2‖^2)
        ∂(coupledLaw p)) ≤ ENNReal.ofReal M := by
  refine ColdStartV13.OUTimeBudget.budget_of_liminf he hE hAnt timeStep timeStep_pos _ (fun t ht => ?_)
  let D := fun n (z : Ω) => ENNReal.ofReal (postprocessedStepSquared (p := p) f φ t (timeStep n) z/timeStep n)
  have hC (v : ℝ) (hv : 0 < v) : Continuous (fun x : E => φ (heatMark p f (v,x))) := by
    refine continuous_iff_continuousAt.mpr (fun x => ?_)
    have hk : ContinuousAt (fun x : E => heatMark p f (v,x)) x :=
      (heatMark_differentiableAt hf (z := (v,x)) hv).continuousAt.comp
        (continuous_const.prodMk continuous_id).continuousAt
    exact ContinuousAt.comp' (f := fun z : E => heatMark p f (v,z)) (hφ v hv x).continuousAt hk
  have hM (n : ℕ) : Measurable (D n) := by
    have hEAR (v : ℝ) : Continuous (early (E := E) v) :=
      continuous_early.comp (continuous_const.prodMk continuous_id)
    have hLAT (v s : ℝ) : Continuous (late (E := E) v s) :=
      (hEAR v).add (continuous_const.smul continuous_snd)
    exact (((((hC _ (clock_pos (add_pos ht (timeStep_pos n)))).comp (hLAT _ _)).sub
      ((hC _ (clock_pos ht)).comp (hEAR _))).norm.pow 2).div_const _).measurable.ennreal_ofReal
  have hPt (z : Ω) : liminf (fun n => D n z) atTop = ENNReal.ofReal
      (2*‖fderiv ℝ (fun x => φ (ouMark p f t x)) (ouObserved t z) z.2‖^2) := by
    have hA : ouMark p f t (ouObserved t z) = heatMark p f (clock t,early (clock t) z) := by
      rw [ouMark,ouObserved,smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]
    have h := hA.symm ▸ hφ (clock t) (clock_pos ht) (early (clock t) z)
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (postprocessed_ou_increment hf ht z φ h)).liminf_eq
  calc
    _ = ∫⁻ z, liminf (fun n => D n z) atTop ∂(coupledLaw p) :=
      lintegral_congr (fun z => (hPt z).symm)
    _ ≤ liminf (fun n => ∫⁻ z, D n z ∂(coupledLaw p)) atTop := lintegral_liminf_le hM
    _ ≤ _ := liminf_le_liminf (Eventually.of_forall (fun n => hStep t ht _ (timeStep_pos n)))

/-- Hilbert–Schmidt version: the third coordinate is a genuinely
independent standard Gaussian, not an artificial test direction. -/
theorem transformed_hs_budget [FiniteDimensional ℝ G]
    {p : Measure E} [IsProbabilityMeasure p] {f : E→F}
    (hf : Integrable f p) (φ : F → G)
    (hφ : ∀ v : ℝ, 0 < v → ∀ y : E, DifferentiableAt ℝ φ (heatMark p f (v,y)))
    (e : ℝ → ℝ) (M : ℝ) (he : Measurable e)
    (hE : ∀ t ∈ Ici (0:ℝ), 0 ≤ e t ∧ e t ≤ M)
    (hAnt : AntitoneOn e (Ici 0))
    (hStep : ∀ t : ℝ, 0 < t → ∀ s : ℝ, 0 < s →
      (∫⁻ z : Ω, ENNReal.ofReal (postprocessedStepSquared (p := p) f φ t s z/s) ∂(coupledLaw p))
        ≤ ENNReal.ofReal ((e t-e (t+s))/s)) :
    (∫⁻ t in Ioi (0:ℝ), ∫⁻ z : E×E,
      ENNReal.ofReal (2*ColdStartV13.GaussianHilbertSchmidt.hsSq
        (fderiv ℝ (fun x => φ (ouMark p f t x))
         (ColdStartV13.OUGradientBudget.observedPair t z))) ∂(p.prod (stdGaussian E))) ≤
      ENNReal.ofReal M := by
  have hEq (t : ℝ) :
      (∫⁻ z : Ω, ENNReal.ofReal (2*‖fderiv ℝ (fun x => φ (ouMark p f t x))
        (ouObserved t z) z.2‖^2) ∂(coupledLaw p)) =
      ∫⁻ z : E×E, ENNReal.ofReal (2*ColdStartV13.GaussianHilbertSchmidt.hsSq
        (fderiv ℝ (fun x => φ (ouMark p f t x))
          (ColdStartV13.OUGradientBudget.observedPair t z))) ∂(p.prod (stdGaussian E)) := by
    let : MeasurableSpace G := borel G
    let : BorelSpace G := ⟨rfl⟩
    let : MeasurableSpace (E →L[ℝ] G) := borel (E →L[ℝ] G)
    let : BorelSpace (E →L[ℝ] G) := ⟨rfl⟩
    let L := fun z : E×E => fderiv ℝ (fun x => φ (ouMark p f t x))
      (ColdStartV13.OUGradientBudget.observedPair t z)
    have hObs : Continuous (ColdStartV13.OUGradientBudget.observedPair (E:=E) t) := by
      unfold ColdStartV13.OUGradientBudget.observedPair
      fun_prop
    have hLm : Measurable L :=
      (measurable_fderiv ℝ (fun x => φ (ouMark p f t x))).comp hObs.measurable
    have hE' : Continuous (fun z : (E →L[ℝ] G)×E => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    have hm : Measurable (fun z : Ω => ENNReal.ofReal (2*‖L z.1 z.2‖^2)) :=
      (measurable_const.mul ((hE'.measurable.comp ((hLm.comp measurable_fst).prodMk
        measurable_snd)).norm.pow_const 2)).ennreal_ofReal
    change (∫⁻ z : Ω, ENNReal.ofReal (2*‖L z.1 z.2‖^2) ∂(coupledLaw p)) = _
    rw [coupledLaw,lintegral_prod _ hm.aemeasurable]
    exact lintegral_congr (fun z => ColdStartV13.GaussianHilbertSchmidt.gaussian_lintegral_hsSq (L z))
  calc
    _ = (∫⁻ t in Ioi (0:ℝ), ∫⁻ z : Ω,
         ENNReal.ofReal (2*‖fderiv ℝ (fun x => φ (ouMark p f t x))
           (ouObserved t z) z.2‖^2) ∂(coupledLaw p)) := lintegral_congr (fun t => (hEq t).symm)
    _ ≤ _ := transformed_direction_budget hf φ hφ e M he hE hAnt hStep

end
end ColdStartV13.VisitTransformedOU
