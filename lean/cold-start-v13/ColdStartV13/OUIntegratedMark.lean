import ColdStartV13.OUJointMark
import ColdStartV13.HeatMarkCoupling
import ColdStartV13.OUTimeBudget

/-! Time-integrated Gaussian-direction energy of the genuine OU conditional mark. -/
namespace ColdStartV13.OUIntegratedMark
open MeasureTheory ProbabilityTheory Filter Set
open ColdStartV13.OUJointMark ColdStartV13.HeatMarkCoupling ColdStartV13.OUProjection
open scoped ENNReal Topology MeasureTheory ProbabilityTheory
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

local notation "Ω" => (E×E)×E

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_early : Continuous (fun z : ℝ×Ω => early z.1 z.2) := by
  unfold early
  fun_prop

private theorem measurable_early' (v : ℝ) : Measurable (early (E:=E) v) :=
  (continuous_early.comp (continuous_const.prodMk continuous_id)).measurable

private theorem measurable_late' (v s : ℝ) : Measurable (late (E:=E) v s) :=
  (measurable_early' v).add (continuous_const.smul continuous_snd).measurable

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem measurable_priorPoint' : Measurable (priorPoint : Ω → E) :=
  measurable_fst.comp measurable_fst

/-- Actual mark with a measurable extension by zero at nonpositive times. -/
def positiveHeatMark (p : Measure E) (f : E → F) (z : ℝ × E) : F :=
  if 0 < z.1 then heatMark p f z else 0

omit [CompleteSpace F] in
private theorem continuousOn_mark {p : Measure E} [IsProbabilityMeasure p]
    {f : E → F} (hf : Integrable f p) :
    ContinuousOn (heatMark p f) {z : ℝ × E | 0 < z.1} :=
  fun _ hz => (heatMark_differentiableAt hf hz).continuousAt.continuousWithinAt

omit [CompleteSpace F] in
private theorem measurable_positiveHeatMark {p : Measure E} [IsProbabilityMeasure p]
    {f : E → F} (hf : Integrable f p) :
    Measurable (fun z : ℝ × Ω => ‖positiveHeatMark p f (z.1,early z.1 z.2)‖^2) := by
  let S : Set (ℝ×Ω) := {z | 0 < z.1}
  have hA : Continuous (fun z : ℝ×Ω => (z.1,early z.1 z.2)) :=
    continuous_fst.prodMk continuous_early
  have hMap : MapsTo (fun z : ℝ×Ω => (z.1,early z.1 z.2)) S {z | 0 < z.1} :=
    fun _ h => h
  have hC : ContinuousOn (fun z : ℝ×Ω => ‖heatMark p f (z.1,early z.1 z.2)‖^2) S :=
    (((continuousOn_mark hf).comp hA.continuousOn hMap).norm).pow 2
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_fst
  classical
  convert hC.measurable_piecewise (continuousOn_const (c:= (0:ℝ))) hS using 1
  funext z
  by_cases hz : 0 < z.1 <;> simp [S,positiveHeatMark,hz]

/-- The mark's squared energy under the actual heat observation. Its value at
nonpositive times is the unobserved input energy, including zero time. -/
def energy (p : Measure E) (f : E → F) (v : ℝ) : ℝ :=
  if 0 < v then ∫ z, ‖heatMark p f (v,early v z)‖^2 ∂(coupledLaw p)
  else ∫ x, ‖f x‖^2 ∂p

omit [CompleteSpace F] in
private theorem measurable_energy {p : Measure E} [IsProbabilityMeasure p]
    {f : E → F} (hf : Integrable f p) : Measurable (energy p f) := by
  let : SFinite (coupledLaw p) := by unfold coupledLaw; infer_instance
  have hi := (measurable_positiveHeatMark hf).stronglyMeasurable.integral_prod_right'
    (ν := coupledLaw p)
  have hh : Measurable (fun v : ℝ => if 0 < v then
      ∫ z : Ω, ‖positiveHeatMark p f (v,early v z)‖^2 ∂(coupledLaw p)
      else ∫ x, ‖f x‖^2 ∂p) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) hi.measurable measurable_const
  convert hh using 1
  funext v
  by_cases hv : 0 < v <;> simp [energy,positiveHeatMark,hv]

omit [CompleteSpace F] [InnerProductSpace ℝ F] [BorelSpace E] in
private theorem integral_input {p : Measure E} [IsProbabilityMeasure p] {f : E→F}
    (hfM : StronglyMeasurable f) :
    (∫ z : Ω, ‖f (priorPoint z)‖^2 ∂(coupledLaw p)) = ∫ x, ‖f x‖^2 ∂p := by
  have hm : (coupledLaw p).map priorPoint = p := by
    change ((p.prod (stdGaussian E)).prod (stdGaussian E)).map (Prod.fst ∘ Prod.fst) = p
    rw [← Measure.map_map measurable_fst measurable_fst,Measure.map_fst_prod,
      measure_univ,one_smul,Measure.map_fst_prod,measure_univ,one_smul]
  have hh : AEStronglyMeasurable (fun x => ‖f x‖^2) ((coupledLaw p).map priorPoint) :=
    (hfM.norm.pow 2).aestronglyMeasurable
  rw [← integral_map measurable_priorPoint'.aemeasurable hh,hm]

private theorem energy_nonneg_le {p : Measure E} [IsProbabilityMeasure p] {f : E→F}
    (hfM : StronglyMeasurable f) (hf : MemLp f 2 p) (v : ℝ) :
    0 ≤ energy p f v ∧ energy p f v ≤ ∫ x, ‖f x‖^2 ∂p := by
  by_cases hv : 0 < v
  · simp only [energy,hv,↓reduceIte]
    refine ⟨integral_nonneg (fun _ => sq_nonneg _),?_⟩
    let μ := coupledLaw p
    let : IsProbabilityMeasure μ := by unfold μ coupledLaw; infer_instance
    have hi := hf.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
    have hm := condExp_eq_posterior_of_joint μ p measurable_priorPoint' (measurable_early' v)
      (Real.sqrt_pos.mpr hv) (coupled_early_joint p v) hfM hi
    have hfL : MemLp (fun z : Ω => f (priorPoint z)) 2 μ :=
      (hf.comp_fst (stdGaussian E)).comp_fst (stdGaussian E)
    have hID := integral_sq_norm_sub_condExp (measurable_early' (E:=E) v).comap_le hfL
    have hO : 0 ≤ ∫ z, ‖f (priorPoint z) -
      μ[fun z => f (priorPoint z) | (inferInstance : MeasurableSpace E).comap (early v)] z‖^2 ∂μ :=
      integral_nonneg (fun z => sq_nonneg _)
    rw [hID,integral_input hfM] at hO
    have he : (∫ z, ‖μ[fun z => f (priorPoint z) |
      (inferInstance : MeasurableSpace E).comap (early v)] z‖^2 ∂μ) =
        ∫ z, ‖heatMark p f (v,early v z)‖^2 ∂μ :=
      integral_congr_ae (hm.mono (fun _ h => congrArg (fun x : F => ‖x‖^2) h))
    rw [he] at hO
    exact sub_nonneg.mp hO
  · simp only [energy,hv,↓reduceIte]
    exact ⟨integral_nonneg (fun _ => sq_nonneg _),le_rfl⟩

private theorem energy_increment {p : Measure E} [IsProbabilityMeasure p] {f : E→F}
    (hfM : StronglyMeasurable f) (hf : MemLp f 2 p) {v s : ℝ} (hv : 0 < v) (hs : 0 < s) :
    (∫ z : Ω, ‖heatMark p f (v+s,late v s z)-heatMark p f (v,early v z)‖^2
       ∂(coupledLaw p)) = energy p f v - energy p f (v+s) := by
  have hw : 0 < v+s := add_pos hv hs
  let μ := coupledLaw p
  have hMap : μ.map (late v s) = μ.map (early (v+s)) := by
    have hi := (coupled_late_joint p hv.le hs.le).trans (coupled_early_joint p (v+s)).symm
    have h := congrArg (fun ν : Measure (E×E) => ν.map Prod.fst) hi
    rwa [Measure.map_map measurable_fst ((measurable_late' v s).prodMk measurable_priorPoint'),
      Measure.map_map measurable_fst ((measurable_early' (v+s)).prodMk measurable_priorPoint')] at h
  have hF (r : ℝ) (hr : 0 < r) :
      Continuous (fun y : E => ‖heatMark p f (r,y)‖^2) := by
    refine continuous_iff_continuousAt.mpr (fun y => ?_)
    exact (((heatMark_differentiableAt (hf.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2))
      (z:=(r,y)) hr).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt).norm).pow 2
  have he : (∫ z : Ω, ‖heatMark p f (v+s,late v s z)‖^2 ∂μ) =
      ∫ z : Ω, ‖heatMark p f (v+s,early (v+s) z)‖^2 ∂μ := by
    rw [← integral_map (measurable_late' v s).aemeasurable (hF _ hw).aestronglyMeasurable,
      hMap,integral_map (measurable_early' (v+s)).aemeasurable (hF _ hw).aestronglyMeasurable]
  have h := heat_mark_squared_increment p hfM hf hv hs
  change (∫ z : Ω, ‖heatMark p f (v,early v z)-heatMark p f (v+s,late v s z)‖^2 ∂μ) =
    (∫ z : Ω, ‖heatMark p f (v,early v z)‖^2 ∂μ) -
      (∫ z : Ω, ‖heatMark p f (v+s,late v s z)‖^2 ∂μ) at h
  rw [he] at h
  simpa only [energy,hv,hw,↓reduceIte,norm_sub_rev] using h

private theorem antitone_energy {p : Measure E} [IsProbabilityMeasure p] {f : E→F}
    (hfM : StronglyMeasurable f) (hf : MemLp f 2 p) :
    AntitoneOn (energy p f) (Ici 0) := by
  intro a ha b _ hab
  rcases hab.eq_or_lt with he | hab
  · rw [he]
  by_cases ha' : 0 < a
  · have hs : 0 < b-a := sub_pos.mpr hab
    have h := energy_increment hfM hf ha' hs
    rw [add_sub_cancel a b] at h
    exact sub_nonneg.mp (h ▸ integral_nonneg (fun _ => sq_nonneg _))
  · have haEq : energy p f a = ∫ x, ‖f x‖^2 ∂p := by simp [energy,ha']
    rw [haEq]
    exact (energy_nonneg_le hfM hf b).2

/-- Elapsed variance in the additive heat representation of an OU observation. -/
def clock (t : ℝ) : ℝ := Real.exp (2*t)-1

private theorem strictMono_clock : StrictMono clock := by
  intro a b hab
  exact sub_lt_sub_right (Real.exp_lt_exp.mpr (by linarith)) _

private theorem clock_pos {t : ℝ} (ht : 0 < t) : 0 < clock t := by
  rw [clock,sub_pos,← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (by linarith)

private theorem hasDerivAt_clock (t : ℝ) : HasDerivAt clock (2*Real.exp (2*t)) t := by
  have h : HasDerivAt (fun s : ℝ => 2*s) 2 t := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul 2
  have hh := h.exp.sub_const 1
  change HasDerivAt (fun x : ℝ => Real.exp (2*x)-1) (2*Real.exp (2*t)) t
  simpa only [mul_comm (Real.exp (2*t)) 2] using hh

private theorem continuous_clock : Continuous clock :=
  continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_clock t).continuousAt)

private def timeStep (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹

private theorem timeStep_pos (n : ℕ) : 0 < timeStep n := by unfold timeStep; positivity

private theorem timeStep_to_zero : Tendsto timeStep atTop (𝓝[≠] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
    (tendsto_natCast_atTop_atTop (R:=ℝ))), Eventually.of_forall fun n => ?_⟩
  exact (timeStep_pos n).ne'

/-- Actual OU posterior mean, represented by the invertible rescaling of its
Gaussian heat observation. -/
def ouMark (p : Measure E) (f : E → F) (t : ℝ) (y : E) : F :=
  heatMark p f (clock t, Real.exp t • y)

/-- One sample of the actual OU observation in the common product. -/
def ouObserved (t : ℝ) (z : Ω) : E := Real.exp (-t) • early (clock t) z

omit [CompleteSpace F] in
private theorem ouMark_fderiv {p : Measure E} [IsProbabilityMeasure p] {f : E→F}
    (hf : Integrable f p) {t : ℝ} (ht : 0 < t) (z : Ω) :
    fderiv ℝ (ouMark p f t) (ouObserved t z) z.2 =
      Real.exp t • fderiv ℝ (fun y => heatMark p f (clock t,y)) (early (clock t) z) z.2 := by
  let y := early (clock t) z
  let L := fderiv ℝ (fun y => heatMark p f (clock t,y)) y
  have hPair : HasFDerivAt (fun x : E => (clock t,x))
      ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) y :=
    (hasFDerivAt_const (clock t) y).prodMk (hasFDerivAt_id y)
  have hM : HasFDerivAt (fun y => heatMark p f (clock t,y)) L y :=
    (((heatMark_differentiableAt hf (z:=(clock t,y)) (clock_pos ht)).hasFDerivAt.comp
      y hPair).differentiableAt).hasFDerivAt
  have hScale : Real.exp t • ouObserved t z = y := by
    rw [ouObserved,smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]
  have hS : HasFDerivAt (fun x : E => Real.exp t • x)
      (Real.exp t • ContinuousLinearMap.id ℝ E) (ouObserved t z) :=
    (hasFDerivAt_id _).const_smul (Real.exp t)
  rw [← hScale] at hM
  have hF : HasFDerivAt (ouMark p f t)
      (L.comp (Real.exp t • ContinuousLinearMap.id ℝ E)) (ouObserved t z) :=
    hM.comp (ouObserved t z) hS
  rw [hF.fderiv]
  change L (Real.exp t • z.2) = Real.exp t • L z.2
  exact L.map_smul _ _

omit [CompleteSpace F] in
private theorem increment_limit {p : Measure E} [IsProbabilityMeasure p] {f : E→F}
    (hf : Integrable f p) {t : ℝ} (ht : 0 < t) (z : Ω) :
    Tendsto (fun n => ‖heatMark p f (clock (t+timeStep n),
        late (clock t) (clock (t+timeStep n)-clock t) z) -
          heatMark p f (clock t,early (clock t) z)‖^2 / timeStep n)
      atTop (𝓝 (2*‖fderiv ℝ (ouMark p f t) (ouObserved t z) z.2‖^2)) := by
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
  have h1 := (heatMark_gaussian_increment_limit hf (clock_pos ht) y z.2).comp hR
  have h2 : Tendsto (fun n => u n/timeStep n) atTop (𝓝 (2*Real.exp (2*t))) := by
    have hh := (hasDerivAt_clock t).tendsto_slope_zero.comp timeStep_to_zero
    have hEq : (fun n => u n/timeStep n) =
        (fun d : ℝ => d⁻¹ • (clock (t+d)-clock t)) ∘ timeStep := by
      funext n
      change u n/timeStep n = (timeStep n)⁻¹ * u n
      rw [div_eq_inv_mul]
    exact hEq ▸ hh
  rw [ouMark_fderiv hf ht z,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow,
    ← Real.exp_nat_mul]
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
    change 2 * (_ * ‖(fderiv ℝ (fun y => heatMark p f (clock t,y)) y) z.2‖ ^ 2) =
      ‖(fderiv ℝ (fun y => heatMark p f (clock t,y)) y) z.2‖ ^ 2 * (2 * _)
    ring_nf

private theorem mark_post_memLp {p : Measure E} [IsProbabilityMeasure p] {f : E→F}
    (hfM : StronglyMeasurable f) (hf : MemLp f 2 p) {Y : Ω→E} (hY : Measurable Y)
    {w : ℝ} (hw : 0 < w)
    (hJoint : (coupledLaw p).map (fun z => (Y z,priorPoint z)) =
      ColdStartV13.GaussianPosterior.observationJoint p (Real.sqrt w)) :
    MemLp (fun z => heatMark p f (w,Y z)) 2 (coupledLaw p) := by
  let μ := coupledLaw p
  let : IsProbabilityMeasure μ := by unfold μ coupledLaw; infer_instance
  have hfL : MemLp (fun z : Ω => f (priorPoint z)) 2 μ :=
    (hf.comp_fst (stdGaussian E)).comp_fst (stdGaussian E)
  exact (memLp_condExp hY.comap_le hfL).ae_eq
    (condExp_eq_posterior_of_joint μ p measurable_priorPoint' hY
      (Real.sqrt_pos.mpr hw) hJoint hfM (hf.integrable (by norm_num)))

private theorem one_time_fatou {p : Measure E} [IsProbabilityMeasure p] {f : E→F}
    (hfM : StronglyMeasurable f) (hf : MemLp f 2 p) {t : ℝ} (ht : 0 < t) :
    (∫⁻ z : Ω, ENNReal.ofReal (2*‖fderiv ℝ (ouMark p f t) (ouObserved t z) z.2‖^2)
        ∂(coupledLaw p))
      ≤ liminf (fun n => ENNReal.ofReal ((energy p f (clock t) -
              energy p f (clock (t+timeStep n)))/timeStep n)) atTop := by
  let μ := coupledLaw p
  have hi := hf.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  let v := clock t
  let u := fun n => clock (t+timeStep n)-v
  let A := fun n (z : Ω) => heatMark p f (v+u n,late v (u n) z)-heatMark p f (v,early v z)
  let D := fun n (z : Ω) => ENNReal.ofReal (‖A n z‖^2/timeStep n)
  have hv : 0 < v := clock_pos ht
  have hu (n : ℕ) : 0 < u n := sub_pos.mpr (strictMono_clock (lt_add_of_pos_right t (timeStep_pos n)))
  have he (n : ℕ) : v+u n = clock (t+timeStep n) := by dsimp [u,v]; ring
  have hM (w : ℝ) (hw : 0 < w) : Continuous (fun y : E => heatMark p f (w,y)) := by
    refine continuous_iff_continuousAt.mpr (fun y => ?_)
    exact (heatMark_differentiableAt hi (z:=(w,y)) hw).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt
  have hD (n : ℕ) : Measurable (D n) := by
    have hE (w : ℝ) : Continuous (early (E:=E) w) :=
      continuous_early.comp (continuous_const.prodMk continuous_id)
    have hL (w s : ℝ) : Continuous (late (E:=E) w s) :=
      (hE w).add (continuous_const.smul continuous_snd)
    exact (((((hM _ (add_pos hv (hu n))).comp (hL v (u n))).sub
      ((hM _ hv).comp (hE v))).norm.pow 2).div_const _).measurable.ennreal_ofReal
  have hPt (z : Ω) : liminf (fun n => D n z) atTop =
      ENNReal.ofReal (2*‖fderiv ℝ (ouMark p f t) (ouObserved t z) z.2‖^2) := by
    have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (increment_limit hi ht z)
    have hh' : Tendsto (fun n => D n z) atTop
        (𝓝 (ENNReal.ofReal (2*‖fderiv ℝ (ouMark p f t) (ouObserved t z) z.2‖^2))) := by
      have hEq : (fun n => D n z) =
          ENNReal.ofReal ∘ (fun n => ‖heatMark p f (clock (t+timeStep n),late v (u n) z) -
            heatMark p f (v,early v z)‖^2/timeStep n) := by
        funext n
        change ENNReal.ofReal (‖heatMark p f (v+u n,late v (u n) z) -
          heatMark p f (v,early v z)‖^2/timeStep n) = _
        rw [he]
        rfl
      exact hEq ▸ hh
    exact hh'.liminf_eq
  have hInt (n : ℕ) : (∫⁻ z, D n z ∂μ) =
      ENNReal.ofReal ((energy p f v-energy p f (clock (t+timeStep n)))/timeStep n) := by
    have hu' : 0 < v+u n := add_pos hv (hu n)
    have h1 := mark_post_memLp hfM hf (measurable_late' v (u n)) hu'
      (coupled_late_joint p hv.le (hu n).le)
    have h2 := mark_post_memLp hfM hf (measurable_early' v) hv (coupled_early_joint p v)
    have hLp : MemLp (A n) 2 μ := h1.sub h2
    have hI := (hLp.integrable_norm_pow (p:=2) (by norm_num)).div_const (timeStep n)
    change (∫⁻ z, ENNReal.ofReal (‖A n z‖^2/timeStep n) ∂μ) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hI
      (Eventually.of_forall fun _ => div_nonneg (sq_nonneg _) (timeStep_pos n).le),
      integral_div]
    change ENNReal.ofReal ((∫ z, ‖heatMark p f (v+u n,late v (u n) z) -
      heatMark p f (v,early v z)‖^2 ∂μ)/timeStep n) = _
    rw [energy_increment hfM hf hv (hu n),he]
  calc
    _ = ∫⁻ z, liminf (fun n => D n z) atTop ∂μ := lintegral_congr (fun z => (hPt z).symm)
    _ ≤ liminf (fun n => ∫⁻ z, D n z ∂μ) atTop := lintegral_liminf_le hD
    _ = _ := congrArg (fun G : ℕ → ℝ≥0∞ => liminf G atTop) (funext hInt)

/-- Actual positive-time OU mark gradient budget, in its Gaussian-direction
form. The factor 2 is the true OU clock, not additive heat time. -/
theorem ou_mark_integrated_direction {p : Measure E} [IsProbabilityMeasure p] {f : E→F}
    (hfM : StronglyMeasurable f) (hf : MemLp f 2 p) :
    (∫⁻ t in Ioi (0:ℝ), ∫⁻ z : Ω,
      ENNReal.ofReal (2*‖fderiv ℝ (ouMark p f t) (ouObserved t z) z.2‖^2) ∂(coupledLaw p)) ≤
      ENNReal.ofReal (∫ x, ‖f x‖^2 ∂p) := by
  refine ColdStartV13.OUTimeBudget.budget_of_liminf
    ((measurable_energy (hf.integrable (by norm_num))).comp continuous_clock.measurable)
    (fun t _ => energy_nonneg_le hfM hf _) ?_ timeStep timeStep_pos _ ?_
  · intro a ha b hb hab
    have h0 : clock 0 = 0 := by simp [clock]
    have ha' : clock a ∈ Ici 0 := h0 ▸ strictMono_clock.monotone ha
    have hb' : clock b ∈ Ici 0 := h0 ▸ strictMono_clock.monotone hb
    exact antitone_energy hfM hf ha' hb' (strictMono_clock.monotone hab)
  · exact fun t ht => one_time_fatou hfM hf ht

end
end ColdStartV13.OUIntegratedMark
