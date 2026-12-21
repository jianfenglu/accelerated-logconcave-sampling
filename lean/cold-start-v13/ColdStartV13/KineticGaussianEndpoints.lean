import ColdStartV13.KineticEndpointChange
import ColdStartV13.KineticRandomEndpoint
import ColdStartV13.ApproxLMCTransfer
import ColdStartV13.HeatEntropyEndpoint
import ColdStartV13.HeatEndpoint
import ColdStartV13.ObservationLaw

/-! Exact Gaussian endpoint likelihood changes in the v13 current. -/
namespace ColdStartV13.KineticGaussianEndpoints
open MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.KineticEndpointChange ColdStartV13.KineticRandomEndpoint ColdStartV13.ApproxLMCTransfer
open ColdStartV13.GaussianPosterior
open ColdStartV13.Reuse.Samplinglib.IsotropicGaussianDensity
open scoped ENNReal ProbabilityTheory
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Reference joint ρ(dz)γ_{b²}(dy−z) used in the kinetic proof. -/
def forwardReference (ρ : Measure E) (b : ℝ) : Measure (E×E) :=
  (ρ.prod (stdGaussian E)).map (fun z : E×E => (z.1,z.1+b • z.2))

private theorem forwardReference_eq (ρ : Measure E) [IsProbabilityMeasure ρ]
    {b : ℝ} (hb : 0 ≤ b) :
    forwardReference ρ b = ρ ⊗ₘ gaussianStep id (b^2) := by
  rw [← gaussianJoint_eq_compProd ρ id measurable_id]
  unfold forwardReference gaussianJoint
  rw [Real.sqrt_sq hb]
  rfl

private theorem gaussian_density {b : ℝ} (hb : 0 < b) (x : E) :
    gaussianStep id (b^2) x = (volume : Measure E).withDensity (fun y =>
      ENNReal.ofReal (GaussianPosterior.prefactor E b * GaussianPosterior.weight b x y)) := by
  rw [gaussianStep_apply id measurable_id]
  have hmap : (stdGaussian E).map (fun z : E => id x + Real.sqrt (b^2) • z) =
      ((stdGaussian E).map (fun z : E => Real.sqrt (b^2) • z)).map (MeasurableEquiv.addLeft x) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hv : (volume : Measure E).map (MeasurableEquiv.addLeft x) = volume :=
    Measure.IsAddLeftInvariant.map_add_left_eq_self x
  rw [hmap,map_sqrt_smul_stdGaussian_eq_withDensity (b^2) (sq_pos_of_pos hb),
    ColdStartV13.Reuse.Samplinglib.RadonNikodym.measurableEquiv_map_withDensity
      (MeasurableEquiv.addLeft x) _ (by fun_prop),hv]
  congr 1
  funext z
  simp [GaussianPosterior.weight,GaussianPosterior.prefactor,
    MeasurableEquiv.addLeft,sub_eq_add_neg,add_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem log_forward (b : ℝ) (z : E×E) :
    Real.log (GaussianPosterior.prefactor E b * GaussianPosterior.weight b z.1 z.2) =
      Real.log (GaussianPosterior.prefactor E b) - ‖z.2-z.1‖^2/(2*b^2) := by
  by_cases h : b = 0
  · subst b
    simp [GaussianPosterior.prefactor,GaussianPosterior.weight]
  · have hp : 0 < GaussianPosterior.prefactor E b := by unfold GaussianPosterior.prefactor; positivity
    unfold GaussianPosterior.weight
    rw [Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_exp]
    ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem memLp_map_fst {Q : Measure (E×E)} {T : E→E}
    (hT : Measurable T) (h : MemLp id 2 (Q.fst.map T)) :
    MemLp (fun z : E×E => T z.1) 2 Q := by
  have hmap : Q.fst.map T = Q.map (fun z : E×E => T z.1) :=
    Measure.map_map hT measurable_fst
  rw [hmap] at h
  exact h.comp_of_map (hT.comp measurable_fst).aemeasurable

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem memLp_map_snd {Q : Measure (E×E)} {T : E→E}
    (hT : Measurable T) (h : MemLp id 2 (Q.snd.map T)) :
    MemLp (fun z : E×E => T z.2) 2 Q := by
  have hmap : Q.snd.map T = Q.map (fun z : E×E => T z.2) :=
    Measure.map_map hT measurable_snd
  rw [hmap] at h
  exact h.comp_of_map (hT.comp measurable_snd).aemeasurable

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The forward likelihood shift equals the physical cross term plus
half the squared transport cost. Here w = (z−y)/b is the original kick
momentum when applied to the physical pair. -/
theorem forward_log_change {b : ℝ} (hb : 0 < b) (z y z' : E) :
    ‖y-z'‖^2/(2*b^2)-‖y-z‖^2/(2*b^2) =
      -inner ℝ (z-z') (b⁻¹ • (z-y))/b + ‖z-z'‖^2/(2*b^2) := by
  rw [show y-z' = (y-z)+(z-z') by abel,norm_add_sq_real,
    show z-y = -(y-z) by abel,real_inner_smul_right,inner_neg_right,real_inner_comm (z-z')]
  field_simp [hb.ne']
  ring

/-- The first displayed upper bound in the Wasserstein-current proof,
using the actual Gaussian forward reference and any measurable map
pushing the first marginal to ρ. It does not require a transport inverse
or optimality: optimality is only needed for the lower bound. -/
theorem forward_endpoint_upper (Q : Measure (E×E)) [IsProbabilityMeasure Q]
    (ρ : Measure E) [IsProbabilityMeasure ρ] {b : ℝ} (hb : 0 < b)
    {T : E→E} (hT : Measurable T) (hPush : Q.fst.map T = ρ)
    (hZ : MemLp (Prod.fst : E×E→E) 2 Q) (hB : MemLp (Prod.snd : E×E→E) 2 Q)
    (hρ : MemLp (id : E→E) 2 ρ) (hF : klDiv Q (forwardReference ρ b) ≠ ⊤) :
    let R := forwardReference ρ b
    let Q' := Q.map (fun z : E×E => (T z.1,z.2))
    klDiv Q' R ≠ ⊤ ∧ (klDiv Q' R).toReal ≤
      (klDiv Q R).toReal - (klDiv Q.fst ρ).toReal +
        ∫ z, (-inner ℝ (z.1-T z.1) (b⁻¹ • (z.1-z.2))/b +
          ‖z.1-T z.1‖^2/(2*b^2)) ∂Q := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let K := gaussianStep (id : E→E) (b^2)
  let : IsMarkovKernel K := gaussianStep_markov id measurable_id _
  let d := fun z : E×E => GaussianPosterior.prefactor E b * GaussianPosterior.weight b z.1 z.2
  have hd : Measurable d := by unfold d GaussianPosterior.weight; fun_prop
  have hP : ∀ z, 0 < d z := by intro z; unfold d GaussianPosterior.prefactor GaussianPosterior.weight; positivity
  have hDT : MemLp (fun z : E×E => T z.1) 2 Q := memLp_map_fst hT (hPush.symm ▸ hρ)
  have hL : Integrable (fun z : E×E => Real.log (d z) - Real.log (d (T z.1,z.2))) Q := by
    have hI₁ := ((hB.sub hDT).integrable_norm_pow' (p:=2)).div_const (2*b^2)
    have hI₂ := ((hB.sub hZ).integrable_norm_pow' (p:=2)).div_const (2*b^2)
    refine (hI₁.sub hI₂).congr (Filter.Eventually.of_forall fun z => ?_)
    change _ = Real.log (GaussianPosterior.prefactor E b * GaussianPosterior.weight b z.1 z.2) -
      Real.log (GaussianPosterior.prefactor E b * GaussianPosterior.weight b (T z.1) z.2)
    rw [log_forward b z,log_forward b (T z.1,z.2)]
    change ‖z.2-T z.1‖^2/(2*b^2)-‖z.2-z.1‖^2/(2*b^2) = _
    ring
  have hQ := Q.disintegrate Q.condKernel
  have hR := forwardReference_eq ρ hb.le
  have H := move_first_endpoint Q.fst ρ Q.condKernel K (volume : Measure E)
    hd hP (gaussian_density hb) hT hPush (hQ.symm ▸ hL) (hQ.symm ▸ hR ▸ hF)
  dsimp only at H
  rw [hQ,← hR] at H
  refine ⟨H.1,H.2.trans_eq ?_⟩
  congr 1
  apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change Real.log (GaussianPosterior.prefactor E b * GaussianPosterior.weight b z.1 z.2) -
    Real.log (GaussianPosterior.prefactor E b * GaussianPosterior.weight b (T z.1) z.2) = _
  rw [log_forward b z,log_forward b (T z.1,z.2)]
  have hh := forward_log_change hb z.1 z.2 (T z.1)
  dsimp only
  linarith only [hh]


private theorem reverse_density_eq (ρ : Measure E) [IsProbabilityMeasure ρ] (b : ℝ) (y : E) :
    posteriorKernel ρ b y = ρ.withDensity (fun x =>
      ENNReal.ofReal (GaussianPosterior.weight b y x / GaussianPosterior.normalizer ρ b y)) := by
  rw [posteriorKernel_apply]
  rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem normalizer_heat_eq (ρ : Measure E) (b : ℝ) (y : E) :
    GaussianPosterior.normalizer ρ b y = HeatEquation.normalizer ρ (b^2) y := by
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem prefactor_heat_eq (b : ℝ) :
    GaussianPosterior.prefactor E b = HeatEquation.prefactor E (b^2) := by
  unfold GaussianPosterior.prefactor HeatEquation.prefactor
  rfl

private theorem normalizer_pos_local (ρ : Measure E) [IsProbabilityMeasure ρ]
    {b : ℝ} (hb : 0 < b) (y : E) : 0 < GaussianPosterior.normalizer ρ b y := by
  have h := (HeatEquation.gaussian_density_contDiff_pos ρ (sq_pos_of_pos hb)).2 y
  change 0 < HeatEquation.prefactor E (b^2)*HeatEquation.normalizer ρ (b^2) y at h
  have hp : 0 < GaussianPosterior.prefactor E b := by unfold GaussianPosterior.prefactor; positivity
  rw [← normalizer_heat_eq,← prefactor_heat_eq] at h
  exact pos_of_mul_pos_right h hp.le

private theorem positive_logDensity_pullback {Ω : Type*} [MeasurableSpace Ω]
    (p : Measure E) [IsProbabilityMeasure p] {M : Measure Ω} [IsFiniteMeasure M]
    {v : ℝ} (hv : 0 < v) {X : Ω→E} (hX : MemLp X 2 M) :
    Integrable (fun z => Real.log (HeatEquation.density p v (X z))) M := by
  obtain ⟨C,hC,hB⟩ := HeatTail.log_density_le_growth p hv le_rfl
  have hI := (((memLp_const (1:ℝ)).add hX.norm).integrable_norm_pow' (p:=2)).const_mul C
  have hD : Continuous (fun z => Real.log (HeatEquation.density p v z)) :=
    (HeatEquation.gaussian_density_contDiff_pos p hv).1.continuous.log
      (fun z => ((HeatEquation.gaussian_density_contDiff_pos p hv).2 z).ne')
  refine hI.mono' (hD.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z => ?_)
  have HH := hB v ⟨le_rfl,le_rfl⟩ (X z)
  change ‖Real.log (HeatEquation.density p v (X z))‖ ≤ C*‖1+‖X z‖‖^2
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1+‖X z‖)]
  exact HH

private theorem log_reverse (ρ : Measure E) [IsProbabilityMeasure ρ]
    {b : ℝ} (hb : 0 < b) (z : E×E) :
    Real.log (GaussianPosterior.weight b z.1 z.2 / GaussianPosterior.normalizer ρ b z.1) =
      -‖z.2-z.1‖^2/(2*b^2) + Real.log (GaussianPosterior.prefactor E b) -
        Real.log (HeatEquation.density ρ (b^2) z.1) := by
  have hp : 0 < GaussianPosterior.prefactor E b := by unfold GaussianPosterior.prefactor; positivity
  have hz := normalizer_pos_local ρ hb z.1
  unfold GaussianPosterior.weight HeatEquation.density
  rw [← normalizer_heat_eq,← prefactor_heat_eq,Real.log_mul hp.ne' hz.ne',
    Real.log_div (Real.exp_pos _).ne' hz.ne', Real.log_exp]
  ring

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem klDiv_swap {P R : Measure (E×E)} [IsFiniteMeasure P] [IsFiniteMeasure R] :
    klDiv (P.map Prod.swap) (R.map Prod.swap) = klDiv P R := by
  have h := klDiv_map_le P R measurable_swap
  let : IsFiniteMeasure (P.map Prod.swap) := Measure.isFiniteMeasure_map P Prod.swap
  let : IsFiniteMeasure (R.map Prod.swap) := Measure.isFiniteMeasure_map R Prod.swap
  have h' := klDiv_map_le (P.map Prod.swap) (R.map Prod.swap) measurable_swap
  rw [Measure.map_map measurable_swap measurable_swap,Measure.map_map measurable_swap measurable_swap,
    show (Prod.swap ∘ Prod.swap : E×E → E×E) = id by funext z; cases z; rfl,
    Measure.map_id,Measure.map_id] at h'
  exact le_antisymm h h'

private theorem forwardReference_swap (ρ : Measure E) (b : ℝ) :
    (forwardReference ρ b).map Prod.swap = observationJoint ρ b := by
  unfold forwardReference observationJoint
  rw [Measure.map_map measurable_swap (by fun_prop)]
  rfl

private theorem reverse_reference_kernel (ρ : Measure E) [IsProbabilityMeasure ρ] {b : ℝ}
    (hb : 0 < b) :
    (forwardReference ρ b).map Prod.swap =
      (HeatTail.heatLaw ρ (b^2)) ⊗ₘ posteriorKernel ρ b := by
  rw [forwardReference_swap,observationJoint_disintegrates_fst ρ hb]
  congr 1
  unfold observationJoint Measure.fst HeatTail.heatLaw
  rw [Measure.map_map measurable_fst (by fun_prop),Real.sqrt_sq hb.le]
  rfl

private theorem heat_relative_entropy_logs (p ρ : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure ρ] {v t : ℝ} (hv : 0 < v) (ht : 0 < t)
    (hP : MemLp id 2 (HeatTail.heatLaw p v)) :
    (klDiv (HeatTail.heatLaw p v) (HeatTail.heatLaw ρ t)).toReal =
      ∫ z, (Real.log (HeatEquation.density p v z)-Real.log (HeatEquation.density ρ t z))
        ∂(HeatTail.heatLaw p v) := by
  let P := HeatTail.heatLaw p v
  let S := HeatTail.heatLaw ρ t
  let : IsProbabilityMeasure P := HeatEndpoint.isProbabilityMeasure_heatLaw p v
  let : IsProbabilityMeasure S := HeatEndpoint.isProbabilityMeasure_heatLaw ρ t
  let f := fun z => Real.log (HeatEquation.density p v z)-Real.log (HeatEquation.density ρ t z)
  have hMd (q : Measure E) [IsProbabilityMeasure q] {u : ℝ} (hu : 0 < u) :
      Measurable (HeatEquation.density q u) :=
    (HeatEquation.gaussian_density_contDiff_pos q hu).1.continuous.measurable
  have hf : Measurable f := (hMd p hv).log.sub (hMd ρ ht).log
  have hI : Integrable f P :=
    (positive_logDensity_pullback p hv hP).sub (positive_logDensity_pullback ρ ht hP)
  have hD : P = S.withDensity (fun z => ENNReal.ofReal (Real.exp (f z))) := by
    change HeatTail.heatLaw p v = (HeatTail.heatLaw ρ t).withDensity _
    rw [HeatTail.heatLaw_eq_densityLaw p hv,HeatTail.heatLaw_eq_densityLaw ρ ht]
    change ((volume : Measure E).withDensity (fun z => ENNReal.ofReal (HeatEquation.density p v z))) =
      ((volume : Measure E).withDensity (fun z => ENNReal.ofReal (HeatEquation.density ρ t z))).withDensity _
    have hn : Measurable (fun z => ENNReal.ofReal (HeatEquation.density ρ t z)) :=
      (hMd ρ ht).ennreal_ofReal
    have hf' : Measurable (fun z => ENNReal.ofReal (Real.exp (f z))) := hf.exp.ennreal_ofReal
    rw [← withDensity_mul _ hn hf']
    apply congrArg (Measure.withDensity volume)
    funext z
    have hp := (HeatEquation.gaussian_density_contDiff_pos p hv).2 z
    have hρ := (HeatEquation.gaussian_density_contDiff_pos ρ ht).2 z
    rw [Pi.mul_apply,← ENNReal.ofReal_mul hρ.le]
    congr 1
    dsimp only [f]
    rw [Real.exp_sub, Real.exp_log hp, Real.exp_log hρ]
    field_simp [hρ.ne']
  have h := (klDiv_reweight hf hI hD (P:=P) (by rw [klDiv_self]; exact ENNReal.zero_ne_top)).2
  rw [klDiv_self,ENNReal.toReal_zero,zero_add] at h
  exact h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Reverse Gaussian likelihood cost, with the opposite sign of the
forward momentum term. -/
theorem reverse_log_change {b : ℝ} (hb : 0 < b) (z y y' : E) :
    ‖z-y'‖^2/(2*b^2)-‖z-y‖^2/(2*b^2) =
      inner ℝ (y-y') (b⁻¹ • (z-y))/b + ‖y-y'‖^2/(2*b^2) := by
  rw [show z-y' = (z-y)+(y-y') by abel,norm_add_sq_real,real_inner_smul_right,
    real_inner_comm (y-y')]
  field_simp [hb.ne']
  ring

/-- The other upper bound in v13's current proof. The B marginal is the
true Gaussian smoothing of p, and L_B is the literal mixed log-density
ratio evaluated at B,B'. Exact posterior reweighting accounts for
the reference density at the moved endpoint. -/
theorem reverse_endpoint_upper (Q : Measure (E×E)) [IsProbabilityMeasure Q]
    (p ρ : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure ρ] {v b : ℝ}
    (hv : 0 < v) (hb : 0 < b) (hS : Q.snd = HeatTail.heatLaw p v)
    {T : E→E} (hT : Measurable T) (hPush : Q.snd.map T = HeatTail.heatLaw ρ (b^2))
    (hZ : MemLp (Prod.fst : E×E→E) 2 Q) (hB : MemLp (Prod.snd : E×E→E) 2 Q)
    (hρ : MemLp (id : E→E) 2 (HeatTail.heatLaw ρ (b^2)))
    (hF : klDiv Q (forwardReference ρ b) ≠ ⊤) :
    let R := forwardReference ρ b
    let Q' := Q.map (fun z : E×E => (z.1,T z.2))
    klDiv Q' R ≠ ⊤ ∧ (klDiv Q' R).toReal ≤ (klDiv Q R).toReal -
      (∫ z, (Real.log (HeatEquation.density p v z.2) -
        Real.log (HeatEquation.density ρ (b^2) (T z.2))) ∂Q) +
      ∫ z, (inner ℝ (z.2-T z.2) (b⁻¹ • (z.1-z.2))/b +
        ‖z.2-T z.2‖^2/(2*b^2)) ∂Q := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let R := forwardReference ρ b
  let Qs := Q.map Prod.swap
  let Rs := R.map Prod.swap
  let Q' := Q.map (fun z : E×E => (z.1,T z.2))
  let : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let : IsProbabilityMeasure Qs := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure Q' := (Measure.isProbabilityMeasure_map_iff
    ((measurable_fst.prodMk (hT.comp measurable_snd)).aemeasurable)).mpr inferInstance
  let q := HeatTail.heatLaw ρ (b^2)
  let : IsProbabilityMeasure q := HeatEndpoint.isProbabilityMeasure_heatLaw ρ (b^2)
  let K := posteriorKernel ρ b
  let : IsMarkovKernel K := posteriorKernel_markov ρ hb
  let d := fun z : E×E => GaussianPosterior.weight b z.1 z.2 / GaussianPosterior.normalizer ρ b z.1
  have hw : Measurable (Function.uncurry (GaussianPosterior.weight (E:=E) b)) := by
    unfold Function.uncurry GaussianPosterior.weight
    fun_prop
  have hNm : Measurable (GaussianPosterior.normalizer ρ b) := hw.stronglyMeasurable.integral_prod_right'.measurable
  have hd : Measurable d := hw.div (hNm.comp measurable_fst)
  have hP : ∀ z, 0 < d z := fun z => div_pos (Real.exp_pos _) (normalizer_pos_local ρ hb z.1)
  have hDT : MemLp (fun z : E×E => T z.2) 2 Q := memLp_map_snd hT (hPush.symm ▸ hρ)
  have hI₁ := ((hZ.sub hDT).integrable_norm_pow' (p:=2)).div_const (2*b^2)
  have hI₂ := ((hZ.sub hB).integrable_norm_pow' (p:=2)).div_const (2*b^2)
  change Integrable (fun z : E×E => ‖z.1-T z.2‖^2/(2*b^2)) Q at hI₁
  change Integrable (fun z : E×E => ‖z.1-z.2‖^2/(2*b^2)) Q at hI₂
  have hC₁ := positive_logDensity_pullback ρ (sq_pos_of_pos hb) hDT
  have hC₂ := positive_logDensity_pullback ρ (sq_pos_of_pos hb) hB
  have hK₁ := positive_logDensity_pullback p hv hB
  have hL : Integrable (fun z : E×E =>
      Real.log (d z.swap) - Real.log (d (T z.2,z.1))) Q := by
    refine ((hI₁.sub hI₂).add (hC₁.sub hC₂)).congr (Filter.Eventually.of_forall fun z => ?_)
    change ‖z.1-T z.2‖^2/(2*b^2)-‖z.1-z.2‖^2/(2*b^2) +
      (Real.log (HeatEquation.density ρ (b^2) (T z.2)) - Real.log (HeatEquation.density ρ (b^2) z.2)) =
      Real.log (d (z.2,z.1)) - Real.log (d (T z.2,z.1))
    simp only [d]
    rw [log_reverse ρ hb (z.2,z.1),log_reverse ρ hb (T z.2,z.1)]
    dsimp only
    ring
  have hLs : Integrable (fun z : E×E => Real.log (d z)-Real.log (d (T z.1,z.2))) Qs := by
    apply (integrable_map_measure (hd.log.sub
      (hd.comp ((hT.comp measurable_fst).prodMk measurable_snd)).log).aestronglyMeasurable
      measurable_swap.aemeasurable).2
    exact hL
  have hM : Qs.fst = Q.snd := by
    unfold Qs Measure.fst Measure.snd
    rw [Measure.map_map measurable_fst measurable_swap]
    rfl
  have hQ := Qs.disintegrate Qs.condKernel
  have hR : Rs = q ⊗ₘ K := reverse_reference_kernel ρ hb
  have hSw : klDiv Qs Rs = klDiv Q R := klDiv_swap
  have H := move_first_endpoint Qs.fst q Qs.condKernel K ρ
    hd hP (reverse_density_eq ρ b) hT (hM.symm ▸ hPush) (hQ.symm ▸ hLs)
    (hQ.symm ▸ hR ▸ hSw ▸ hF)
  dsimp only at H
  rw [hQ,← hR,hSw,hM] at H
  have hMaps : Qs.map (fun z : E×E => (T z.1,z.2)) = Q'.map Prod.swap := by
    have hU : Measurable (fun z : E×E => (T z.1,z.2)) :=
      (hT.comp measurable_fst).prodMk measurable_snd
    unfold Qs Q'
    have hU' : Measurable (fun z : E×E => (z.1,T z.2)) :=
      measurable_fst.prodMk (hT.comp measurable_snd)
    rw [Measure.map_map hU measurable_swap,Measure.map_map measurable_swap hU']
    rfl
  have hS' : klDiv (Q'.map Prod.swap) Rs = klDiv Q' R := klDiv_swap
  rw [hMaps,hS'] at H
  refine ⟨H.1,H.2.trans_eq ?_⟩
  have hPV : MemLp id 2 (HeatTail.heatLaw p v) := by
    rw [← hS]
    exact (memLp_map_measure_iff continuous_id.aestronglyMeasurable measurable_snd.aemeasurable).mpr hB
  have hLog : (klDiv Q.snd q).toReal = ∫ z : E×E,
      (Real.log (HeatEquation.density p v z.2)-Real.log (HeatEquation.density ρ (b^2) z.2)) ∂Q := by
    unfold q
    rw [hS,heat_relative_entropy_logs p ρ hv (sq_pos_of_pos hb) hPV,← hS]
    have hMeas (q : Measure E) [IsProbabilityMeasure q] {r : ℝ} (hr : 0 < r) :
        Measurable (fun z => Real.log (HeatEquation.density q r z)) :=
      (HeatEquation.gaussian_density_contDiff_pos q hr).1.continuous.measurable.log
    exact integral_map measurable_snd.aemeasurable
      ((hMeas p hv).sub (hMeas ρ (sq_pos_of_pos hb))).aestronglyMeasurable
  rw [hLog,show Qs = Q.map Prod.swap from rfl,
    integral_map measurable_swap.aemeasurable hLs.aestronglyMeasurable]
  have hF' : (fun z : E×E =>
      Real.log (d z.swap) - Real.log (d (T z.2,z.1))) =
      fun z => (‖z.1-T z.2‖^2/(2*b^2)-‖z.1-z.2‖^2/(2*b^2)) +
        (Real.log (HeatEquation.density ρ (b^2) (T z.2))-
          Real.log (HeatEquation.density ρ (b^2) z.2)) := by
    funext z
    change Real.log (d (z.2,z.1))-Real.log (d (T z.2,z.1)) = _
    simp only [d]
    rw [log_reverse ρ hb (z.2,z.1),log_reverse ρ hb (T z.2,z.1)]
    dsimp only
    ring
  change _ - _ + (∫ z, Real.log (d z.swap)-Real.log (d (T z.2,z.1)) ∂Q) = _
  have hSum := integral_add (hI₁.sub hI₂) (hC₁.sub hC₂)
  simp only [Pi.sub_apply] at hSum
  rw [hF',hSum]
  have hF'' : (fun z : E×E => ‖z.1-T z.2‖^2/(2*b^2) - ‖z.1-z.2‖^2/(2*b^2)) =
      fun z => inner ℝ (z.2-T z.2) (b⁻¹ • (z.1-z.2))/b + ‖z.2-T z.2‖^2/(2*b^2) := by
    funext z
    exact reverse_log_change hb z.1 z.2 (T z.2)
  have hS₁ := integral_sub hK₁ hC₁
  have hS₂ := integral_sub hK₁ hC₂
  have hS₃ := integral_sub hC₁ hC₂
  rw [hF'',hS₁,hS₂,hS₃]
  ring


private theorem retained_first_map (Γ : Measure (E×E)) [IsProbabilityMeasure Γ]
    (χ : Kernel E E) [IsMarkovKernel χ] :
    (retainedMove Γ χ).map (fun z : (E×E)×E => z.1.1) = Γ.fst := by
  change (retainedMove Γ χ).map (Prod.fst ∘ Prod.fst) = _
  have h : (retainedMove Γ χ).map Prod.fst = Γ := Measure.fst_compProd Γ _
  rw [← Measure.map_map measurable_fst measurable_fst,h]
  rfl

private theorem retained_second_map (Γ : Measure (E×E)) [IsProbabilityMeasure Γ]
    (χ : Kernel E E) [IsMarkovKernel χ] :
    (retainedMove Γ χ).map (fun z : (E×E)×E => z.1.2) = Γ.snd := by
  change (retainedMove Γ χ).map (Prod.snd ∘ Prod.fst) = _
  rw [← Measure.map_map measurable_snd measurable_fst,← Measure.fst,retainedMove,Measure.fst_compProd]
  rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem retained_other_map (Γ : Measure (E×E)) [IsProbabilityMeasure Γ]
    (χ : Kernel E E) [IsMarkovKernel χ] :
    (retainedMove Γ χ).map Prod.snd = (Γ.fst ⊗ₘ χ).snd := by
  rw [← retainedMove_old Γ χ,Measure.snd,
    Measure.map_map measurable_snd
      (show Measurable (fun z : (E×E)×E => (z.1.1,z.2)) from
        (measurable_fst.comp measurable_fst).prodMk measurable_snd)]
  rfl

private theorem retained_position_memLp (Γ : Measure (E×E)) [IsProbabilityMeasure Γ]
    (χ : Kernel E E) [IsMarkovKernel χ]
    (h₁ : MemLp id 2 Γ.fst) (h₂ : MemLp id 2 Γ.snd)
    (hy : MemLp id 2 (Γ.fst ⊗ₘ χ).snd) :
    MemLp (fun z : (E×E)×E => z.1.1) 2 (retainedMove Γ χ) ∧
    MemLp (fun z : (E×E)×E => z.1.2) 2 (retainedMove Γ χ) ∧
    MemLp (Prod.snd : (E×E)×E→E) 2 (retainedMove Γ χ) := by
  have h₁' : MemLp id 2 ((retainedMove Γ χ).map (fun z : (E×E)×E => z.1.1)) :=
    (retained_first_map Γ χ).symm ▸ h₁
  have h₂' : MemLp id 2 ((retainedMove Γ χ).map (fun z : (E×E)×E => z.1.2)) :=
    (retained_second_map Γ χ).symm ▸ h₂
  have hy' : MemLp id 2 ((retainedMove Γ χ).map Prod.snd) :=
    (retained_other_map Γ χ).symm ▸ hy
  exact ⟨h₁'.comp_of_map (measurable_fst.comp measurable_fst).aemeasurable,
    h₂'.comp_of_map (measurable_snd.comp measurable_fst).aemeasurable,
    hy'.comp_of_map measurable_snd.aemeasurable⟩

/-- The exact forward upper bound with a randomized endpoint from the
old/new position coupling. The retained momentum is W=(Z−B)/b. -/
theorem forward_random_endpoint_upper (Q Γ : Measure (E×E))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure Γ]
    (ρ : Measure E) [IsProbabilityMeasure ρ] {b : ℝ} (hb : 0 < b)
    (hOld : Γ.fst = Q.fst) (hNew : Γ.snd = ρ)
    (hZ : MemLp (id : E→E) 2 Q.fst) (hB : MemLp (id : E→E) 2 Q.snd)
    (hρ : MemLp (id : E→E) 2 ρ) (hF : klDiv Q (forwardReference ρ b) ≠ ⊤) :
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    let R := forwardReference ρ b
    let χ := Q.condKernel
    let Q' := movedLaw Γ χ
    klDiv Q' R ≠ ⊤ ∧ (klDiv Q' R).toReal ≤
      (klDiv Q R).toReal - (klDiv Q.fst ρ).toReal +
        ∫ z : (E×E)×E, (-inner ℝ (z.1.1-z.1.2) (b⁻¹ • (z.1.1-z.2))/b +
          ‖z.1.1-z.1.2‖^2/(2*b^2)) ∂(retainedMove Γ χ) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let χ := Q.condKernel
  let K := gaussianStep (id : E→E) (b^2)
  let : IsMarkovKernel K := gaussianStep_markov id measurable_id _
  let T := retainedMove Γ χ
  have hQ : Γ.fst ⊗ₘ χ = Q := hOld ▸ Q.disintegrate χ
  have hR := forwardReference_eq ρ hb.le
  let d := fun z : E×E => GaussianPosterior.prefactor E b * GaussianPosterior.weight b z.1 z.2
  have hd : Measurable d := by unfold d GaussianPosterior.weight; fun_prop
  have hP : ∀ z, 0 < d z := by intro z; unfold d GaussianPosterior.prefactor GaussianPosterior.weight; positivity
  obtain ⟨hX,hX',hY⟩ := retained_position_memLp Γ χ (hOld.symm ▸ hZ) (hNew.symm ▸ hρ)
    (hQ.symm ▸ hB)
  have hI₁ := ((hY.sub hX').integrable_norm_pow' (p:=2)).div_const (2*b^2)
  have hI₂ := ((hY.sub hX).integrable_norm_pow' (p:=2)).div_const (2*b^2)
  have hL : Integrable (fun z : (E×E)×E => Real.log (d (z.1.1,z.2))-
      Real.log (d (z.1.2,z.2))) T := by
    refine (hI₁.sub hI₂).congr (Filter.Eventually.of_forall fun z => ?_)
    change ‖z.2-z.1.2‖^2/(2*b^2)-‖z.2-z.1.1‖^2/(2*b^2) =
      Real.log (d (z.1.1,z.2))-Real.log (d (z.1.2,z.2))
    simp only [d]
    rw [log_forward b (z.1.1,z.2),log_forward b (z.1.2,z.2)]
    dsimp only
    ring
  have hf : klDiv (Γ.fst ⊗ₘ χ) (Γ.snd ⊗ₘ K) ≠ ⊤ := by
    rw [hQ,hNew,← hR]
    exact hF
  have H := randomized_endpoint_upper Γ χ K (volume : Measure E) hd hP
    (gaussian_density hb) hL hf
  dsimp only at H
  rw [hQ,hNew,← hR,hOld] at H
  refine ⟨H.1,H.2.trans_eq ?_⟩
  congr 1
  apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [d]
  rw [log_forward b (z.1.1,z.2),log_forward b (z.1.2,z.2)]
  have hh := forward_log_change hb z.1.1 z.2 z.1.2
  dsimp only
  linarith only [hh]

/-- Exact reverse entropy upper bound with the true mixed log density
at the original and moved B and a randomized B′. -/
theorem reverse_random_endpoint_upper (Q Γ : Measure (E×E))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure Γ] (p ρ : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure ρ] {v b : ℝ}
    (hv : 0 < v) (hb : 0 < b) (hS : Q.snd = HeatTail.heatLaw p v)
    (hOld : Γ.fst = Q.snd) (hNew : Γ.snd = HeatTail.heatLaw ρ (b^2))
    (hZ : MemLp (id : E→E) 2 Q.fst) (hB : MemLp (id : E→E) 2 Q.snd)
    (hρ : MemLp (id : E→E) 2 (HeatTail.heatLaw ρ (b^2)))
    (hF : klDiv Q (forwardReference ρ b) ≠ ⊤) :
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    let Qs := Q.map Prod.swap
    let : IsProbabilityMeasure Qs :=
      (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
    let R := forwardReference ρ b
    let χ := Qs.condKernel
    let T := retainedMove Γ χ
    let Q' := (movedLaw Γ χ).map Prod.swap
    klDiv Q' R ≠ ⊤ ∧ (klDiv Q' R).toReal ≤ (klDiv Q R).toReal -
      (∫ z : (E×E)×E, (Real.log (HeatEquation.density p v z.1.1) -
        Real.log (HeatEquation.density ρ (b^2) z.1.2)) ∂T) +
      ∫ z : (E×E)×E, (inner ℝ (z.1.1-z.1.2) (b⁻¹ • (z.2-z.1.1))/b +
        ‖z.1.1-z.1.2‖^2/(2*b^2)) ∂T := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let Qs := Q.map Prod.swap
  let : IsProbabilityMeasure Qs :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
  let R := forwardReference ρ b
  let : IsProbabilityMeasure R :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let Rs := R.map Prod.swap
  let χ := Qs.condKernel
  let T := retainedMove Γ χ
  let Q' := movedLaw Γ χ
  let K := posteriorKernel ρ b
  let : IsMarkovKernel K := posteriorKernel_markov ρ hb
  have hM : Qs.fst = Q.snd := by unfold Qs Measure.fst Measure.snd; rw [Measure.map_map measurable_fst measurable_swap]; rfl
  have hM' : Qs.snd = Q.fst := by unfold Qs Measure.fst Measure.snd; rw [Measure.map_map measurable_snd measurable_swap]; rfl
  have hQ : Γ.fst ⊗ₘ χ = Qs := (hOld.trans hM.symm) ▸ Qs.disintegrate χ
  have hR : Rs = (HeatTail.heatLaw ρ (b^2)) ⊗ₘ K := reverse_reference_kernel ρ hb
  have hSw : klDiv Qs Rs = klDiv Q R := klDiv_swap
  let d := fun z : E×E => GaussianPosterior.weight b z.1 z.2 / GaussianPosterior.normalizer ρ b z.1
  have hw : Measurable (Function.uncurry (GaussianPosterior.weight (E:=E) b)) := by
    unfold Function.uncurry GaussianPosterior.weight
    fun_prop
  have hNm : Measurable (GaussianPosterior.normalizer ρ b) :=
    hw.stronglyMeasurable.integral_prod_right'.measurable
  have hd : Measurable d := hw.div (hNm.comp measurable_fst)
  have hP : ∀ z, 0 < d z := fun z => div_pos (Real.exp_pos _) (normalizer_pos_local ρ hb z.1)
  obtain ⟨hX,hX',hY⟩ := retained_position_memLp Γ χ (hOld.symm ▸ hB) (hNew.symm ▸ hρ)
    (hQ.symm ▸ hM'.symm ▸ hZ)
  have hI₁ := ((hY.sub hX').integrable_norm_pow' (p:=2)).div_const (2*b^2)
  have hI₂ := ((hY.sub hX).integrable_norm_pow' (p:=2)).div_const (2*b^2)
  change Integrable (fun z : (E×E)×E => ‖z.2-z.1.2‖^2/(2*b^2)) T at hI₁
  change Integrable (fun z : (E×E)×E => ‖z.2-z.1.1‖^2/(2*b^2)) T at hI₂
  have hC₁ := positive_logDensity_pullback ρ (sq_pos_of_pos hb) hX'
  have hC₂ := positive_logDensity_pullback ρ (sq_pos_of_pos hb) hX
  have hK₁ := positive_logDensity_pullback p hv hX
  have hRel : (fun z : (E×E)×E => Real.log (d (z.1.1,z.2))-Real.log (d (z.1.2,z.2))) =
      fun z =>
        (‖z.2-z.1.2‖^2/(2*b^2)-‖z.2-z.1.1‖^2/(2*b^2)) +
        (Real.log (HeatEquation.density ρ (b^2) z.1.2)-Real.log (HeatEquation.density ρ (b^2) z.1.1)) := by
    funext z
    simp only [d]
    rw [log_reverse ρ hb (z.1.1,z.2),log_reverse ρ hb (z.1.2,z.2)]
    dsimp only
    ring
  have hL : Integrable (fun z : (E×E)×E =>
      Real.log (d (z.1.1,z.2))-Real.log (d (z.1.2,z.2))) T := by
    rw [hRel]
    exact (hI₁.sub hI₂).add (hC₁.sub hC₂)
  have hf : klDiv (Γ.fst ⊗ₘ χ) (Γ.snd ⊗ₘ K) ≠ ⊤ := by
    rw [hQ,hNew,← hR,hSw]
    exact hF
  have H := randomized_endpoint_upper Γ χ K ρ hd hP (reverse_density_eq ρ b) hL hf
  dsimp only at H
  rw [hQ,hNew,← hR,hSw,hOld] at H
  have hSwap : klDiv (Q'.map Prod.swap) R = klDiv Q' Rs := by
    have hm : IsFiniteMeasure (R.map Prod.swap) := Measure.isFiniteMeasure_map R Prod.swap
    have he : klDiv (Q'.map Prod.swap) (Rs.map Prod.swap) = klDiv Q' Rs := klDiv_swap
    unfold Rs at he
    rw [Measure.map_map measurable_swap measurable_swap,show (Prod.swap ∘ Prod.swap : E×E→E×E) = id
      by funext z; rcases z with ⟨x,y⟩; rfl,Measure.map_id] at he
    exact he
  dsimp only
  change klDiv (Q'.map Prod.swap) R ≠ ⊤ ∧ (klDiv (Q'.map Prod.swap) R).toReal ≤ _
  rw [hSwap]
  refine ⟨H.1,H.2.trans_eq ?_⟩
  have hPV : MemLp id 2 (HeatTail.heatLaw p v) := hS ▸ hB
  have hLog : (klDiv Q.snd (HeatTail.heatLaw ρ (b^2))).toReal = ∫ z : (E×E)×E,
      (Real.log (HeatEquation.density p v z.1.1)-Real.log (HeatEquation.density ρ (b^2) z.1.1)) ∂T := by
    rw [hS,heat_relative_entropy_logs p ρ hv (sq_pos_of_pos hb) hPV,← hS,← hOld,
      ← retained_first_map Γ χ]
    have hMeas (q : Measure E) [IsProbabilityMeasure q] {r : ℝ} (hr : 0 < r) :
        Measurable (fun z => Real.log (HeatEquation.density q r z)) :=
      (HeatEquation.gaussian_density_contDiff_pos q hr).1.continuous.measurable.log
    exact integral_map (measurable_fst.comp measurable_fst).aemeasurable
      ((hMeas p hv).sub (hMeas ρ (sq_pos_of_pos hb))).aestronglyMeasurable
  rw [hLog,hRel]
  have hSum := integral_add (hI₁.sub hI₂) (hC₁.sub hC₂)
  simp only [Pi.sub_apply] at hSum
  rw [hSum]
  have hCross : (fun z : (E×E)×E => ‖z.2-z.1.2‖^2/(2*b^2)-‖z.2-z.1.1‖^2/(2*b^2)) =
      fun z => inner ℝ (z.1.1-z.1.2) (b⁻¹ • (z.2-z.1.1))/b + ‖z.1.1-z.1.2‖^2/(2*b^2) := by
    funext z
    exact reverse_log_change hb z.2 z.1.1 z.1.2
  rw [hCross,integral_sub hK₁ hC₁,integral_sub hK₁ hC₂,integral_sub hC₁ hC₂]
  ring

end
end ColdStartV13.KineticGaussianEndpoints

#print axioms ColdStartV13.KineticGaussianEndpoints.forward_log_change
#print axioms ColdStartV13.KineticGaussianEndpoints.forward_endpoint_upper
#print axioms ColdStartV13.KineticGaussianEndpoints.reverse_endpoint_upper
#print axioms ColdStartV13.KineticGaussianEndpoints.forward_random_endpoint_upper
#print axioms ColdStartV13.KineticGaussianEndpoints.reverse_random_endpoint_upper
