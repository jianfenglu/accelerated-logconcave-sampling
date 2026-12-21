import ColdStartV13.HeatMixedJets
import ColdStartV13.FisherHeatReaction

/-!
# Differentiation of the actual Fisher density in heat time

The relative Fisher information is differentiable at any strictly
positive variance for a fourth-moment numerator law, without any moment
condition on the denominator law. Its derivative is the integrated
pointwise heat-time tangent. To turn this into the signed spatial
Bochner formula still requires matching that tangent to spatial jets.
-/

namespace ColdStartV13.FisherHeatTime

open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.HeatMixedJets
open ColdStartV13.RelativeDeBruijn
open scoped Topology Laplacian ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def scoreTangent (p : Measure E) (u : ℝ) (y e : E) : ℝ :=
  signedMoment p u y e 1/(2*u^3*normalizer p u y) -
    (signedMoment p u y e 0/normalizer p u y) *
    (1/u^2+(secondIntegral p u y/normalizer p u y)/(2*u^3))

theorem scoreTangent_window (p : Measure E) [IsProbabilityMeasure p]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (e : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Set.Icc a b, ∀ y,
      |scoreTangent p u y e| ≤ C*growth1 y^3 := by
  obtain ⟨C₁,hC₁,h₁⟩ := signedMoment_normalized_le p ha hab 0 e
  obtain ⟨C₃,hC₃,h₃⟩ := signedMoment_normalized_le p ha hab 1 e
  obtain ⟨M,hM,hMdata⟩ := normalized_second_le_growth p ha hab
  refine ⟨C₃/(2*a^3)+C₁*(1/a^2+M/(2*a^3)), by positivity,?_⟩
  intro u hu y
  have hup := ha.trans_le hu.1
  have hZ : 0 < normalizer p u y := by
    have h := (gaussian_density_contDiff_pos p hup).2 y
    have hp : 0 < prefactor E u := by unfold prefactor; positivity
    exact pos_of_mul_pos_right h hp.le
  have hJ : 0 ≤ secondIntegral p u y / normalizer p u y := by
    apply div_nonneg _ hZ.le
    exact integral_nonneg fun _ => by unfold weight; positivity
  have hg : 1 ≤ growth1 y := le_add_of_nonneg_right (norm_nonneg y)
  have hgn := zero_le_one.trans hg
  have ha3 : 2*a^3 ≤ 2*u^3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hu.1 3) (by norm_num)
  have ha2 : a^2 ≤ u^2 := pow_le_pow_left₀ ha.le hu.1 2
  have hF₁ := h₁ u hu y
  have hF₃ := h₃ u hu y
  simp only [mul_zero,zero_add,pow_one] at hF₁
  change |signedMoment p u y e 1 / normalizer p u y| ≤ C₃*growth1 y^3 at hF₃
  unfold scoreTangent
  have he : signedMoment p u y e 1/(2*u^3*normalizer p u y) =
      (signedMoment p u y e 1/normalizer p u y)/(2*u^3) := by ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_of_pos (show 0 < 2*u^3 by positivity),abs_mul,
    abs_of_nonneg (show 0 ≤ 1/u^2+(secondIntegral p u y/normalizer p u y)/(2*u^3)
      by positivity)]
  have hLA :
      |signedMoment p u y e 1/normalizer p u y|/(2*u^3) ≤ C₃/(2*a^3)*growth1 y^3 :=
    ((div_le_div_of_nonneg_right hF₃ (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) ha3)).trans_eq (by ring)
  have hLB :
      1/u^2+(secondIntegral p u y/normalizer p u y)/(2*u^3) ≤
        (1/a^2+M/(2*a^3))*growth1 y^2 := by
    have hS := hMdata u hu y
    change secondIntegral p u y / normalizer p u y ≤ M*growth1 y^2 at hS
    rw [add_mul]
    apply add_le_add
    · exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) ha2).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hg))
    · exact ((div_le_div_of_nonneg_right hS (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) ha3)).trans_eq (by ring)
  have hN := mul_le_mul hF₁ hLB (by positivity) (by positivity)
  exact (add_le_add hLA hN).trans_eq (by ring)

theorem density_growth4_integrable (p : Measure E) [IsProbabilityMeasure p]
    (hp : MemLp (fun x : E => x) 4 p) {v : ℝ} (hv : 0 < v) :
    Integrable (fun y => growth1 y^4 * density p v y) (volume : Measure E) := by
  let G := stdGaussian E
  let f : E × E → E := fun z => z.1+Real.sqrt v • z.2
  have hg : MemLp (fun x : E => x) 4 G := IsGaussian.memLp_id G 4 (by norm_num)
  have hf : Measurable f := by dsimp only [f]; fun_prop
  have hLp : MemLp f 4 (p.prod G) := (hp.comp_fst G).add ((hg.comp_snd p).const_smul _)
  have hMp : MemLp (fun x : E => x) 4 ((p.prod G).map f) :=
    (memLp_map_measure_iff continuous_id'.aestronglyMeasurable hf.aemeasurable).mpr hLp
  have hw : Integrable (fun y : E => ‖y‖ ^ (4:ℕ)) ((p.prod G).map f) := by
    simpa using hMp.integrable_norm_pow'
  change Integrable (fun y : E => ‖y‖^4)
    ((p.prod (stdGaussian E)).map (fun z => z.1+Real.sqrt v • z.2)) at hw
  rw [gaussian_observation_density p hv] at hw
  obtain ⟨hC,hPos⟩ := gaussian_density_contDiff_pos p hv
  have hmeas : AEMeasurable (fun y => ENNReal.ofReal (density p v y)) (volume : Measure E) :=
    hC.continuous.measurable.ennreal_ofReal.aemeasurable
  have hi := (integrable_withDensity_iff_integrable_smul₀' hmeas
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hw
  simp only [smul_eq_mul] at hi
  have hi' : Integrable (fun y => (density p v y)*‖y‖^4) (volume : Measure E) := by
    convert hi using 1
    funext y
    rw [ENNReal.toReal_ofReal (hPos y).le]
  have hB := ((density_integrable_volume p hv).const_mul 16).add (hi'.const_mul 16)
  have hcont : Continuous (fun y => growth1 y^4 * density p v y) := by
    unfold growth1
    fun_prop
  refine hB.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  simp only [Pi.add_apply, Real.norm_of_nonneg (show 0 ≤ growth1 y^4*density p v y from
    mul_nonneg (by positivity) (hPos y).le)]
  change growth1 y^4*density p v y ≤ 16*density p v y+16*(density p v y*‖y‖^4)
  have h : growth1 y^4 ≤ 16+16*‖y‖^4 := by
    unfold growth1
    by_cases hy : ‖y‖ ≤ 1
    · exact (pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖y‖)
        (by linarith only [hy] : 1+‖y‖ ≤ 2) 4).trans
        (by norm_num)
    · have h' : 1+‖y‖ ≤ 2*‖y‖ := by linarith only [le_of_not_ge hy]
      have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖y‖) h' 4
      rw [mul_pow] at hh
      nlinarith only [hh]
  nlinarith only [mul_le_mul_of_nonneg_right h (hPos y).le]


def scoreDifference (p q : Measure E) (u : ℝ) (y e : E) : ℝ :=
  directional (fun z => Real.log (density p u z)) e y -
  directional (fun z => Real.log (density q u z)) e y

def directionalFisherTangent (p q : Measure E) (u : ℝ) (y e : E) : ℝ :=
  (Δ (density p u)) y / 2 * scoreDifference p q u y e^2 +
    2*density p u y*scoreDifference p q u y e*(scoreTangent p u y e-scoreTangent q u y e)

theorem directionalFisher_hasDerivAt (p q : Measure E) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] {u : ℝ} (hu : 0 < u) (y e : E) :
    HasDerivAt (fun t => density p t y*scoreDifference p q t y e^2)
      (directionalFisherTangent p q u y e) u := by
  have hs := (log_density_directional_time_hasDerivAt p hu y e).sub
    (log_density_directional_time_hasDerivAt q hu y e)
  change HasDerivAt (fun t => scoreDifference p q t y e)
    (scoreTangent p u y e-scoreTangent q u y e) u at hs
  convert (gaussian_density_heat_PDE p hu y).mul (hs.pow 2) using 1
  simp only [directionalFisherTangent, Nat.cast_ofNat, Nat.reduceSubDiff, pow_one, Pi.pow_apply]
  ring

private theorem continuous_scoreDifference (p q : Measure E) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] {u : ℝ} (hu : 0 < u) (e : E) :
    Continuous (fun y => scoreDifference p q u y e) := by
  have h (w : Measure E) [IsProbabilityMeasure w] :
      Continuous (directional (fun z => Real.log (density w u z)) e) := by
    obtain ⟨hC,hP⟩ := gaussian_density_contDiff_pos w hu
    exact ((hC.log fun y => (hP y).ne').fderiv_right (m:=0) (by norm_num)).continuous.clm_apply
      continuous_const
  exact (h p).sub (h q)

private theorem measurable_scoreTangent (p : Measure E) [IsProbabilityMeasure p] (u : ℝ) (e : E) :
    Measurable (fun y => scoreTangent p u y e) := by
  have h_sM (k : ℕ) : Measurable (fun y => signedMoment p u y e k) := by
    have hC : Continuous (fun z : E×E => weight u z.1 z.2*inner ℝ e (z.2-z.1)*
        ‖z.2-z.1‖^(2*k)) := by unfold weight; fun_prop
    exact (hC.stronglyMeasurable.integral_prod_right' (ν:=p)).measurable
  have h_Z : Measurable (normalizer p u) := by
    have hC : Continuous (fun z : E×E => weight u z.1 z.2) := by unfold weight; fun_prop
    exact (hC.stronglyMeasurable.integral_prod_right' (ν:=p)).measurable
  have h_M : Measurable (secondIntegral p u) := by
    have hC : Continuous (fun z : E×E => weight u z.1 z.2*‖z.2-z.1‖^2) := by unfold weight; fun_prop
    exact (hC.stronglyMeasurable.integral_prod_right' (ν:=p)).measurable
  unfold scoreTangent
  fun_prop

private theorem scoreDifference_window (p q : Measure E) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (e : E) (he : ‖e‖ = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Set.Icc a b, ∀ y, |scoreDifference p q u y e| ≤ C*growth1 y := by
  obtain ⟨P,hP,hPdata⟩ := spatial_window_bounds p ha hab
  obtain ⟨Q,hQ,hQdata⟩ := spatial_window_bounds q ha hab
  refine ⟨P+Q,by positivity,fun u hu y => ?_⟩
  have hp : (fun z => Real.log (density p u z)) = fun z => -potential p u z := by
    ext z; simp only [potential,neg_neg]
  have hq : (fun z => Real.log (density q u z)) = fun z => -potential q u z := by
    ext z; simp only [potential,neg_neg]
  unfold scoreDifference directional
  rw [hp,hq,fderiv_fun_neg,fderiv_fun_neg,neg_apply,neg_apply,add_mul]
  exact (abs_sub _ _).trans (by
    simp only [abs_neg]
    exact add_le_add (hPdata u hu y e he).1 (hQdata u hu y e he).1)

private theorem directionalFisherTangent_window (p q : Measure E) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (e : E) (he : ‖e‖ = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Set.Icc a b, ∀ y,
      |directionalFisherTangent p q u y e| ≤ C*(growth1 y)^4*density p (2*b) y ∧
      |density p u y*scoreDifference p q u y e^2| ≤ C*(growth1 y)^4*density p (2*b) y := by
  obtain ⟨A,hA,hdata⟩ := time_window_bounds p ha hab
  obtain ⟨C,hC,hS⟩ := scoreDifference_window p q ha hab e he
  obtain ⟨P,hP,hPt⟩ := scoreTangent_window p ha hab e
  obtain ⟨Q,hQ,hQt⟩ := scoreTangent_window q ha hab e
  let D := A^2*C^2/2+2*A*C*(P+Q)
  let B := A*C^2
  have hD : 0 ≤ D := by unfold D; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨D+B,by positivity,fun u hu y => ?_⟩
  have hup := ha.trans_le hu.1
  have hg₁ : 1 ≤ growth1 y := le_add_of_nonneg_right (norm_nonneg _)
  have hg := zero_le_one.trans hg₁
  have hdp := (gaussian_density_contDiff_pos p hup).2 y
  have hW := (gaussian_density_contDiff_pos p (show 0 < 2*b by linarith only [ha,hab])).2 y
  have hZ := (hdata u hu y).1
  have hL := (hdata u hu y).2.2.2
  have hsc := hS u hu y
  have htd : |scoreTangent p u y e - scoreTangent q u y e| ≤ (P+Q)*growth1 y^3 :=
    (abs_sub _ _).trans (by rw [add_mul]; exact add_le_add (hPt u hu y) (hQt u hu y))
  have hsc2 := pow_le_pow_left₀ (abs_nonneg _) hsc 2
  rw [mul_pow] at hsc2
  have haL : |(Δ (density p u)) y| ≤ A^2*(growth1 y)^2*density p (2*b) y :=
    hL.trans ((mul_le_mul_of_nonneg_left hZ (by unfold growth2; positivity)).trans_eq (by
      unfold growth2; ring))
  have hfirst : |(Δ (density p u)) y/2*scoreDifference p q u y e^2| ≤
      (A^2*C^2/2)*(growth1 y)^4*density p (2*b) y := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : 0 < (2:ℝ)), abs_pow]
    exact (mul_le_mul (div_le_div_of_nonneg_right haL (by norm_num)) hsc2
      (by positivity) (by positivity)).trans_eq (by ring)
  have hsecond : |2*density p u y*scoreDifference p q u y e*
      (scoreTangent p u y e-scoreTangent q u y e)| ≤
        (2*A*C*(P+Q))*(growth1 y)^4*density p (2*b) y := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : 0 < (2:ℝ)),abs_of_pos hdp]
    exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hZ (by norm_num)) hsc
      (abs_nonneg _) (by positivity)) htd (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hbase : 0 ≤ (growth1 y)^4*density p (2*b) y := by positivity
  constructor
  · apply (abs_add_le _ _).trans
    change |(Δ (density p u)) y/2 * scoreDifference p q u y e^2| +
      |2*density p u y*scoreDifference p q u y e*(scoreTangent p u y e-scoreTangent q u y e)| ≤ _
    have h := (add_le_add hfirst hsecond).trans_eq
      (show _ = D*((growth1 y)^4*density p (2*b) y) by unfold D; ring)
    exact h.trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) hbase).trans_eq (by ring))
  · rw [abs_mul,abs_of_pos hdp,abs_pow]
    have hg₂ : (growth1 y)^2 ≤ (growth1 y)^4 := by
      exact pow_le_pow_right₀ hg₁ (by norm_num)
    exact ((mul_le_mul hZ (hsc2.trans (mul_le_mul_of_nonneg_left hg₂ (sq_nonneg C)))
      (by positivity) (by positivity)).trans_eq
        (show _ = B*((growth1 y)^4*density p (2*b) y) by unfold B; ring)).trans
          ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD) hbase).trans_eq (by ring))

open AutoSamplingTheory.TechnicalLemmas.Analysis.Calculus in
private theorem directionalFisher_hasDerivAt_integral (p q : Measure E) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] (hp : MemLp (fun x : E => x) 4 p)
    {v : ℝ} (hv : 0 < v) (e : E) (he : ‖e‖ = 1) :
    HasDerivAt (fun u => ∫ y, density p u y*scoreDifference p q u y e^2)
      (∫ y, directionalFisherTangent p q v y e) v := by
  let a := v/2
  let b := 2*v
  let s := Set.Ioo a b
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hb := ha.trans_le hab
  have hs : s ∈ 𝓝 v := Ioo_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith)
  have hvs : v ∈ s := ⟨by dsimp [a]; linarith,by dsimp [b]; linarith⟩
  obtain ⟨C,hC,hBd⟩ := directionalFisherTangent_window p q ha hab e he
  let F := fun u y => density p u y*scoreDifference p q u y e^2
  let G := fun u y => directionalFisherTangent p q u y e
  let B := fun y => C*(growth1 y)^4*density p (2*b) y
  have hB : Integrable B volume := by
    have h := (density_growth4_integrable p hp (show 0 < 2*b by positivity)).const_mul C
    convert h using 1
    funext y
    unfold B
    ring
  have hF (u : ℝ) (hu : 0 < u) : AEStronglyMeasurable (F u) (volume : Measure E) :=
    (((gaussian_density_contDiff_pos p hu).1.continuous).mul
      ((continuous_scoreDifference p q hu e).pow 2)).aestronglyMeasurable
  have hG : AEStronglyMeasurable (G v) (volume : Measure E) := by
    have hL := (Laplacian.continuous_laplacian_of_contDiff_two
      (gaussian_density_contDiff_pos p hv).1).measurable
    have hD := (gaussian_density_contDiff_pos p hv).1.continuous.measurable
    have hS := (continuous_scoreDifference p q hv e).measurable
    have hPt := measurable_scoreTangent p v e
    have hQt := measurable_scoreTangent q v e
    unfold G directionalFisherTangent
    exact Measurable.aestronglyMeasurable (by fun_prop)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Filter.mem_of_superset (Ioi_mem_nhds hv) (fun u hu => hF u hu))
    (hB.mono' (hF v hv) (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact (hBd v ⟨hvs.1.le,hvs.2.le⟩ y).2))
    hG (Eventually.of_forall fun y u hu => by
      rw [Real.norm_eq_abs]; exact (hBd u ⟨hu.1.le,hu.2.le⟩ y).1)
    hB (Eventually.of_forall fun y u hu =>
      directionalFisher_hasDerivAt p q (ha.trans hu.1) y e)).2

open Lean Elab Term Meta in
local elab "fisher_squared_directions%" : term => do
  let mod := `ColdStartV13.RelativeDeBruijn
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ `squared_sum_directions))

theorem gaussian_relativeFisher_hasDerivAt {ι : Type*} [Fintype ι] (basis : OrthonormalBasis ι ℝ E)
    (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hp : MemLp (fun x : E => x) 4 p) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (ColdStartV13.HeatEndpoint.relativeFisher p q)
      (∑ i, ∫ y, directionalFisherTangent p q v y (basis i)) v := by
  have hd (i : ι) := directionalFisher_hasDerivAt_integral p q hp hv (basis i)
    (basis.orthonormal.norm_eq_one i)
  have he : (fun u => ∑ i, ∫ y, density p u y*scoreDifference p q u y (basis i)^2) =ᶠ[𝓝 v]
      ColdStartV13.HeatEndpoint.relativeFisher p q := by
    refine Filter.mem_of_superset (Ioi_mem_nhds hv) fun u hu => ?_
    have hpu : 0 < u := hu
    change _ = ∫ y, ‖fderiv ℝ (logRatio (density p u) (density q u)) y‖^2 ∂(heatLaw p u)
    rw [← fisherDensity_integral_eq_heatLaw p q hpu]
    have hI (i : ι) : Integrable (fun y => density p u y*scoreDifference p q u y (basis i)^2)
        (volume : Measure E) := by
      obtain ⟨C,_,hB⟩ := directionalFisherTangent_window p q hpu (le_refl u) (basis i)
        (basis.orthonormal.norm_eq_one i)
      have h := (density_growth4_integrable p hp (show 0 < 2*u by positivity)).const_mul C
      refine h.mono' (((gaussian_density_contDiff_pos p hpu).1.continuous.mul
        ((continuous_scoreDifference p q hpu (basis i)).pow 2))).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs]
      exact (hB u ⟨le_rfl,le_rfl⟩ y).2.trans_eq (by ring)
    change (∑ i, ∫ y, density p u y*scoreDifference p q u y (basis i)^2) =
      ∫ y, fisherDensity (density p u) (density q u) y
    rw [← integral_finsetSum _ (fun i _ => hI i)]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    unfold fisherDensity
    have hscore (i : ι) :
        scoreDifference p q u y (basis i) =
          directional (logRatio (density p u) (density q u)) (basis i) y := by
      unfold scoreDifference directional logRatio
      have hpC := (gaussian_density_contDiff_pos p hpu)
      have hqC := (gaussian_density_contDiff_pos q hpu)
      rw [fderiv_fun_sub ((hpC.1.differentiable (by norm_num) y).log (hpC.2 y).ne')
        ((hqC.1.differentiable (by norm_num) y).log (hqC.2 y).ne'), sub_apply]
    simp_rw [hscore]
    rw [← Finset.mul_sum, (fisher_squared_directions%) basis]
  exact (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => hd i)).congr_of_eventuallyEq he.symm

end
end ColdStartV13.FisherHeatTime
