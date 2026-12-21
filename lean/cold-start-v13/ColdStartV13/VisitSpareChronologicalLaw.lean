import ColdStartV13.VisitSparePrecisionSpeed
import ColdStartV13.VisitSubarrayCoordinates
import ColdStartV13.GaussianObservationTwo

namespace ColdStartV13.VisitSpareChronologicalLaw
open MeasureTheory ProbabilityTheory WithLp ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSpareAttenuation
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitSparePrecisionSpeed ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.GaussianObservationTwo
noncomputable section

def spareTransition {m d : ℕ} (j : Fin m) (c : ℝ)
    (z : ArraySpace m d) (G : Space d) : ArraySpace m d :=
  shrink (lift (basis j)) c z + √(1-c^2) • lift (basis j) G

theorem spareTransition_keeps {m d : ℕ} (j : Fin m) (c : ℝ)
    (z : ArraySpace m d) (G : Space d) (i : Fin m × Fin d) (hi : i.1 ≠ j) :
    spareTransition j c z G i = z i := by
  unfold spareTransition
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, shrink_spare_apply, lift_apply, basis, hi]

theorem gaussian_linear_pair {d : ℕ} (a b : ℝ) (hab : a^2+b^2=1) :
    ((stdGaussian (Space d)).prod (stdGaussian (Space d))).map
      (fun z : Space d × Space d => a • z.1 + b • z.2) = stdGaussian (Space d) := by
  let R := rotate (E:=Space d) a (-b)
  have hR : ((stdGaussian (Space d)).prod (stdGaussian (Space d))).map R =
      (stdGaussian (Space d)).prod (stdGaussian (Space d)) := by
    apply stdGaussian_prod_rotate
    simpa only [neg_sq] using hab
  have hF : (fun z : Space d × Space d => a • z.1 + b • z.2) = Prod.fst ∘ R := by
    funext z
    change _ = a • z.1 - (-b) • z.2
    simp
  rw [hF, ← Measure.map_map measurable_fst R.continuous.measurable, hR,
    Measure.map_fst_prod, measure_univ, one_smul]

theorem spare_transition_acts {m d : ℕ} (e : Fin m → ℝ) (j : Fin m)
    (a c σ : ℝ) (P : Space d) (Y : ArraySpace m d)
    (W G : Space d) (hσ : σ ≠ 0) :
    spareTransition j c (attenuateSample (lift e) (lift (basis j)) a (√(1-a^2)) P (Y,W)) G =
      attenuateSample (lift e) (lift (basis j)) (a*c) σ P
        (Y, ((c*√(1-a^2))/σ) • W + (√(1-c^2)/σ) • G) := by
  ext i
  by_cases hi : i.1=j
  · simp only [spareTransition, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      shrink_spare_apply, lift_apply, basis, hi, ite_true, one_mul, attenuation_changes_only_spare]
    field_simp
    ring
  · simp [spareTransition, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      shrink_spare_apply, lift_apply, basis, hi, attenuation_changes_only_spare]

/-- The exact high-then-low spare attenuation has the same low joint source
law as direct attenuation. The full latent variable is kept in the map. -/
theorem chronological_spare_joint_law {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (e : Fin m → ℝ) (j : Fin m)
    {a c : ℝ} (ha : a^2 ≤ 1) (hc : c^2 < 1)
    {P : Ω → Space d} (hP : Measurable P) {Y : Ω → ArraySpace m d} (hY : Measurable Y) :
    let γ := stdGaussian (Space d)
    ((μ.prod (γ.prod γ)).map (fun w =>
       (w.1,spareTransition j c
         (attenuateSample (lift e) (lift (basis j)) a (√(1-a^2)) (P w.1) (Y w.1,w.2.1)) w.2.2))) =
      (μ.prod γ).map (fun w =>
        (w.1,attenuateSample (lift e) (lift (basis j)) (a*c) (√(1-(a*c)^2))
          (P w.1) (Y w.1,w.2))) := by
  intro γ
  let σ := √(1-(a*c)^2)
  have hS : 0<1-(a*c)^2 := by
    rw [mul_pow]
    have hh : a^2*c^2≤c^2 := mul_le_of_le_one_left (sq_nonneg c) ha
    linarith
  have hσ : σ ≠ 0 := (Real.sqrt_pos.mpr hS).ne'
  let u := (c*√(1-a^2))/σ
  let v := √(1-c^2)/σ
  have huv : u^2+v^2=1 := by
    dsimp only [u,v]
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr ha),
      Real.sq_sqrt (sub_nonneg.mpr hc.le), ← add_div]
    apply (div_eq_iff (pow_ne_zero 2 hσ)).2
    dsimp only [σ]
    rw [Real.sq_sqrt hS.le]
    ring
  let R := fun z : Space d × Space d => u • z.1 + v • z.2
  let F := fun z : Ω × Space d =>
    (z.1,attenuateSample (lift e) (lift (basis j)) (a*c) σ (P z.1) (Y z.1,z.2))
  have hR : Measurable R := by unfold R; fun_prop
  have hF : Measurable F := by
    unfold F attenuateSample replaceProjection
    fun_prop
  have heq : (fun w : Ω × (Space d × Space d) =>
    (w.1,spareTransition j c
      (attenuateSample (lift e) (lift (basis j)) a (√(1-a^2)) (P w.1) (Y w.1,w.2.1)) w.2.2)) =
      F ∘ Prod.map id R := by
    funext w
    exact congrArg (fun z => (w.1,z))
      (spare_transition_acts e j a c σ (P w.1) (Y w.1) w.2.1 w.2.2 hσ)
  rw [heq, ← Measure.map_map hF (measurable_id.prodMap hR),
    ← Measure.map_prod_map _ _ measurable_id hR, Measure.map_id, gaussian_linear_pair u v huv]

def chronologicalGain (c v p : ℝ) : ℝ :=
  √(spareVariance c p) / √(spareVariance c v)

theorem reduced_spareGain_formula {n : ℕ} (η : Fin n → ℝ)
    (hη : ∑ i, (η i)^2 ≤ 1/128) (p : ℝ) (hp : 10≤p) :
    let c := ∑ i, (η i)^2
    spareGain (spareCompletion η) (Fin.last n) (precisionGain p) =
      √(spareVariance c p)/√(1-c) := by
  intro c
  have hβ : 0 ≤ p/(1+p) := by positivity
  have hc : 0 ≤ 1-c := by dsimp [c]; linarith
  unfold spareGain
  rw [show spareCompletion η (Fin.last n) = √(1-c) by simp [spareCompletion,c],
    Real.sq_sqrt hc,show 1-(1-c)=c by ring,precisionGain,Real.sq_sqrt hβ]
  rfl

theorem chronologicalGain_sq_lt_one {c v p : ℝ}
    (hc₀ : 0≤c) (hc₁ : c≤1/128) (hp : 10≤p) (hpv : p<v) :
    (chronologicalGain c v p)^2 < 1 := by
  have hv : 10≤v := hp.trans hpv.le
  have hlo := (spare_variance_bounds hc₀ hc₁ hp).1
  have hhi := (spare_variance_bounds hc₀ hc₁ hv).1
  have hden : 0 < spareVariance c v := by linarith
  have hnum : 0 ≤ spareVariance c p := by linarith
  have hm : p/(1+p)<v/(1+v) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith only [hpv]
  rw [chronologicalGain,div_pow,Real.sq_sqrt hnum,Real.sq_sqrt hden.le, div_lt_one hden]
  unfold spareVariance
  linarith

theorem reduced_spareGain_mul_chronological {n : ℕ} (η : Fin n → ℝ)
    (hη : ∑ i, (η i)^2 ≤ 1/128) {p v : ℝ} (hp : 10≤p) (hpv : p < v) :
    let c := ∑ i, (η i)^2
    let e := spareCompletion η
    spareGain e (Fin.last n) (precisionGain v) * chronologicalGain c v p =
      spareGain e (Fin.last n) (precisionGain p) := by
  intro c e
  have hc₀ : 0≤c := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hc₁ : c≤1/128 := hη
  have hv : 10≤v := hp.trans hpv.le
  have hV : √(spareVariance c v) ≠ 0 :=
    (Real.sqrt_pos.mpr (by linarith [(spare_variance_bounds hc₀ hc₁ hv).1])).ne'
  have hR : √(1-c) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  change spareGain (spareCompletion η) (Fin.last n) (precisionGain v) *
    chronologicalGain c v p = spareGain (spareCompletion η) (Fin.last n) (precisionGain p)
  rw [reduced_spareGain_formula η hη v hv,reduced_spareGain_formula η hη p hp]
  change √(spareVariance c v)/√(1-c)*(√(spareVariance c p)/√(spareVariance c v)) = √(spareVariance c p)/√(1-c)
  field_simp

theorem reduced_chronological_spare_joint_law {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (η : Fin n → ℝ)
    (hη : ∑ i, (η i)^2 ≤ 1/128) {p v : ℝ} (hp : 10≤p) (hpv : p<v)
    {P : Ω → Space d} (hP : Measurable P) {Y : Ω → ArraySpace (n+1) d} (hY : Measurable Y) :
    let γ := stdGaussian (Space d)
    let c := ∑ i,(η i)^2
    let j := Fin.last n
    let e := spareCompletion η
    let a := spareGain e j (precisionGain v)
    let b := spareGain e j (precisionGain p)
    ((μ.prod (γ.prod γ)).map (fun w =>
       (w.1,spareTransition j (chronologicalGain c v p)
         (attenuateSample (lift e) (lift (basis j)) a (√(1-a^2)) (P w.1) (Y w.1,w.2.1)) w.2.2))) =
      (μ.prod γ).map (fun w =>
        (w.1,attenuateSample (lift e) (lift (basis j)) b (√(1-b^2))
          (P w.1) (Y w.1,w.2))) := by
  intro γ c j e a b
  have hc₀ : 0≤c := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hc₁ : c≤1/128 := hη
  have hv : 10≤v := hp.trans hpv.le
  have ha : a^2 ≤ 1 := by
    have h := (spare_observation_bounds hc₀ hc₁ hv).1.2
    change spareGain (spareCompletion η) (Fin.last n) (precisionGain v)^2 ≤ 1
    rw [reduced_spareGain_formula η hη v hv]
    have h₀ : 0≤√(spareVariance c v)/√(1-c) := by positivity
    nlinarith only [h,h₀,mul_nonneg (sub_nonneg.mpr h) (add_nonneg h₀ zero_le_one)]
  have hθ := chronologicalGain_sq_lt_one hc₀ hc₁ hp hpv
  have h := chronological_spare_joint_law μ e j ha hθ hP hY
  have hb : a*chronologicalGain c v p=b := reduced_spareGain_mul_chronological η hη hp hpv
  rw [hb] at h
  exact h

theorem chronologicalGain_eq_exp {c v p : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128)
    (hp : 10≤p) (hpv : p<v) :
    Real.exp (spareLogGain c p - spareLogGain c v) = chronologicalGain c v p := by
  have hv : 10≤v := hp.trans hpv.le
  have hP : 0 < √(spareVariance c p) :=
    Real.sqrt_pos.mpr (by linarith [(spare_variance_bounds hc₀ hc₁ hp).1])
  have hV : 0 < √(spareVariance c v) :=
    Real.sqrt_pos.mpr (by linarith [(spare_variance_bounds hc₀ hc₁ hv).1])
  have hR : 0 < √(1-c) := Real.sqrt_pos.mpr (by linarith)
  rw [Real.exp_sub, spareLogGain, spareLogGain,
    Real.exp_log (div_pos hP hR), Real.exp_log (div_pos hV hR), chronologicalGain]
  field_simp

/-- Exact equality in the retained-row/final-spare coordinate chart, so the
position tower's lower observation is literally the normalized spare OU. -/
theorem spareTransition_chart {n d : ℕ} (c : ℝ)
    (z : ArraySpace (n+1) d) (G : Space d) :
    let R := keep (d:=d) (Fin.castSuccEmb (n:=n))
    let K := lift (d:=d) (basis (Fin.last n))
    (R (spareTransition (Fin.last n) c z G),K.adjoint (spareTransition (Fin.last n) c z G)) =
      (R z,c • K.adjoint z + √(1-c^2) • G) := by
  intro R K
  congr 1
  · ext k
    change keep (d:=d) (Fin.castSuccEmb (n:=n)) _ k = keep (d:=d) (Fin.castSuccEmb (n:=n)) _ k
    rw [keep_apply,keep_apply]
    exact spareTransition_keeps _ _ _ _ _ (Fin.castSucc_ne_last k.1)
  · ext k
    change (lift (basis (Fin.last n))).adjoint _ k =
      (c • ((lift (basis (Fin.last n))).adjoint z) + √(1-c^2) • G) k
    rw [basis_adjoint]
    unfold spareTransition
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lift_apply, basis, shrink_spare_apply,
      basis_adjoint]

end
end ColdStartV13.VisitSpareChronologicalLaw
