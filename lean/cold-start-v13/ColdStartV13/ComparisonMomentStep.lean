import ColdStartV13.ExponentialSquareMoment
import ColdStartV13.HeatEndpoint

/-! The genuine two independent Gaussian noises in the V13 physical step,
and their finite fixed-length iteration. -/
namespace ColdStartV13.ComparisonMomentStep

open MeasureTheory ProbabilityTheory
open ColdStartV13.ExponentialSquareMoment ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open scoped ENNReal

noncomputable section

theorem prod_hasMoment {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    {p : Measure E} {q : Measure F} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hp : HasMoment p) (hq : HasMoment q) :
    HasMoment (p.prod q) := by
  have h₁ : (p.prod q).map Prod.fst = p := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have h₂ : (p.prod q).map Prod.snd = q := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hx := map_coupled_pair (μ:=p.prod q) measurable_fst measurable_snd
    (h₁.symm ▸ hp) (h₂.symm ▸ hq)
  convert hx using 1
  exact (Measure.map_id (μ:=p.prod q)).symm

variable {E R : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem std_hasMoment : HasMoment (stdGaussian E) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact of_gaussian _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem projection_lipschitz (F : Type*) [NormedAddCommGroup F] :
    LipschitzWith 1 (Prod.fst : E×F → E) ∧ LipschitzWith 1 (Prod.snd : E×F → F) := by
  exact ⟨LipschitzWith.of_dist_le_mul fun x y => by simpa only [NNReal.coe_one,one_mul,Prod.dist_eq] using
      (le_max_left (dist x.1 y.1) (dist x.2 y.2)),
    LipschitzWith.of_dist_le_mul fun x y => by simpa only [NNReal.coe_one,one_mul,Prod.dist_eq] using
      (le_max_right (dist x.1 y.1) (dist x.2 y.2))⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem smul_lipschitz {X : Type*} [PseudoMetricSpace X] {f : X → E} {K : NNReal}
    (hf : LipschitzWith K f) (a : ℝ) :
    LipschitzWith (‖a‖₊*K) (fun x => a • f x) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm,← smul_sub,norm_smul,NNReal.coe_mul,coe_nnnorm,mul_assoc,← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (hf.dist_le_mul x y) (norm_nonneg a)

/-- Phase order is (position,momentum); the second pair contains the
two fresh standard Gaussian draws, in source order. -/
def physicalNoises (b ξ : ℝ) (z : (E×E)×(E×E)) : E×E :=
  (z.1.1+b • z.2.1, (Real.sqrt (1+ξ))⁻¹ • (z.1.2+Real.sqrt ξ • z.2.2))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem physicalNoises_lipschitz (b ξ : ℝ) :
    ∃ K : NNReal, LipschitzWith K (physicalNoises (E:=E) b ξ) := by
  have h₁ : LipschitzWith 1 (Prod.fst : E×E → E) := (projection_lipschitz E).1
  have h₂ : LipschitzWith 1 (Prod.snd : E×E → E) := (projection_lipschitz E).2
  have hL : LipschitzWith 1 (Prod.fst : (E×E)×(E×E) → E×E) := (projection_lipschitz (E×E)).1
  have hR : LipschitzWith 1 (Prod.snd : (E×E)×(E×E) → E×E) := (projection_lipschitz (E×E)).2
  have hX := (h₁.comp hL).add (smul_lipschitz (h₁.comp hR) b)
  have hP := smul_lipschitz ((h₂.comp hL).add (smul_lipschitz (h₂.comp hR) (Real.sqrt ξ)))
    (Real.sqrt (1+ξ))⁻¹
  exact ⟨_,hX.prodMk hP⟩

def noisyPhase (p : Measure (E×E)) (b ξ : ℝ) : Measure (E×E) :=
  (p.prod ((stdGaussian E).prod (stdGaussian E))).map (physicalNoises b ξ)

theorem noisyPhase_probability (p : Measure (E×E)) [IsProbabilityMeasure p] (b ξ : ℝ) :
    IsProbabilityMeasure (noisyPhase p b ξ) := by
  obtain ⟨_,hL⟩ := physicalNoises_lipschitz (E:=E) b ξ
  exact (Measure.isProbabilityMeasure_map_iff hL.continuous.measurable.aemeasurable).2 inferInstance

theorem noisyPhase_hasMoment {p : Measure (E×E)} [IsProbabilityMeasure p] (hp : HasMoment p)
    (b ξ : ℝ) : HasMoment (noisyPhase p b ξ) := by
  obtain ⟨_,hL⟩ := physicalNoises_lipschitz (E:=E) b ξ
  exact map_lipschitz hL (prod_hasMoment hp (prod_hasMoment std_hasMoment std_hasMoment))

theorem noisyPhase_position (p : Measure (E×E)) [IsProbabilityMeasure p]
    {b : ℝ} (hb : 0 ≤ b) (ξ : ℝ) :
    (noisyPhase p b ξ).map Prod.fst = heatLaw (p.map Prod.fst) (b^2) := by
  let g := stdGaussian E
  have h₁ : (g.prod g).map Prod.fst = g := by
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  have hm₁ : Measurable (fun z : E×E => z.1+b • z.2) := by fun_prop
  obtain ⟨_,hL⟩ := physicalNoises_lipschitz (E:=E) b ξ
  unfold noisyPhase heatLaw
  rw [Real.sqrt_sq hb,Measure.map_map measurable_fst hL.continuous.measurable]
  calc
    _ = ((p.map Prod.fst).prod ((g.prod g).map Prod.fst)).map
        (fun z : E×E => z.1+b • z.2) := by
      rw [Measure.map_prod_map p (g.prod g) measurable_fst measurable_fst,
        Measure.map_map hm₁ (measurable_fst.prodMap measurable_fst)]
      rfl
    _ = _ := by rw [h₁]

variable [NormedAddCommGroup R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]

/-- The first pair supplies (X,P); the remaining input supplies the
base draws. The source pre-noise state is (X+bW,W). -/
def beforeNoise (b : ℝ) (W : (E×E)×R → E) (z : (E×E)×R) : E×E :=
  (z.1.1+b • W z,W z)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R] in
theorem beforeNoise_lipschitz (b : ℝ) {W : (E×E)×R → E} {K : NNReal}
    (hW : LipschitzWith K W) : ∃ K' : NNReal, LipschitzWith K' (beforeNoise b W) := by
  have hL : LipschitzWith 1 (Prod.fst : (E×E)×R → E×E) := (projection_lipschitz R).1
  have hX : LipschitzWith 1 (Prod.fst : E×E → E) := (projection_lipschitz E).1
  exact ⟨_,((hX.comp hL).add (smul_lipschitz hW b)).prodMk hW⟩

def beforeNoiseLaw (p : Measure (E×E)) (q : Measure R) (b : ℝ)
    (W : (E×E)×R → E) : Measure (E×E) := (p.prod q).map (beforeNoise b W)

theorem beforeNoiseLaw_probability (p : Measure (E×E)) (q : Measure R)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] (b : ℝ)
    {W : (E×E)×R → E} {K : NNReal} (hW : LipschitzWith K W) :
    IsProbabilityMeasure (beforeNoiseLaw p q b W) := by
  obtain ⟨_,hL⟩ := beforeNoise_lipschitz b hW
  exact (Measure.isProbabilityMeasure_map_iff hL.continuous.measurable.aemeasurable).2 inferInstance

theorem beforeNoiseLaw_hasMoment {p : Measure (E×E)} {q : Measure R}
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] (hp : HasMoment p) (hq : HasMoment q)
    (b : ℝ) {W : (E×E)×R → E} {K : NNReal} (hW : LipschitzWith K W) :
    HasMoment (beforeNoiseLaw p q b W) := by
  obtain ⟨_,hL⟩ := beforeNoise_lipschitz b hW
  exact map_lipschitz hL (prod_hasMoment hp hq)

def gaussianPhaseIterate (q : ℕ → Measure R) (b : ℕ → ℝ) (ξ : ℝ)
    (W : ℕ → (E×E)×R → E) : ℕ → Measure (E×E)
  | 0 => (stdGaussian E).prod (stdGaussian E)
  | n+1 => noisyPhase (beforeNoiseLaw (gaussianPhaseIterate q b ξ W n) (q n) (b n) (W n)) (b n) ξ

theorem gaussianPhaseIterate_hasMoment (q : ℕ → Measure R) (b : ℕ → ℝ) (ξ : ℝ)
    (W : ℕ → (E×E)×R → E) (hqP : ∀ n, IsProbabilityMeasure (q n))
    (hqM : ∀ n, HasMoment (q n)) (hW : ∀ n, ∃ K : NNReal, LipschitzWith K (W n)) (n : ℕ) :
    IsProbabilityMeasure (gaussianPhaseIterate q b ξ W n) ∧
      HasMoment (gaussianPhaseIterate q b ξ W n) := by
  induction n with
  | zero =>
    change IsProbabilityMeasure ((stdGaussian E).prod (stdGaussian E)) ∧ _
    exact ⟨inferInstance,prod_hasMoment std_hasMoment std_hasMoment⟩
  | succ n ih =>
    obtain ⟨hP,hM⟩ := ih
    let p := gaussianPhaseIterate q b ξ W n
    let : IsProbabilityMeasure p := hP
    let : IsProbabilityMeasure (q n) := hqP n
    obtain ⟨_,hn⟩ := hW n
    let : IsProbabilityMeasure (beforeNoiseLaw p (q n) (b n) (W n)) :=
      beforeNoiseLaw_probability p (q n) (b n) hn
    exact ⟨noisyPhase_probability _ _ _,noisyPhase_hasMoment
      (beforeNoiseLaw_hasMoment hM (hqM n) (b n) hn) _ _⟩

theorem gaussianPhaseIterate_position (q : ℕ → Measure R) (b : ℕ → ℝ) (ξ : ℝ)
    (W : ℕ → (E×E)×R → E) (hqP : ∀ n, IsProbabilityMeasure (q n))
    (hqM : ∀ n, HasMoment (q n)) (hW : ∀ n, ∃ K : NNReal, LipschitzWith K (W n))
    (n : ℕ) (hb : 0 ≤ b n) :
    ∃ p : Measure E, IsProbabilityMeasure p ∧ HasMoment p ∧
      (gaussianPhaseIterate q b ξ W (n+1)).map Prod.fst = heatLaw p (b n^2) := by
  obtain ⟨hP,hM⟩ := gaussianPhaseIterate_hasMoment q b ξ W hqP hqM hW n
  let ρ := gaussianPhaseIterate q b ξ W n
  let : IsProbabilityMeasure ρ := hP
  let : IsProbabilityMeasure (q n) := hqP n
  obtain ⟨_,hL⟩ := hW n
  let pre := beforeNoiseLaw ρ (q n) (b n) (W n)
  let : IsProbabilityMeasure pre := beforeNoiseLaw_probability ρ (q n) (b n) hL
  have hF : LipschitzWith 1 (Prod.fst : E×E → E) := (projection_lipschitz E).1
  refine ⟨pre.map Prod.fst,(Measure.isProbabilityMeasure_map_iff
    measurable_fst.aemeasurable).2 inferInstance, ?_, ?_⟩
  · exact map_lipschitz hF (beforeNoiseLaw_hasMoment hM (hqM n) (b n) hL)
  · exact noisyPhase_position pre hb ξ

end
end ColdStartV13.ComparisonMomentStep
