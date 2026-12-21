import ColdStartV13.KineticVariancePlan
import ColdStartV13.ObservationLaw

/-!
# Quantitative continuity of quadratic cost along a heat clock

Starting with any coupling of the higher-variance marginals, use true
backward Gaussian posteriors to recover a coupling of the lower-variance
marginals. A Young estimate controls its cost uniformly, without an
optimal coupling or measurable selection premise.
-/
namespace ColdStartV13.KineticVarianceModulus
open MeasureTheory ProbabilityTheory
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint ColdStartV13.HeatLawSemigroup
open ColdStartV13.GaussianPosterior ColdStartV13.TransportFromLSI
open ColdStartV13.KineticVariancePlan
open scoped ENNReal ProbabilityTheory
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def gaussianSecond (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂(stdGaussian E)

theorem gaussianSecond_ne_top : gaussianSecond E ≠ ⊤ := by
  have h : MemLp (id : E→E) 2 (stdGaussian E) := IsGaussian.memLp_two_id
  have hI := h.integrable_norm_pow' (p:=2)
  exact (lintegral_ofReal_ne_top_iff_integrable hI.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => sq_nonneg ‖x‖)).mpr hI

private def pairKernel (K L : Kernel E E) : Kernel (E×E) (E×E) :=
  K.comap Prod.fst measurable_fst ×ₖ L.comap Prod.snd measurable_snd

private instance pairKernel_markov (K L : Kernel E E) [IsMarkovKernel K] [IsMarkovKernel L] :
    IsMarkovKernel (pairKernel K L) := by unfold pairKernel; infer_instance

private theorem pairKernel_first (γ : Measure (E×E)) [IsProbabilityMeasure γ]
    (K L : Kernel E E) [IsMarkovKernel K] [IsMarkovKernel L] :
    (γ ⊗ₘ pairKernel K L).map (fun z : (E×E)×(E×E) => (z.1.1,z.2.1)) = γ.fst ⊗ₘ K := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hX : Measurable (fun z : (E×E)×(E×E) => (z.1.1,z.2.1)) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  have hf' : Measurable (fun z : (E×E)×(E×E) => f (z.1.1,z.2.1)) := hf.comp hX
  rw [lintegral_map hf hX,Measure.lintegral_compProd hf',Measure.lintegral_compProd hf]
  change _ = ∫⁻ x, (∫⁻ y, f (x,y) ∂K x) ∂(γ.map Prod.fst)
  rw [lintegral_map hf.lintegral_kernel_prod_right' measurable_fst]
  apply lintegral_congr
  intro z
  rw [pairKernel,Kernel.prod_apply,Kernel.comap_apply,Kernel.comap_apply]
  have hsec : Measurable (fun b : E×E => f (z.1,b.1)) := hf.comp
    (measurable_const.prodMk measurable_fst)
  rw [lintegral_prod _ hsec.aemeasurable]
  simp

private theorem pairKernel_second (γ : Measure (E×E)) [IsProbabilityMeasure γ]
    (K L : Kernel E E) [IsMarkovKernel K] [IsMarkovKernel L] :
    (γ ⊗ₘ pairKernel K L).map (fun z : (E×E)×(E×E) => (z.1.2,z.2.2)) = γ.snd ⊗ₘ L := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hX : Measurable (fun z : (E×E)×(E×E) => (z.1.2,z.2.2)) :=
    (measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  have hf' : Measurable (fun z : (E×E)×(E×E) => f (z.1.2,z.2.2)) := hf.comp hX
  rw [lintegral_map hf hX,Measure.lintegral_compProd hf',Measure.lintegral_compProd hf]
  change _ = ∫⁻ x, (∫⁻ y, f (x,y) ∂L x) ∂(γ.map Prod.snd)
  rw [lintegral_map hf.lintegral_kernel_prod_right' measurable_snd]
  apply lintegral_congr
  intro z
  rw [pairKernel,Kernel.prod_apply,Kernel.comap_apply,Kernel.comap_apply]
  have hsec : Measurable (fun b : E×E => f (z.2,b.2)) := hf.comp
    (measurable_const.prodMk measurable_snd)
  rw [lintegral_prod _ hsec.aemeasurable]
  simp

private theorem observation_displacement (p : Measure E) [IsProbabilityMeasure p]
    {v : ℝ} (hv : 0 ≤ v) :
    (∫⁻ z, ENNReal.ofReal (‖z.2-z.1‖^2) ∂(observationJoint p (Real.sqrt v))) =
      ENNReal.ofReal v * gaussianSecond E := by
  have hF : Measurable (fun z : E×E => (z.1+Real.sqrt v • z.2,z.1)) := by fun_prop
  have hG : Measurable (fun z : E×E => ENNReal.ofReal (‖z.2-z.1‖^2)) := by fun_prop
  unfold observationJoint
  rw [lintegral_map hG hF]
  have hEq : (fun z : E×E => ENNReal.ofReal (‖z.1-(z.1+Real.sqrt v • z.2)‖^2)) =
      fun z => ENNReal.ofReal v * ENNReal.ofReal (‖z.2‖^2) := by
    funext z
    rw [sub_add_cancel_left,norm_neg,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow,Real.sq_sqrt hv,ENNReal.ofReal_mul hv]
  have hH : Measurable (fun z : E×E => ENNReal.ofReal (‖z.2‖^2)) := by fun_prop
  rw [hEq,lintegral_const_mul _ hH,lintegral_prod _ hH.aemeasurable]
  simp [gaussianSecond]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem young_displacement {ε : ℝ} (hε : 0 < ε)
    (x y x' y' : E) :
    halfQuadraticCost x' y' ≤ (1+ε)*halfQuadraticCost x y +
      (1+ε⁻¹)*(‖x'-x‖^2+‖y'-y‖^2) := by
  let a := ‖x-y‖
  let b := ‖x'-x‖
  let c := ‖y'-y‖
  have hn : ‖x'-y'‖ ≤ a+(b+c) := by
    rw [show x'-y' = (x-y)+((x'-x)-(y'-y)) by abel]
    exact (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
  have hn' := pow_le_pow_left₀ (norm_nonneg _) hn (2:ℕ)
  have hY : (a+(b+c))^2 ≤ (1+ε)*a^2+(1+ε⁻¹)*(b+c)^2 := by
    have hb : (1+ε)*a^2+(1+ε⁻¹)*(b+c)^2-(a+(b+c))^2 = (ε*a-(b+c))^2/ε := by
      field_simp [hε.ne']
      ring
    linarith only [hb,div_nonneg (sq_nonneg (ε*a-(b+c))) hε.le]
  have hM : 0 ≤ 1+ε⁻¹ := by positivity
  have hbc : (b+c)^2 ≤ 2*(b^2+c^2) := by nlinarith only [sq_nonneg (b-c)]
  have hh := mul_le_mul_of_nonneg_left hbc hM
  unfold halfQuadraticCost
  change ‖x'-y'‖^2/2 ≤ (1+ε)*(a^2/2)+(1+ε⁻¹)*(b^2+c^2)
  linarith only [hn'.trans hY,hh]

/-- The true low-variance cost recovered from any high-variance coupling. -/
theorem backward_plan_cost_le (p q : Measure E) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] {r τ ε : ℝ} (hr : 0 ≤ r) (hτ : 0 ≤ τ) (hε : 0 < ε)
    (γ : Measure (E×E)) [IsProbabilityMeasure γ]
    (hp : γ.fst = heatLaw p (r+τ)) (hq : γ.snd = heatLaw q (r+τ)) :
    primalHalfW2Sq (heatLaw p r) (heatLaw q r) ≤
      ENNReal.ofReal (1+ε)*planCost γ +
      ENNReal.ofReal (2*(1+ε⁻¹)*τ)*gaussianSecond E := by
  by_cases hz : τ = 0
  · subst τ
    rw [add_zero] at hp hq
    simp only [mul_zero,ENNReal.ofReal_zero,zero_mul,add_zero]
    exact (iInf_le _ ⟨γ,hp,hq⟩).trans (by
      have hA : 1 ≤ ENNReal.ofReal (1+ε) := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
      change planCost γ ≤ _
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hA (show 0 ≤ planCost γ from bot_le))
  have hτp := lt_of_le_of_ne hτ (Ne.symm hz)
  let P := heatLaw p r
  let Q := heatLaw q r
  let : IsProbabilityMeasure P := isProbabilityMeasure_heatLaw p r
  let : IsProbabilityMeasure Q := isProbabilityMeasure_heatLaw q r
  let b := Real.sqrt τ
  have hb : 0 < b := Real.sqrt_pos.mpr hτp
  let K := posteriorKernel P b
  let L := posteriorKernel Q b
  let : IsMarkovKernel K := posteriorKernel_markov P hb
  let : IsMarkovKernel L := posteriorKernel_markov Q hb
  let Λ := γ ⊗ₘ pairKernel K L
  let F := fun z : (E×E)×(E×E) => (z.1.1,z.2.1)
  let G := fun z : (E×E)×(E×E) => (z.1.2,z.2.2)
  let γ₀ := Λ.map Prod.snd
  have hF : Measurable F := by unfold F; fun_prop
  have hG : Measurable G := by unfold G; fun_prop
  have hϕ (a : Measure E) [IsProbabilityMeasure a] :
      (observationJoint a b).fst = heatLaw a τ ∧ (observationJoint a b).snd = a := by
    unfold observationJoint Measure.fst Measure.snd heatLaw
    constructor
    · rw [Measure.map_map measurable_fst (by fun_prop)]
      rfl
    · rw [Measure.map_map measurable_snd (by fun_prop)]
      exact Measure.fst_prod
  have hA : Λ.map F = observationJoint P b := by
    rw [show Λ.map F = γ.fst ⊗ₘ K from pairKernel_first γ K L,hp,← heatLaw_add p hr hτ,
      ← (hϕ P).1,← observationJoint_disintegrates_fst P hb]
  have hB : Λ.map G = observationJoint Q b := by
    rw [show Λ.map G = γ.snd ⊗ₘ L from pairKernel_second γ K L,hq,← heatLaw_add q hr hτ,
      ← (hϕ Q).1,← observationJoint_disintegrates_fst Q hb]
  have hγx : γ₀.fst = P := by
    unfold γ₀ Measure.fst
    rw [Measure.map_map measurable_fst measurable_snd,
      show Prod.fst ∘ (Prod.snd : (E×E)×(E×E)→E×E) = Prod.snd ∘ F from rfl,
      ← Measure.map_map measurable_snd hF,hA]
    exact (hϕ P).2
  have hγy : γ₀.snd = Q := by
    unfold γ₀ Measure.snd
    rw [Measure.map_map measurable_snd measurable_snd,
      show Prod.snd ∘ (Prod.snd : (E×E)×(E×E)→E×E) = Prod.snd ∘ G from rfl,
      ← Measure.map_map measurable_snd hG,hB]
    exact (hϕ Q).2
  let d := fun z : E×E => ENNReal.ofReal (‖z.2-z.1‖^2)
  let g := fun z : E×E => ENNReal.ofReal (halfQuadraticCost z.1 z.2)
  have hd : Measurable d := by unfold d; fun_prop
  have hg : Measurable g := by unfold g halfQuadraticCost; fun_prop
  have hD₁ : (∫⁻ z, d (F z) ∂Λ) = ENNReal.ofReal τ * gaussianSecond E := by
    rw [← lintegral_map hd hF,hA]
    exact observation_displacement P hτ
  have hD₂ : (∫⁻ z, d (G z) ∂Λ) = ENNReal.ofReal τ * gaussianSecond E := by
    rw [← lintegral_map hd hG,hB]
    exact observation_displacement Q hτ
  have hD₀ : (∫⁻ z : (E×E)×(E×E), g z.1 ∂Λ) = planCost γ := by
    rw [← lintegral_map hg measurable_fst,← Measure.fst,Measure.fst_compProd]
    rfl
  refine (iInf_le _ ⟨γ₀,hγx,hγy⟩).trans ?_
  change (∫⁻ z, g z ∂Λ.map Prod.snd) ≤ _
  rw [lintegral_map hg measurable_snd]
  let a := ENNReal.ofReal (1+ε)
  let c := ENNReal.ofReal (1+ε⁻¹)
  have hPoint (z : (E×E)×(E×E)) : g z.2 ≤ a*g z.1+(c*d (F z)+c*d (G z)) := by
    have h := ENNReal.ofReal_le_ofReal (young_displacement hε z.1.1 z.1.2 z.2.1 z.2.2)
    rw [ENNReal.ofReal_add (by unfold halfQuadraticCost; positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),mul_add] at h
    exact h
  refine (lintegral_mono hPoint).trans_eq ?_
  have hMg : Measurable (fun z : (E×E)×(E×E) => g z.1) := hg.comp measurable_fst
  have hM₁ : Measurable (fun z => d (F z)) := hd.comp hF
  have hM₂ : Measurable (fun z => d (G z)) := hd.comp hG
  have hMg' : Measurable (fun z : (E×E)×(E×E) => a*g z.1) := measurable_const.mul hMg
  have hM₁' : Measurable (fun z => c*d (F z)) := measurable_const.mul hM₁
  rw [lintegral_add_left hMg',lintegral_add_left hM₁',
    lintegral_const_mul _ hMg,lintegral_const_mul _ hM₁,lintegral_const_mul _ hM₂,
    hD₀,hD₁,hD₂]
  congr 1
  unfold c
  simp only [← mul_assoc]
  rw [← add_mul,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

end
end ColdStartV13.KineticVarianceModulus

#print axioms ColdStartV13.KineticVarianceModulus.gaussianSecond_ne_top
#print axioms ColdStartV13.KineticVarianceModulus.backward_plan_cost_le
