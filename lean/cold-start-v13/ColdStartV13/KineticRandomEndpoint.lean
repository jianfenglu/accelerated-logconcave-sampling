import ColdStartV13.KineticEndpointChange
import Mathlib.Probability.Kernel.Composition.WithDensity

/-!
# Endpoint entropy comparison for randomized transport

A Markov endpoint move may be randomized. Lift the actual and
reference conditional laws to the old–new endpoint coupling, then
apply the explicit likelihood change before forgetting the old endpoint.
-/
namespace ColdStartV13.KineticRandomEndpoint
open MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.KineticEndpointChange
open scoped ENNReal ProbabilityTheory
noncomputable section

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- The law after sampling a new endpoint from the old one while
retaining the other coordinate. -/
def retainedMove (Γ : Measure (A×A)) (χ : Kernel A B) : Measure ((A×A)×B) :=
  Γ ⊗ₘ χ.comap Prod.fst measurable_fst

/-- Drop the original endpoint after the random move. -/
def movedLaw (Γ : Measure (A×A)) (χ : Kernel A B) : Measure (A×B) :=
  (retainedMove Γ χ).map (fun z : (A×A)×B => (z.1.2,z.2))

instance retainedMove_probability (Γ : Measure (A×A)) [IsProbabilityMeasure Γ]
    (χ : Kernel A B) [IsMarkovKernel χ] : IsProbabilityMeasure (retainedMove Γ χ) := by
  unfold retainedMove
  infer_instance

instance movedLaw_probability (Γ : Measure (A×A)) [IsProbabilityMeasure Γ]
    (χ : Kernel A B) [IsMarkovKernel χ] : IsProbabilityMeasure (movedLaw Γ χ) :=
  (Measure.isProbabilityMeasure_map_iff
    (((measurable_snd.comp measurable_fst).prodMk measurable_snd).aemeasurable)).mpr inferInstance

/-- Conditioning on the old endpoint recovers the original joint phase. -/
theorem retainedMove_old (Γ : Measure (A×A)) [IsProbabilityMeasure Γ]
    (χ : Kernel A B) [IsMarkovKernel χ] :
    (retainedMove Γ χ).map (fun z : (A×A)×B => (z.1.1,z.2)) = Γ.fst ⊗ₘ χ := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hM : Measurable (fun z : (A×A)×B => (z.1.1,z.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hF : Measurable (fun z : (A×A)×B => f (z.1.1,z.2)) := hf.comp hM
  rw [lintegral_map hf hM,retainedMove,Measure.lintegral_compProd hF,Measure.lintegral_compProd hf]
  change _ = ∫⁻ a, (∫⁻ b, f (a,b) ∂χ a) ∂(Γ.map Prod.fst)
  rw [lintegral_map hf.lintegral_kernel_prod_right' measurable_fst]
  simp only [Kernel.comap_apply]

/-- Conditioning instead on the new endpoint builds the correct reference
after the old coordinate is forgotten. -/
theorem newReference_map (Γ : Measure (A×A)) [IsProbabilityMeasure Γ]
    (κ : Kernel A B) [IsMarkovKernel κ] :
    (Γ ⊗ₘ κ.comap Prod.snd measurable_snd).map
      (fun z : (A×A)×B => (z.1.2,z.2)) = Γ.snd ⊗ₘ κ := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hM : Measurable (fun z : (A×A)×B => (z.1.2,z.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hF : Measurable (fun z : (A×A)×B => f (z.1.2,z.2)) := hf.comp hM
  rw [lintegral_map hf hM,Measure.lintegral_compProd hF,Measure.lintegral_compProd hf]
  change _ = ∫⁻ a, (∫⁻ b, f (a,b) ∂κ a) ∂(Γ.map Prod.snd)
  rw [lintegral_map hf.lintegral_kernel_prod_right' measurable_snd]
  simp only [Kernel.comap_apply]

/-- The moved endpoint has the target marginal regardless of the retained
conditional law. -/
theorem movedLaw_fst (Γ : Measure (A×A)) [IsProbabilityMeasure Γ]
    (χ : Kernel A B) [IsMarkovKernel χ] :
    (movedLaw Γ χ).fst = Γ.snd := by
  unfold movedLaw Measure.fst
  have hM : Measurable (fun z : (A×A)×B => (z.1.2,z.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_map measurable_fst hM]
  change (retainedMove Γ χ).map (Prod.snd ∘ Prod.fst) = Γ.snd
  rw [← Measure.map_map measurable_snd measurable_fst,← Measure.fst,retainedMove,Measure.fst_compProd]
  rfl

/-- A marginal not participating in the move keeps exactly its original law. -/
theorem movedLaw_snd (Γ : Measure (A×A)) [IsProbabilityMeasure Γ]
    (χ : Kernel A B) [IsMarkovKernel χ] :
    (movedLaw Γ χ).snd = (Γ.fst ⊗ₘ χ).snd := by
  rw [← retainedMove_old Γ χ]
  unfold movedLaw Measure.snd
  have hn : Measurable (fun z : (A×A)×B => (z.1.2,z.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have ho : Measurable (fun z : (A×A)×B => (z.1.1,z.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_map measurable_snd hn,Measure.map_map measurable_snd ho]
  rfl

private theorem density_joint {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] (κ : Kernel S B) [IsMarkovKernel κ]
    (base : Measure B) [SFinite base] {d : S×B→ℝ≥0∞} (hd : Measurable d)
    (hκ : ∀ x, κ x = base.withDensity (fun y => d (x,y))) :
    μ ⊗ₘ κ = (μ.prod base).withDensity d := by
  have hd' : Measurable (Function.uncurry (fun x y => d (x,y))) := hd
  let K := (Kernel.const S base).withDensity (fun x y => d (x,y))
  have hk : κ = K := by
    ext x s hs
    rw [show K x = base.withDensity (fun y => d (x,y)) by
      dsimp only [K]; rw [Kernel.withDensity_apply _ hd',Kernel.const_apply],hκ]
  let : IsMarkovKernel K := hk ▸ inferInstanceAs (IsMarkovKernel κ)
  rw [hk,show K = (Kernel.const S base).withDensity (fun x y => d (x,y)) from rfl,
    Measure.compProd_withDensity hd',Measure.compProd_const]

/-- Exact entropy comparison after one randomized endpoint move, using
the actual positive reference conditional densities. This generalizes
the deterministic likelihood calculation without any map inverse. -/
theorem randomized_endpoint_upper [MeasurableSpace.CountablyGenerated B] (Γ : Measure (A×A)) [IsProbabilityMeasure Γ]
    (χ κ : Kernel A B) [IsMarkovKernel χ] [IsMarkovKernel κ]
    (base : Measure B) [SFinite base] {d : A×B→ℝ}
    (hd : Measurable d) (hPos : ∀ z, 0 < d z)
    (hκ : ∀ x, κ x = base.withDensity (fun y => ENNReal.ofReal (d (x,y))))
    (hi : Integrable (fun z : (A×A)×B =>
      Real.log (d (z.1.1,z.2))-Real.log (d (z.1.2,z.2))) (retainedMove Γ χ))
    (hF : klDiv (Γ.fst ⊗ₘ χ) (Γ.snd ⊗ₘ κ) ≠ ⊤) :
    let Q := Γ.fst ⊗ₘ χ
    let R := Γ.snd ⊗ₘ κ
    klDiv (movedLaw Γ χ) R ≠ ⊤ ∧ (klDiv (movedLaw Γ χ) R).toReal ≤
      (klDiv Q R).toReal - (klDiv Γ.fst Γ.snd).toReal +
        ∫ z : (A×A)×B, (Real.log (d (z.1.1,z.2))-Real.log (d (z.1.2,z.2))) ∂(retainedMove Γ χ) := by
  let Q := Γ.fst ⊗ₘ χ
  let R := Γ.snd ⊗ₘ κ
  let T := retainedMove Γ χ
  let R₀ := Γ ⊗ₘ κ.comap Prod.fst measurable_fst
  let S₀ := Γ ⊗ₘ κ.comap Prod.snd measurable_snd
  let φ := fun z : (A×A)×B => (z.1.1,z.2)
  let ψ := fun z : (A×A)×B => (z.1.2,z.2)
  let f := fun z => Real.log (d (φ z))-Real.log (d (ψ z))
  have hφ : Measurable φ := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hψ : Measurable ψ := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hf : Measurable f := (hd.comp hφ).log.sub (hd.comp hψ).log
  have hR₀ : R₀ = (Γ.prod base).withDensity (fun z => ENNReal.ofReal (d (φ z))) :=
    density_joint Γ _ base (hd.comp hφ).ennreal_ofReal (fun x => by
      rw [Kernel.comap_apply]; exact hκ x.1)
  have hS₀ : S₀ = (Γ.prod base).withDensity (fun z => ENNReal.ofReal (d (ψ z))) :=
    density_joint Γ _ base (hd.comp hψ).ennreal_ofReal (fun x => by
      rw [Kernel.comap_apply]; exact hκ x.2)
  have hChange : R₀ = S₀.withDensity (fun z => ENNReal.ofReal (Real.exp (f z))) := by
    have hn : Measurable (fun z => ENNReal.ofReal (d (ψ z))) := (hd.comp hψ).ennreal_ofReal
    rw [hR₀,hS₀,← withDensity_mul _ hn hf.exp.ennreal_ofReal]
    apply congrArg ((Γ.prod base).withDensity)
    funext z
    rw [Pi.mul_apply,← ENNReal.ofReal_mul (hPos _).le]
    congr 1
    dsimp only [f]
    rw [Real.exp_sub,Real.exp_log (hPos (φ z)),Real.exp_log (hPos (ψ z))]
    field_simp [ne_of_gt (hPos (ψ z))]
  have hLift : klDiv T R₀ = klDiv Q (Γ.fst ⊗ₘ κ) := by
    unfold T retainedMove R₀ Q
    rw [ColdStartV13.TauCetiPort.klDiv_compProd_right,ColdStartV13.TauCetiPort.klDiv_compProd_right]
    simp only [Kernel.comap_apply]
    have hm := Kernel.measurable_klDiv χ κ
    change (∫⁻ a, klDiv (χ a.1) (κ a.1) ∂Γ) = ∫⁻ a, klDiv (χ a) (κ a) ∂Γ.map Prod.fst
    exact (lintegral_map hm measurable_fst).symm
  have hChain : klDiv Q R = klDiv Γ.fst Γ.snd + klDiv T R₀ := by
    rw [hLift]
    exact klDiv_compProd_eq_add _ _ _ _
  have hFin := ENNReal.add_ne_top.mp (hChain ▸ hF)
  have hh := klDiv_reweight hf hi hChange hFin.2
  have hMap : S₀.map ψ = R := newReference_map Γ κ
  have hDPI := klDiv_map_le T S₀ hψ
  rw [hMap] at hDPI
  change klDiv (movedLaw Γ χ) R ≤ _ at hDPI
  refine ⟨ne_top_of_le_ne_top hh.1 hDPI,(ENNReal.toReal_mono hh.1 hDPI).trans_eq ?_⟩
  change (klDiv T S₀).toReal = (klDiv Q R).toReal-(klDiv Γ.fst Γ.snd).toReal+∫ z, f z ∂T
  rw [hh.2,hChain,ENNReal.toReal_add hFin.1 hFin.2]
  ring

end
end ColdStartV13.KineticRandomEndpoint

#print axioms ColdStartV13.KineticRandomEndpoint.randomized_endpoint_upper
