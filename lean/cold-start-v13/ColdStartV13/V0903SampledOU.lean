import ColdStartV13.V0903RetainedOU
import Mathlib.Probability.Kernel.CondDistrib

namespace ColdStartV13.V0903SampledOU
open MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.V0903OUFibre (observe rel law)
open scoped ENNReal ProbabilityTheory
noncomputable section
variable {A S D E : Type*} [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def draw (μ : Measure A) (s : A→S) (x : A→E) (b : ℝ) : Measure (S×E) :=
  (μ.prod (stdGaussian E)).map (fun z=>(s z.1,observe b (x z.1,z.2)))

/-- Entropy rate on the original old tape, for any measurable retained read.
The kernel is the actual regular conditional distribution of the original
physical raw momentum. The input finiteness premise concerns the old law only. -/
theorem rate (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure S) [IsProbabilityMeasure ν]
    (s : A→S) (x : A→E) (hs : Measurable s) (hx : Measurable x)
    (hK : klDiv (μ.map (fun z=>(s z,x z))) (ν.prod (stdGaussian E))≠⊤)
    {b : ℝ} (hb : b∈Set.Ioo (0:ℝ) 1) :
    let κ := condDistrib x s μ
    let H := fun t=>klDiv (draw μ s x t) (ν.prod (stdGaussian E))
    let I := fun a=>∫o,‖fderiv ℝ (rel (κ a) b) o‖^2 ∂law (κ a) b
    H b≠⊤ ∧ Integrable I (μ.map s) ∧ HasDerivAt (fun t=>(H t).toReal)
      (b⁻¹*(∫a,I a ∂μ.map s)) b := by
  intro κ H I
  let γ := stdGaussian E
  let q := μ.map s
  let : IsProbabilityMeasure q := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 inferInstance
  have eq : q ⊗ₘ κ=μ.map (fun z=>(s z,x z)) := compProd_map_condDistrib hs.aemeasurable hx.aemeasurable
  have hK' : klDiv (q ⊗ₘ κ) (ν.prod γ)≠⊤ := by rw [eq]; exact hK
  have mJ := hs.prodMk hx
  have eP : (q ⊗ₘ κ).prod γ=(μ.prod γ).map (Prod.map (fun z=>(s z,x z)) id) := by
    rw [eq]
    simpa only [Measure.map_id] using Measure.map_prod_map μ γ mJ measurable_id
  have same (t : ℝ) : V0903RetainedOU.observed q κ t=draw μ s x t := by
    dsimp only [V0903RetainedOU.observed,draw]
    rw [eP,Measure.map_map (by dsimp [observe]; fun_prop) (mJ.prodMap measurable_id)]
    rfl
  obtain ⟨fin,iI,hr⟩ := V0903RetainedOU.actual q ν κ hK' hb
  refine ⟨by change klDiv (draw μ s x b) _≠⊤; rw [←same]; exact fin,iI,?_⟩
  exact hr.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t=>by change _=(klDiv _ _).toReal; rw [same]))

/-- Both gain endpoints of the second entropy projection. The exact side
channel changes only the retained read, on one literal old law and one fresh
Gaussian. Finiteness for the coarser old joint law is proved, not assumed. -/
theorem drop (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure S) [IsProbabilityMeasure ν]
    (s : A→S) (x : A→E) (d : S→D) (hs : Measurable s) (hx : Measurable x) (hd : Measurable d)
    (hK : klDiv (μ.map (fun z=>(s z,x z))) (ν.prod (stdGaussian E))≠⊤)
    {b : ℝ} (hb : b∈Set.Ioo (0:ℝ) 1) :
    let γ := stdGaussian E
    let k₀ := condDistrib x s μ
    let k₁ := condDistrib x (d ∘ s) μ
    let H₀ := fun t=>(klDiv (draw μ s x t) (ν.prod γ)).toReal
    let H₁ := fun t=>(klDiv (draw μ (d ∘ s) x t) ((ν.map d).prod γ)).toReal
    let cost := fun p : Measure E=>∫o,‖fderiv ℝ (rel p b) o‖^2 ∂law p b
    HasDerivAt (H₀-H₁)
      (b⁻¹*((∫s,cost (k₀ s) ∂μ.map s)-(∫y,cost (k₁ y) ∂μ.map (d ∘ s)))) b := by
  intro γ k₀ k₁ H₀ H₁ cost
  let T := Prod.map d (id : E→E)
  have hT : Measurable T := hd.prodMap measurable_id
  have hM := hs.prodMk hx
  have h1 := klDiv_map_le (μ.map (fun z=>(s z,x z))) (ν.prod γ) hT
  rw [Measure.map_map hT hM] at h1
  have hR : (ν.prod γ).map T=(ν.map d).prod γ := by
    simpa only [Measure.map_id] using (Measure.map_prod_map ν γ hd (measurable_id : Measurable (id : E→E))).symm
  rw [hR] at h1
  let : IsProbabilityMeasure (ν.map d) := (Measure.isProbabilityMeasure_map_iff hd.aemeasurable).2 inferInstance
  have hs' := hd.comp hs
  have hK' : klDiv (μ.map (fun z=>((d ∘ s) z,x z))) ((ν.map d).prod γ)≠⊤ := ne_of_lt (h1.trans_lt hK.lt_top)
  have h := ((rate μ ν s x hs hx hK hb).2.2.sub (rate μ (ν.map d) (d ∘ s) x hs' hx hK' hb).2.2)
  exact h.congr_deriv (by ring)

end
end ColdStartV13.V0903SampledOU
#print axioms ColdStartV13.V0903SampledOU.drop
