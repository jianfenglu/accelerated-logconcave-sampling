import ColdStartV13.TwoNoiseScoreLaws
import ColdStartV13.OUProjection
import Mathlib.Probability.Kernel.CondDistrib

namespace ColdStartV13.V0903NestedScore
open MeasureTheory ProbabilityTheory Filter
open ColdStartV13.HeatNoiseScore
open ColdStartV13.TwoNoiseScoreLaws
open ColdStartV13.OUProjection
open scoped ProbabilityTheory ENNReal MeasureTheory
noncomputable section

variable {A S D E : Type*} [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def coord (x : A→E) (v : ℝ) (z : A×E) := heatObservation v (x z.1,z.2)
def keep (s : A→S) (x : A→E) (v : ℝ) (z : A×E) := (s z.1,coord x v z)
def absolute (μ : Measure A) [IsProbabilityMeasure μ] (s : A→S) (x : A→E)
    (v : ℝ) (z : A×E) : E := logDensityScore (condDistrib x s μ (s z.1)) v (coord x v z)

/-- The score on the original physical tape, obtained by disintegrating the
actual side and original momentum, not a density chosen on the observed space. -/
theorem noise (μ : Measure A) [IsProbabilityMeasure μ] (s : A→S) (x : A→E)
    (hs : Measurable s) (hx : Measurable x) (hX : Integrable x μ) {v : ℝ} (hv : 0<v) :
    let P := μ.prod (stdGaussian E)
    let m := (inferInstance : MeasurableSpace (S×E)).comap (keep s x v)
    P[fun z : A×E=>-(Real.sqrt v)⁻¹ • z.2 | m] =ᵐ[P] absolute μ s x v := by
  intro P m
  let : MeasurableSpace (A×E) := Prod.instMeasurableSpace
  let q := μ.map s
  let κ := condDistrib x s μ
  let γ := stdGaussian E
  let : IsProbabilityMeasure q := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 inferInstance
  let J := fun z=> (s z,x z)
  let Φ := fun z : A×E=>(s z.1,(x z.1,z.2))
  have mJ : Measurable J := hs.prodMk hx
  have mΦ : Measurable Φ := (hs.comp measurable_fst).prodMk ((hx.comp measurable_fst).prodMk measurable_snd)
  have hq : q ⊗ₘ κ=μ.map J := compProd_map_condDistrib hs.aemeasurable hx.aemeasurable
  have hI : Integrable (Prod.snd : S×E→E) (q ⊗ₘ κ) := by
    rw [hq]; exact (integrable_map_measure measurable_snd.aestronglyMeasurable mJ.aemeasurable).2 hX
  have eq : P.map Φ=q ⊗ₘ (κ ×ₖ Kernel.const S γ) := by
    rw [←compProd_prod_gaussian q κ,hq]
    have e : (μ.map J).prod γ=P.map (Prod.map J id) := by
      simpa only [Measure.map_id] using Measure.map_prod_map μ γ mJ measurable_id
    rw [e,Measure.map_map MeasurableEquiv.prodAssoc.measurable (mJ.prodMap measurable_id)]
    rfl
  exact heatScore_from_realization P q κ mΦ eq hI hv

/-- Retaining the observed momentum, a deterministic shear of the side
projects the *relative* momentum score exactly. The physical squared
defect equals the Fisher loss, on a single draw. The shared Gaussian
reference score can be subtracted before either projection. -/
theorem project (μ : Measure A) [IsProbabilityMeasure μ] (s : A→S) (x : A→E) (d : S→D)
    (hs : Measurable s) (hx : Measurable x) (hd : Measurable d) (hX : Integrable x μ)
    {v : ℝ} (hv : 0<v) (c : ℝ) (g : E→E) (hg : StronglyMeasurable g)
    (hR : MemLp (fun z : A×E=>g (coord x v z)) 2 (μ.prod (stdGaussian E))) :
    let P := μ.prod (stdGaussian E)
    let n := (inferInstance : MeasurableSpace (D×E)).comap (keep (d ∘ s) x v)
    let w₀ := fun z=>c • (absolute μ s x v z-g (coord x v z))
    let w₁ := fun z=>c • (absolute μ (d ∘ s) x v z-g (coord x v z))
    MemLp w₀ 2 P ∧ MemLp w₁ 2 P ∧ P[w₀ | n] =ᵐ[P] w₁ ∧
      (∫z,‖w₀ z-w₁ z‖^2 ∂P)=(∫z,‖w₀ z‖^2 ∂P)-∫z,‖w₁ z‖^2 ∂P := by
  intro P n w₀ w₁
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let m := (inferInstance : MeasurableSpace (S×E)).comap (keep s x v)
  let : MeasurableSpace (A×E) := Prod.instMeasurableSpace
  let G := fun z : A×E=>-(Real.sqrt v)⁻¹ • z.2
  let T := fun z : A×E=>g (coord x v z)
  have hY : Measurable (coord x v) := (hx.comp measurable_fst).add (measurable_snd.const_smul _)
  have hm : m ≤ (inferInstance : MeasurableSpace (A×E)) := ((hs.comp measurable_fst).prodMk hY).comap_le
  have hn : n ≤ (inferInstance : MeasurableSpace (A×E)) := (((hd.comp hs).comp measurable_fst).prodMk hY).comap_le
  have hnm : n≤m := by
    change (inferInstance : MeasurableSpace (D×E)).comap ((Prod.map d id) ∘ keep s x v)≤_
    rw [←MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (hd.prodMap measurable_id).comap_le
  have hh := noise μ s x hs hx hX hv
  have hh' := noise μ (d ∘ s) x (hd.comp hs) hx hX hv
  have hG : MemLp G 2 P := ((show MemLp (id : E→E) 2 (stdGaussian E) from IsGaussian.memLp_two_id).comp_snd μ).const_smul _
  have h0 : MemLp (absolute μ s x v) 2 P := (memLp_condExp hm hG).ae_eq hh
  have h1 : MemLp (absolute μ (d ∘ s) x v) 2 P := (memLp_condExp hn hG).ae_eq hh'
  have hT : StronglyMeasurable[n] T :=
    hg.comp_measurable (measurable_snd.comp (measurable_iff_comap_le.mpr (le_refl n)))
  have hA : P[absolute μ s x v | n] =ᵐ[P] absolute μ (d ∘ s) x v :=
    (condExp_congr_ae hh.symm).trans ((condExp_condExp_of_le hnm hm).trans hh')
  have hSub := condExp_sub (h0.integrable (by norm_num)) (hR.integrable (by norm_num)) n
  rw [condExp_of_stronglyMeasurable hn hT (hR.integrable (by norm_num))] at hSub
  have e : P[w₀ | n] =ᵐ[P] w₁ :=
    (condExp_smul c (fun z=>absolute μ s x v z-T z) n).trans
      ((hSub.trans (hA.sub (ae_eq_refl _))).mono (fun _ h=>congrArg (fun y : E=>c • y) h))
  have l0 : MemLp w₀ 2 P := (h0.sub hR).const_smul c
  refine ⟨l0,(h1.sub hR).const_smul c,e,?_⟩
  have h := integral_sq_norm_sub_condExp hn l0
  have l : (fun z=>‖w₀ z-P[w₀|n] z‖^2) =ᵐ[P] (fun z=>‖w₀ z-w₁ z‖^2) :=
    e.mono (fun z hz=>congrArg (fun y : E=>‖w₀ z-y‖^2) hz)
  have r : (fun z=>‖P[w₀|n] z‖^2) =ᵐ[P] (fun z=>‖w₁ z‖^2) :=
    e.mono (fun _ hz=>congrArg (fun y : E=>‖y‖^2) hz)
  rw [integral_congr_ae l,integral_congr_ae r] at h
  exact h

end
end ColdStartV13.V0903NestedScore
#print axioms ColdStartV13.V0903NestedScore.project
