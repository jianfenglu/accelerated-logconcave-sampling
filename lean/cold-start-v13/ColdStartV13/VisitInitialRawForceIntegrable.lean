import ColdStartV13.VisitInitialRawForceContinuity
import ColdStartV13.VisitInitialCotangentJets
import Mathlib.MeasureTheory.Integral.Prod

namespace ColdStartV13.VisitInitialRawForceIntegrable
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitInitialOutputMarkedEnergy ColdStartV13.VisitInitialRawForceContinuity
open ColdStartV13.VisitInitialRawMarkDerivative ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitFamilyPoly ColdStartV13.VisitNativePairAdjoints ColdStartV13.VisitJetPolyPrice
open ColdStartV13.VisitTranslatedPolyIntegral ColdStartV13.ExponentialSquareMoment
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open scoped ENNReal
noncomputable section
variable {d n m : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "E" => State d n
local notation "J" => Icc (0:ℝ) (1/2)

/-- Compact real parameter slices, with explicitly typed embeddings. -/
private theorem slices (μ : Measure E) (g : ℝ→E→ℝ) (G : E→ℝ)
    (hCont : ContinuousOn (Function.uncurry g) (J ×ˢ (univ : Set E)))
    (hGI : Integrable G μ) (hB : ∀t∈J,∀y,‖g t y‖≤G y) :
    (∀t∈J,Integrable (g t) μ) ∧
    (∀y,IntervalIntegrable (fun t=>g t y) volume (0:ℝ) (1/2)) := by
  constructor
  · intro t ht
    let f : E→ℝ×E := fun y=>(t,y)
    have hc : Continuous f := continuous_const.prodMk continuous_id
    have hf : MapsTo f univ (J ×ˢ (univ : Set E)) := fun y _=>⟨ht,mem_univ y⟩
    have hh : Continuous ((Function.uncurry g) ∘ f) :=
      continuousOn_univ.mp (hCont.comp hc.continuousOn hf)
    have hh' : Continuous (g t) := hh
    exact hGI.mono' hh'.aestronglyMeasurable (ae_of_all _ (hB t ht))
  · intro y
    let f : ℝ→ℝ×E := fun t=>(t,y)
    have hc : Continuous f := continuous_id.prodMk continuous_const
    have hf : MapsTo f J (J ×ˢ (univ : Set E)) := fun t ht=>⟨ht,mem_univ y⟩
    have hh : ContinuousOn ((Function.uncurry g) ∘ f) J :=
      hCont.comp hc.continuousOn hf
    have hh' : ContinuousOn (fun t=>g t y) J := hh
    exact hh'.intervalIntegrable_of_Icc (by norm_num)

/-- Actual force/mark scalar integration on the original raw law,
uniform in physical time and including every quadrature node.
The only growth inputs are the already derived native Fout and
old normalized raw mark bounds. -/
theorem actual (μ : Measure E) [IsFiniteMeasure μ] (hm : HasMoment μ)
    (F : Frame m q L X) (R : X→L[ℝ]ArraySpace n d)
    (k : Joint X→ℝ) (p : ℝ) (b : Fin n→ℝ) (hz : Jet (rawZ k p b))
    (hFC : ContinuousOn (fun a : ℝ×E=>Fout F a.1 a.2.1 (R.adjoint a.2.2)) (J ×ˢ (univ : Set E)))
    (hFam : Family (fun t : J=>fun y : E=>Fout F t.val y.1 (R.adjoint y.2))) :
    let g := fun t (y : E)=>inner ℝ (rawZ k p b y) (Fout F t y.1 (R.adjoint y.2))
    Integrable (Function.uncurry g) ((volume.restrict (Ioc (0:ℝ) (1/2))).prod μ) ∧
      (∀t∈J,Integrable (g t) μ) ∧
      (∀y,IntervalIntegrable (fun t=>g t y) volume (0:ℝ) (1/2)) := by
  intro g
  let A := fun a : ℝ×E=>Fout F a.1 a.2.1 (R.adjoint a.2.2)
  let z := rawZ k p b
  let V := J ×ˢ (univ : Set E)
  have hCont : ContinuousOn (Function.uncurry g) V :=
    ((hz.smooth.continuous.comp continuous_snd).continuousOn).inner hFC
  have hProd := (Family.fixed (I:=J) hz.val).norm.mul hFam.norm
  obtain ⟨c,hc,j,hP⟩ := hProd.bound
  let G := fun y : E=>c*(1+‖y‖)^j
  have hG (y : E) : 0≤G y := by dsimp [G];positivity
  have hGI : Integrable G μ := poly_int hm ⟨c,hc,j,fun y=>by rw [Real.norm_of_nonneg (hG y)]⟩
    (by dsimp [G];fun_prop)
  have hB (t : ℝ) (ht : t∈J) (y : E) : ‖g t y‖≤G y := by
    exact (norm_inner_le_norm (z y) (A (t,y))).trans
      ((le_abs_self _).trans (hP ⟨t,ht⟩ y))
  let ν := (volume : Measure ℝ).restrict (Ioc (0:ℝ) (1/2))
  let : IsFiniteMeasure ν := by
    constructor
    dsimp [ν]
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hSupp : ∀ᵐ a ∂ν.prod μ,a.1∈J := by
    apply (Measure.ae_prod_iff_ae_ae (p:=fun a : ℝ×E=>a.1∈J) (measurable_fst measurableSet_Icc)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ae_of_all _ (fun _=>⟨ht.1.le,ht.2⟩)
  have hCθ : Continuous (fun t : ℝ=>max 0 (min t (1/2:ℝ))) :=
    continuous_const.max (continuous_id.min continuous_const)
  let T := fun a : ℝ×E=>(max 0 (min a.1 (1/2:ℝ)),a.2)
  have hT : Continuous T := (hCθ.comp continuous_fst).prodMk continuous_snd
  have hMaps : MapsTo T univ V := fun a _=>
    ⟨⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩,mem_univ _⟩
  have hMeas : Measurable ((Function.uncurry g) ∘ T) :=
    (continuousOn_univ.mp (hCont.comp hT.continuousOn hMaps)).measurable
  have hSame : (Function.uncurry g) =ᵐ[ν.prod μ] (Function.uncurry g) ∘ T := by
    filter_upwards [hSupp] with a ha
    change g a.1 a.2=g (max 0 (min a.1 (1/2:ℝ))) a.2
    rw [min_eq_left ha.2,max_eq_right ha.1]
  have hI : Integrable (Function.uncurry g) (ν.prod μ) :=
    (hGI.comp_snd ν).mono' (hMeas.aestronglyMeasurable.congr hSame.symm)
      (hSupp.mono (fun a ha=>hB a.1 ha a.2))
  exact ⟨hI,slices μ g G hCont hGI hB⟩

#print axioms actual
end
end ColdStartV13.VisitInitialRawForceIntegrable
