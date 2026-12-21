import ColdStartV13.ImplicitRowVolterraJet
import ColdStartV13.ImplicitRowIntegralRecurrence

/-!
# Regularity and integrability of actual ordered Volterra terms

For fixed input directions each path jet is another continuous
path. The finite chain-rule composition is therefore integrable
against the true signed row kernel on every prefix.
-/

namespace ColdStartV13.ImplicitRowPathOrderTerms

open Filter Set MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowFiniteRecurrence ColdStartV13.ImplicitRowIntegralRecurrence
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowVolterraJet
open private ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm from ColdStartV13.ImplicitRowTestedSlots
open scoped ContDiff Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def extendFamily (Y : V ι→C(UnitInterval,V ι)) (y : V ι) (t : ℝ) : V ι :=
  extend (Y y) t

omit [DecidableEq ι] in
theorem extendFamily_contDiff (Y : V ι→C(UnitInterval,V ι))
    (hY : ContDiff ℝ ω Y) (t : ℝ) :
    ContDiff ℝ ω (fun y=>extendFamily Y y t) := by
  let L : C(UnitInterval,V ι)→L[ℝ]V ι :=
    ContinuousMap.evalCLM ℝ (projIcc (0:ℝ) 1 zero_le_one t)
  change ContDiff ℝ ω (L ∘ Y)
  exact L.contDiff.comp hY

omit [DecidableEq ι] in
theorem jet_extendFamily (Y : V ι→C(UnitInterval,V ι))
    (hY : ContDiff ℝ ω Y) (x : V ι) (n : ℕ) (v : Fin n→V ι) (t : ℝ) :
    jet (fun y=>extendFamily Y y t) x n v = extend (jet Y x n v) t :=
  jet_path_eval Y hY x n v (projIcc (0:ℝ) 1 zero_le_one t)

theorem orderedTensor_extend_continuous (f : ℝ→V ι→V ι)
    (Y : V ι→C(UnitInterval,V ι)) (hY : ContDiff ℝ ω Y) (x : V ι)
    (hf : ∀ k,Continuous (fun t=>jet (f t) (extendFamily Y x t) k))
    {n : ℕ} (γ : Composition n) (z : PUnit.{1}⊕Fin n→ι) :
    Continuous (fun t=>orderedTensor f (extendFamily Y) x t γ z) := by
  let v := fun j : Fin n=>basisDir (z (.inr j))
  let π := PiLp.proj (𝕜:=ℝ) 2 (fun _ : ι=>ℝ) (z (.inl PUnit.unit))
  let p := fun t=>jet (fun y=>extendFamily Y y t) x
  change Continuous (fun t=>π (((jet (f t) (extendFamily Y x t)).compAlongComposition (p t) γ) v))
  simp only [FormalMultilinearSeries.compAlongComposition_apply]
  apply π.continuous.comp
  have hc : Continuous (fun t=>(p t).applyComposition γ v) := by
    apply continuous_pi
    intro j
    unfold p FormalMultilinearSeries.applyComposition
    simp_rw [jet_extendFamily Y hY]
    exact (ColdStartV13.ImplicitRowVolterra.extend (jet Y x _ _)).continuous
  exact continuous_eval.comp ((hf γ.length).prodMk hc)

def prefixWeight (A : ℝ→ℝ) (i : ℝ) (t : ℝ) :=
  (Icc 0 ((projIcc (0:ℝ) 1 zero_le_one i : UnitInterval):ℝ)).indicator A t

theorem prefixWeight_integrable (A : ℝ→ℝ) (hA : IntegrableOn A (Icc 0 1) volume)
    (i : ℝ) : Integrable (fun t=>|prefixWeight A i t|) volume := by
  let s := Icc (0:ℝ) ((projIcc (0:ℝ) 1 zero_le_one i : UnitInterval):ℝ)
  have hs : IntegrableOn (fun t=>|A t|) s volume := (show IntegrableOn (fun t=>|A t|) (Icc 0 1) volume from hA.abs).mono_set
    (Icc_subset_Icc_right (projIcc (0:ℝ) 1 zero_le_one i).property.2)
  have he : (fun t=>|prefixWeight A i t|) = s.indicator (fun t=>|A t|) := by
    funext t
    by_cases ht : t∈s <;> simp [prefixWeight,s,ht]
  exact he ▸ (integrable_indicator_iff measurableSet_Icc).mpr hs

theorem prefixWeight_mass (A : ℝ→ℝ) (hA : IntegrableOn A (Icc 0 1) volume)
    (i : ℝ) :
    (∫ t,|prefixWeight A i t|)≤∫ t in Icc (0:ℝ) 1,|A t| := by
  let s := Icc (0:ℝ) ((projIcc (0:ℝ) 1 zero_le_one i : UnitInterval):ℝ)
  have he : (fun t=>|prefixWeight A i t|) = s.indicator (fun t=>|A t|) := by
    funext t
    by_cases ht : t∈s <;> simp [prefixWeight,s,ht]
  rw [he,integral_indicator measurableSet_Icc]
  exact integral_mono_measure
    (Measure.restrict_mono (Icc_subset_Icc_right (projIcc (0:ℝ) 1 zero_le_one i).property.2) le_rfl)
    (Eventually.of_forall (fun t=>abs_nonneg (A t))) hA.abs

theorem prefixWeight_mul_integrable (A : ℝ→ℝ) (hA : IntegrableOn A (Icc 0 1) volume)
    (g : ℝ→ℝ) (hg : Continuous g) (i : ℝ) :
    Integrable (fun t=>prefixWeight A i t*g t) volume := by
  let t := projIcc (0:ℝ) 1 zero_le_one i
  let s := Icc (0:ℝ) (t:ℝ)
  let B : C(UnitInterval,ℝ) := ⟨fun u=>g u,hg.comp continuous_subtype_val⟩
  have hB : IntegrableOn (fun u=>A u * g u) s volume := by
    apply (integrable_prefix A hA B t).congr_fun _ measurableSet_Icc
    intro u hu
    have hu' : u∈Icc (0:ℝ) 1 := Icc_subset_Icc_right t.2.2 hu
    change A u • Set.IccExtend (by norm_num : (0:ℝ)≤1)
      (fun s : UnitInterval=>g s) u = A u*g u
    rw [Set.IccExtend_of_mem _ _ hu',smul_eq_mul]
  have he : (fun u=>prefixWeight A i u*g u) = s.indicator (fun u=>A u*g u) := by
    funext u
    by_cases h : u∈s <;> simp [prefixWeight,s,t,h]
  exact he ▸ (integrable_indicator_iff measurableSet_Icc).mpr hB

end
end ColdStartV13.ImplicitRowPathOrderTerms
