import ColdStartV13.ComparisonLengthContinuous
import Mathlib.Data.List.OfFn

namespace ColdStartV13.VisitMeanForcePhysicalImpulse
open MeasureTheory
open ColdStartV13.ComparisonLengthContinuous ColdStartV13.ComparisonTableRead
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitArrayConditioning
open ColdStartV13.ComparisonMomentStep
open scoped BigOperators
noncomputable section

abbrev Index (p n : ℕ) := Fin (frontier p n).length

def entry {p n : ℕ} (i : Index p n) : TypedWeighted p :=
  (frontier p n).get i

def weight {p n : ℕ} (i : Index p n) : ℝ := (entry i).2

def leafRadius {p n : ℕ} (q : ℝ) (i : Index p n) : ℝ :=
  radius q (entry i).1.1 (entry i).1.2

variable {p d : ℕ} {q L : ℝ}

/-- The center in the very same table and array projection used by the
comparison impulse. No subsequently chosen center agrees only in law. -/
def leafCenter (F : Frame p q L (Space d)) (n : ℕ) (s : ℝ)
    (i : Index p n) (z : Input p (n+1) d) : Space d :=
  let u := projectedAt s z
  F.physicalCenter u.1.1 (readBlock (rootSlot p (n+1)) u.2.1)
    (fun j=>comparisonW j u) (fun j=>readBlock (pickSlot (n+1) j) u.2.1)
    (entry i).1.1 (entry i).1.2

/-- Measurability is from the literal Lipschitz physical read and the
joint continuous original length projection, not a selected version
of a separately disintegrated physical mark. -/
theorem leafCenter_continuous (F : Frame p q L (Space d)) (n : ℕ)
    (s : ℝ) (i : Index p n) :
    Continuous (leafCenter F n s i) := by
  let A := ArraySpace (actualCount p (n+1)) d
  let E := Space d
  have hl := (projection_lipschitz (E:=E×E) (A×A)).1
  have hr := (projection_lipschitz (E:=E×E) (A×A)).2
  have hx := (projection_lipschitz (E:=E) E).1.comp hl
  have harray := (projection_lipschitz (E:=A) A).1.comp hr
  have hz := (readBlock (rootSlot p (n+1))).lipschitzWith.comp harray
  have hg (j : List (ColdStartV13.VisitController.Edge p)) :=
    (readBlock (pickSlot (n+1) j)).lipschitzWith.comp harray
  obtain ⟨_,hc⟩ := F.physicalCenter_lipschitz hx hz
    (fun j=>comparisonW_lipschitz j) (fun j=>⟨_,hg j⟩) (entry i).1.1 (entry i).1.2
  have hp : Continuous (projectedAt (p:=p) (H:=n+1) (d:=d) s) :=
    projectedAt_continuous.comp (continuous_const.prodMk continuous_id)
  exact hc.continuous.comp hp

/-- Exact normalized (impl-ideal) on the native frontiers of the actual
comparison impulse at every positive retained length. -/
theorem pointwise (F : Frame p q L (Space d)) (n : ℕ) {s : ℝ} (hs : s ≠ 0)
    (z : Input p (n+1) d) :
    (s/2)⁻¹ • (z.1.2-impulseAtLength F n s z)=
      ∑ i : Index p n,weight i • F.force (leafRadius q i) (leafCenter F n s i z) := by
  rw [impulseAtLength,sub_sub_cancel,inv_smul_smul₀ (div_ne_zero hs (by norm_num))]
  unfold rawRead readForce
  let u := projectedAt s z
  let f : TypedWeighted p → Space d := fun a=>a.2 • F.physicalForce u.1.1
    (readBlock (rootSlot p (n+1)) u.2.1)
    (fun j=>comparisonW j u) (fun j=>readBlock (pickSlot (n+1) j) u.2.1)
    a.1.1 a.1.2
  change ((frontier p n).map f).sum=∑ i : Index p n,f ((frontier p n).get i)
  rw [←List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map (frontier p n) f).symm

/-- Conditional-force receiver for the original comparison impulse. For
the conditional input kernel at X=z, each λ is its exact physical leaf
pushforward. Integrability is required only of those actual leaf forces. -/
theorem conditional (F : Frame p q L (Space d)) (n : ℕ) {s : ℝ} (hs : s≠0)
    (μ : Measure (Input p (n+1) d))
    (hQ : ∀ i : Index p n,Integrable (F.force (leafRadius q i))
      (μ.map (leafCenter F n s i))) :
    (∫ z,(s/2)⁻¹ • (z.1.2-impulseAtLength F n s z) ∂μ)=
      ∑ i : Index p n,weight i •
        (∫ y,F.force (leafRadius q i) y ∂(μ.map (leafCenter F n s i))) := by
  have hM (i : Index p n) : Measurable (leafCenter F n s i) :=
    (leafCenter_continuous F n s i).measurable
  have he : (fun z : Input p (n+1) d=>(s/2)⁻¹ • (z.1.2-impulseAtLength F n s z)) =
      fun z=>∑ i : Index p n,weight i • F.force (leafRadius q i) (leafCenter F n s i z) :=
    funext (pointwise F n hs)
  rw [he,integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_smul,integral_map (hM i).aemeasurable (hQ i).aestronglyMeasurable]
  · intro i _
    have h := (integrable_map_measure (hQ i).aestronglyMeasurable (hM i).aemeasurable).mp (hQ i)
    exact Integrable.smul (weight i) h

#print axioms leafCenter_continuous
#print axioms pointwise
#print axioms conditional
end
end ColdStartV13.VisitMeanForcePhysicalImpulse
