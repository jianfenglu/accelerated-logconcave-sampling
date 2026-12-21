import ColdStartV13.VisitGaussianOffTreeNativeCylinder

namespace ColdStartV13.VisitGaussianV0704Step98DecoderNativeTags
open ColdStartV13.VisitFiniteGaussianLaw ColdStartV13.VisitGaussianSupply
open MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {d p k : ℕ} {q L : ℝ}

/-- The actual decoder uses a different original tag family from the
physical transitions. Its selected path gains, private auxiliary/shift
coordinates, scalar root and smoothing are disjoint even if the
numerical centers or the visit paths coincide. -/
theorem injective (p d : ℕ) (q L : ℝ) (k : ℕ) :
    Function.Injective (decTag (p:=p) (d:=d) (q:=q) (L:=L) (k:=k)) := by
  rintro (i|a|(_|_)) (j|b|(_|_)) h <;> simp_all [decTag,Fin.ext_iff]
  have hR : (decRequests p d q L k).get a=(decRequests p d q L k).get b := Prod.ext h.1 h.2
  exact congrArg Fin.val ((decRequests_nodup p d q L k).injective_get hR)

def coordinates (p d : ℕ) (q L : ℝ) (k : ℕ) (ω : Realization d)
    (a : DecSlot p d q L k) : (EuclideanSpace ℝ (Fin d)) :=
  toLp 2 (readVector ω (decTag a))

/-- This is precisely the selected finite product in the native
`source.finish`: no new draws are added to the actual execution. -/
theorem actual (p d : ℕ) (q L : ℝ) (k : ℕ) :
    HasLaw (coordinates p d q L k) (Measure.pi (fun _ : DecSlot p d q L k=>stdGaussian (EuclideanSpace ℝ (Fin d))))
      (baseMeasure d) := by
  let K := DecSlot p d q L k
  let tag := fun (_ : Unit) (a : K)=>decTag a
  have htag : Function.Injective (fun s : Σ _ : Unit,K=>tag s.1 s.2) := by
    rintro ⟨⟨⟩,a⟩ ⟨⟨⟩,b⟩ h
    have he : a=b := injective p d q L k h
    exact congrArg (fun a : K=>(⟨(),a⟩ : Σ _ : Unit,K)) he
  have H := VisitGaussianOffTreeNativeCylinder.vector_blocks (d:=d) tag htag
  exact (measurePreserving_funUnique (Measure.pi (fun _ : K=>stdGaussian (EuclideanSpace ℝ (Fin d)))) Unit).hasLaw.comp H

@[simp] theorem root (ω : Realization d) :
    coordinates p d q L k ω (.inr (.inr (.inl ())))=toLp 2 ((source ω).finish p).root := rfl
@[simp] theorem base (ω : Realization d) (i : Fin k) :
    coordinates p d q L k ω (.inl i)=toLp 2 (((source ω).finish p).base i.val) := rfl
@[simp] theorem smooth (ω : Realization d) :
    coordinates p d q L k ω (.inr (.inr (.inr ())))=toLp 2 ((source ω).finish p).smooth := rfl
@[simp] theorem fresh (ω : Realization d) (j : Fin ((decRequests p d q L k).length)) :
    let a := (decRequests p d q L k).get j
    coordinates p d q L k ω (.inr (.inl j))=toLp 2 (((source ω).finish p).fresh a.1 a.2) := rfl

end
end ColdStartV13.VisitGaussianV0704Step98DecoderNativeTags
#print axioms ColdStartV13.VisitGaussianV0704Step98DecoderNativeTags.actual
