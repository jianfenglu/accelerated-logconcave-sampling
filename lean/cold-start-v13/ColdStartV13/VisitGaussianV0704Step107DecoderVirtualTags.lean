import ColdStartV13.VisitGaussianV0704Step88RawDecoderCylinder
import ColdStartV13.VisitGaussianV0704Step100DecoderCacheLaw
import ColdStartV13.VisitGaussianV0704Step98DecoderNativeTags

open private ColdStartV13.VisitGaussianOffTreeNativeCylinder.vector_rows
  from ColdStartV13.VisitGaussianOffTreeNativeCylinder
namespace ColdStartV13.VisitGaussianV0704Step107DecoderVirtualTags
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitFiniteGaussianLaw ColdStartV13.VisitArrayConditioning
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse (CArray)
open ColdStartV13.VisitGaussianV0704Step99DecoderCacheGeometry (seedSlot)
open MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "γ" => stdGaussian E
local notation "μ" => Measure.prod γ (baseMeasure d)

abbrev levels (C : Data d) := C.k/2-1
abbrev Private (C : Data d) := Fin ((decRequests C.p d C.q C.L (levels C)).length) ⊕ Unit
abbrev Actual (C : Data d) := DecSlot C.p d C.q C.L (levels C)

/-- Relabel only the decoder's requested physical-private slots. The
virtual decoder's smoothing coordinate uses the real decoderSmooth;
no auxiliary coordinate can collide with the old conditioned base. -/
def virtualTag (C : Data d) (t : ℕ) : Private C→VectorTag C.p
  | .inl i=>let a := (decRequests C.p d C.q C.L (levels C)).get i
    .physicalVisit t a.1 a.2
  | .inr _=>.decoderSmooth

private theorem private_inj (C : Data d) (t : ℕ) : Function.Injective (virtualTag C t) := by
  rintro (i|⟨⟩) (j|⟨⟩) h <;> simp_all [virtualTag,Fin.ext_iff]
  have hL : (decRequests C.p d C.q C.L (levels C)).get i =
      (decRequests C.p d C.q C.L (levels C)).get j := Prod.ext h.1 h.2
  exact congrArg Fin.val ((decRequests_nodup C.p d C.q C.L (levels C)).injective_get hL)

def reorder (C : Data d) : (Option (Fin (levels C)) ⊕ Private C) ≃ Actual C where
  toFun
    | .inl (some i)=>.inl i
    | .inl none=>.inr (.inr (.inl ()))
    | .inr (.inl i)=>.inr (.inl i)
    | .inr (.inr ())=>.inr (.inr (.inr ()))
  invFun
    | .inl i=>.inl (some i)
    | .inr (.inl i)=>.inr (.inl i)
    | .inr (.inr (.inl ()))=>.inl none
    | .inr (.inr (.inr ()))=>.inr (.inr ())
  left_inv := by
    rintro (a|b)
    · cases a <;> rfl
    · rcases b with i|⟨⟩ <;> rfl
  right_inv := by rintro (i|j|(_|_)) <;> rfl

private def pack (C : Data d) : ((Option (Fin (levels C))→E)×(Private C→E))→Actual C→E :=
  (MeasurableEquiv.piCongrLeft (fun _ : Actual C=>E) (reorder C)) ∘
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Option (Fin (levels C)) ⊕ Private C=>E)).symm

private theorem pack_law (C : Data d) : MeasurePreserving (pack C)
    ((Measure.pi (fun _ : Option (Fin (levels C))=>γ)).prod (Measure.pi fun _ : Private C=>γ))
    (Measure.pi (fun _ : Actual C=>γ)) :=
  (measurePreserving_piCongrLeft (fun _ : Actual C=>γ) (reorder C)).comp
    ((measurePreserving_sumPiEquivProdPi (fun _ : Option (Fin (levels C)) ⊕ Private C=>γ)).symm
      (MeasurableEquiv.sumPiEquivProdPi _))

private def rootGain (C : Data d) (z : ArraySpace (actualCount C.p (C.k/2)) d)
    (i : Option (Fin (levels C))) : E :=
  let h : levels C+1=C.k/2 := by have := C.k16;unfold levels;omega
  readBlock (Fin.cast (congrArg (actualCount C.p) h) (seedSlot C.p (levels C) i)) z

private theorem rootGain_law (C : Data d) : MeasurePreserving (rootGain C)
    (stdGaussian (ArraySpace (actualCount C.p (C.k/2)) d))
    (Measure.pi (fun _ : Option (Fin (levels C))=>γ)) := by
  have h : levels C+1=C.k/2 := by have := C.k16;unfold levels;omega
  have H (n H : ℕ) (e : n+1=H) : MeasurePreserving
      (fun (z : ArraySpace (actualCount C.p H) d) (i : Option (Fin n))=>
        readBlock (Fin.cast (congrArg (actualCount C.p) e) (seedSlot C.p n i)) z)
      (stdGaussian (ArraySpace (actualCount C.p H) d))
      (Measure.pi (fun _ : Option (Fin n)=>γ)) := by
    subst H
    exact VisitGaussianV0704Step100DecoderCacheLaw.actual C.p1
  exact H (levels C) (C.k/2) h

def coordinates (C : Data d) (t : ℕ) (g₁ g₂ : ℝ) (w : E×Realization d) : Actual C→E :=
  pack C (rootGain C (CArray C w.1 t g₁ g₂ w.2),fun j=>toLp 2 (readVector w.2 (virtualTag C t j)))

/-- Identical product law to `DecoderNativeTags.actual` for the native
actual decoder slot type. The virtual realization is formed by removing
the analysis momentum condition from the base array while retaining the
actual private reference/shift tape. This enables a single measurable
common finite executable reader, not resampling computed centers. -/
theorem actual (C : Data d) (t : ℕ) (g₁ g₂ : ℝ) :
    HasLaw (coordinates C t g₁ g₂) (Measure.pi (fun _ : Actual C=>γ)) μ := by
  let tag := fun j : Private C×Fin d => (Sum.inr (⟨C.p,virtualTag C t j.1⟩,j.2) : Address d)
  have ht : Function.Injective tag := by
    intro i j H
    have he := Sum.inr.inj H
    have hV := eq_of_heq ((Sigma.mk.inj_iff (β:=fun p=>VectorTag p)).mp (congrArg Prod.fst he)).2
    exact Prod.ext (private_inj C t hV) (congrArg (fun q : VectorAddress × Fin d=>q.2) he)
  have hSep : ∀ (i : Fin (actualCount C.p (C.k/2))×Fin d) j,
      VisitGaussianV0704Step88RawDecoderCylinder.baseTag C.p t i≠tag j := by
    rintro i ⟨j,jd⟩ H
    have he := Sum.inr.inj H
    have hV := eq_of_heq ((Sigma.mk.inj_iff (β:=fun p=>VectorTag p)).mp (congrArg Prod.fst he)).2
    rcases j with j|⟨⟩ <;> simp [virtualTag] at hV
  have H := VisitGaussianV0704Step88RawDecoderCylinder.actual C t g₁ g₂ tag ht hSep
  let vec := fun (z : Private C×Fin d→ℝ) (j : Private C)=>(toLp 2 (fun i=>z (j,i)) : E)
  have hv : Measurable vec := by unfold vec;fun_prop
  have hVec : MeasurePreserving vec (Measure.pi (fun _ : Private C×Fin d=>gaussianReal 0 1))
      (Measure.pi (fun _ : Private C=>γ)) :=
    ⟨hv,ColdStartV13.VisitGaussianOffTreeNativeCylinder.vector_rows⟩
  exact ((pack_law C).comp ((rootGain_law C).prod hVec)).hasLaw.comp H

end
end ColdStartV13.VisitGaussianV0704Step107DecoderVirtualTags
#print axioms ColdStartV13.VisitGaussianV0704Step107DecoderVirtualTags.actual
