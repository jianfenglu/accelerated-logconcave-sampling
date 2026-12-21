import ColdStartV13.VisitGaussianV0704Step06JointCache

open private ColdStartV13.VisitGaussianOffTreeNativeCylinder.vector_rows
  from ColdStartV13.VisitGaussianOffTreeNativeCylinder
open private ColdStartV13.VisitGaussianOffTreeAuxProduct.option_preserving
  from ColdStartV13.VisitGaussianOffTreeAuxProduct
namespace ColdStartV13.VisitGaussianV0704Step07PacketProduct
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeReferenceMass ColdStartV13.VisitGaussianOffTreeAuxRequests
open ColdStartV13.VisitGaussianV0704Step03PhysicalPacket ColdStartV13.VisitGaussianV0704Step04PhysicalTags
open ColdStartV13.VisitGaussianV0704Step06JointCache ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian
open MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "γ" => stdGaussian E
local notation "S" => VisitGaussianV0704Step06JointCache.Slot

abbrev ForestPacket (C : Data d) :=
  (i:I C)→Packet C (rankAt C i) (cfgAt C i)

/-- Convert the originally tagged scalar coordinates to Euclidean
vectors and regroup them by the same published physical marks. -/
def assemble (C : Data d) (z : S C×Fin d→ℝ) : ForestPacket C :=
  fun i=>((fun j a=>toLp 2 (fun b=>z (⟨⟨i,some j⟩,a⟩,b))),
    toLp 2 (fun b=>z (⟨⟨i,none⟩,()⟩,b)))

private theorem vector_measurable (C : Data d) :
    Measurable (fun z : S C×Fin d→ℝ=>fun i : S C=>(toLp 2 (fun k=>z (i,k)) : E)) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (by fun_prop : Measurable (toLp 2 : Vec d→E)).comp
    (measurable_pi_iff.mpr (fun k=>measurable_pi_apply (i,k)))

private def merge (C : Data d) (i : I C)
    (z : (j:Option (Ref (cfgAt C i)))→Label C (rankAt C i) (cfgAt C i) j→E) :
    Packet C (rankAt C i) (cfgAt C i) :=
  (fun j=>z (some j),z none ())

private theorem merge_law (C : Data d) (i : I C) :
    MeasurePreserving (merge C i)
      (Measure.pi (fun j : Option (Ref (cfgAt C i))=>
        Measure.pi (fun _ : Label C (rankAt C i) (cfgAt C i) j=>γ)))
      (packetMeasure C (rankAt C i) (cfgAt C i)) := by
  let P := fun j : Option (Ref (cfgAt C i))=>
    Measure.pi (fun _ : Label C (rankAt C i) (cfgAt C i) j=>γ)
  let ref := Measure.pi (fun j : Ref (cfgAt C i)=>Measure.pi (fun _ : KR C (rankAt C i) (cfgAt C i) j=>γ))
  exact ((MeasurePreserving.id ref).prod (measurePreserving_funUnique γ Unit)).comp
    (ColdStartV13.VisitGaussianOffTreeAuxProduct.option_preserving P)

set_option maxHeartbeats 340000 in
private theorem assemble_law (C : Data d) :
    MeasurePreserving (assemble C)
      (Measure.pi (fun _ : S C×Fin d=>gaussianReal 0 1))
      (Measure.pi (fun i : I C=>packetMeasure C (rankAt C i) (cfgAt C i))) := by
  let toE := fun z : S C×Fin d→ℝ=>fun i : S C=>(toLp 2 (fun k=>z (i,k)) : E)
  let c₁ := MeasurableEquiv.piCurry (fun (j:Kind C) (_:Label C (rankAt C j.1) (cfgAt C j.1) j.2)=>E)
  let D := fun (i:I C) (j:Option (Ref (cfgAt C i)))=>Label C (rankAt C i) (cfgAt C i) j→E
  let c₂ := MeasurableEquiv.piCurry D
  let M := fun z : (i:I C)→(j:Option (Ref (cfgAt C i)))→D i j=>fun i=>merge C i (z i)
  let P := fun (i:I C) (j:Option (Ref (cfgAt C i)))=>
    Measure.pi (fun _ : Label C (rankAt C i) (cfgAt C i) j=>γ)
  have hM : Measurable M :=
    measurable_pi_iff.mpr (fun i=>(merge_law C i).measurable.comp (measurable_pi_apply i))
  have he : assemble C=M ∘ c₂ ∘ c₁ ∘ toE := rfl
  rw [he]
  refine ⟨hM.comp (c₂.measurable.comp (c₁.measurable.comp (vector_measurable C))),?_⟩
  rw [←Measure.map_map hM (c₂.measurable.comp (c₁.measurable.comp (vector_measurable C))),
    ←Measure.map_map c₂.measurable (c₁.measurable.comp (vector_measurable C)),
    ←Measure.map_map c₁.measurable (vector_measurable C),
    ColdStartV13.VisitGaussianOffTreeNativeCylinder.vector_rows]
  have h₁ : (Measure.pi (fun _ : S C=>γ)).map c₁ =
      Measure.pi (fun j : Kind C=>P j.1 j.2) := by
    simpa only [c₁,P,Measure.infinitePi_eq_pi] using
      Measure.infinitePi_map_piCurry
        (fun (j:Kind C) (_:Label C (rankAt C j.1) (cfgAt C j.1) j.2)=>γ)
  have h₂ : (Measure.pi (fun j : Kind C=>P j.1 j.2)).map c₂ =
      Measure.pi (fun i : I C=>Measure.pi (P i)) := by
    simpa only [c₂,Measure.infinitePi_eq_pi] using Measure.infinitePi_map_piCurry P
  rw [h₁,h₂]
  let : ∀i,SigmaFinite ((Measure.pi (P i)).map (merge C i)) := by
    intro i
    rw [(merge_law C i).map_eq]
    unfold packetMeasure
    infer_instance
  unfold M
  rw [Measure.pi_map_pi (fun i=>(merge_law C i).measurable.aemeasurable)]
  congr 1
  funext i
  exact (merge_law C i).map_eq

/-- Exact product of the already conditioned cache and all chronologically
indexed native private packets. Both components are functions of the
same original realization; this is only a measurable regrouping. -/
theorem actual (C : Data d) (t : ℕ) (g₁ g₂ : ℝ) (P : Vec d) :
    let H:=C.k/2
    let J:=lift (d:=d) (actualDirection C.p H g₁ g₂)
    HasLaw (fun w : Realization d=>
      (conditionedPhysicalArray C.p H t g₁ g₂ P w,
        fun i : I C=>readPacket C (rankAt C i) (cfgAt C i)
          ((VisitGaussianSupply.source w).step C.p t).fresh))
      (((stdGaussian (ArraySpace (actualCount C.p H) d)).map (replaceProjection J (toLp 2 P))).prod
        (Measure.pi (fun i : I C=>packetMeasure C (rankAt C i) (cfgAt C i)))) (baseMeasure d) := by
  intro H J
  let μ := (stdGaussian (ArraySpace (actualCount C.p H) d)).map (replaceProjection J (toLp 2 P))
  have h := VisitGaussianV0704Step06JointCache.actual C t g₁ g₂ P
  exact ((MeasurePreserving.id μ).prod (assemble_law C)).hasLaw.comp h
end
end ColdStartV13.VisitGaussianV0704Step07PacketProduct
#print axioms ColdStartV13.VisitGaussianV0704Step07PacketProduct.actual
