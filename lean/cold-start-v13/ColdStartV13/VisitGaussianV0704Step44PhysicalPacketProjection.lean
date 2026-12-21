import ColdStartV13.VisitGaussianV0704Step04PhysicalTags
import ColdStartV13.VisitGaussianOffTreeFiniteReplay

open private ColdStartV13.VisitGaussianV0704Step04PhysicalTags.tag_mem
  ColdStartV13.VisitGaussianV0704Step04PhysicalTags.kinds_mem from ColdStartV13.VisitGaussianV0704Step04PhysicalTags
open private ColdStartV13.VisitGaussianOffTreeAuxProduct.option_preserving
  from ColdStartV13.VisitGaussianOffTreeAuxProduct
namespace ColdStartV13.VisitGaussianV0704Step44PhysicalPacketProjection
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeLive ColdStartV13.VisitGaussianOffTreeCompareSupport
open ColdStartV13.VisitGaussianOffTreeChildCylinder ColdStartV13.VisitGaussianOffTreeReferenceMass
open ColdStartV13.VisitGaussianPhysicalPrivateBlocks ColdStartV13.VisitGaussianOffTreeFiniteReplay
open ColdStartV13.VisitGaussianV0704Step03PhysicalPacket ColdStartV13.VisitGaussianV0704Step04PhysicalTags
open MeasureTheory ProbabilityTheory
noncomputable section
variable {d : ℕ}
local notation "E" => ColdStartV13.VisitArrayConditioning.Space d
local notation "γ" => stdGaussian E

abbrev K (C : Data d) (k : ℕ) (cfg : Config C.p d) :=
  Σ j : Option (Ref cfg),Label C k cfg j

private theorem tag_native (C : Data d) (k : ℕ) (cfg : Config C.p d)
    (h : cfg.task=.physical) (j : K C k cfg) :
    tag C k cfg j.1 j.2∈nativeSupport C (k+1) cfg := by
  change tag C k cfg j.1 j.2∈fixedRequests C (k+1) cfg
  rw [requests_succ C k cfg (by rw [h];decide)]
  apply List.mem_append_left
  rw [←tags_flat]
  exact List.mem_flatMap.mpr ⟨j.1,ColdStartV13.VisitGaussianV0704Step04PhysicalTags.kinds_mem C cfg j.1,
    ColdStartV13.VisitGaussianV0704Step04PhysicalTags.tag_mem C k cfg j.1 j.2⟩

open Classical in
private def slot (C : Data d) (k : ℕ) (cfg : Config C.p d)
    (h : cfg.task=.physical) (j : K C k cfg) : Slot C (k+1) cfg :=
  Classical.choose (List.mem_iff_get.mp (tag_native C k cfg h j))

private theorem read_slot (C : Data d) (k : ℕ) (cfg : Config C.p d)
    (h : cfg.task=.physical) (j : K C k cfg) :
    (nativeSupport C (k+1) cfg).get (slot C k cfg h j)=tag C k cfg j.1 j.2 :=
  Classical.choose_spec (List.mem_iff_get.mp (tag_native C k cfg h j))

private theorem slot_injective (C : Data d) {b k : ℕ} {cfg : Config C.p d}
    (R : Ready C b (k+1) cfg) (h : cfg.task=.physical) :
    Function.Injective (slot C k cfg h) := by
  intro i j e
  apply tag_injective C R h
  change tag C k cfg i.1 i.2=tag C k cfg j.1 j.2
  rw [←read_slot C k cfg h i,←read_slot C k cfg h j,e]

/-- Select the actual physical W-packet as a marginal of the full
original native subtree, independently of the retained entry. The
cached physical-G coordinate is never added to this projection. -/
theorem actual (C : Data d) {b k : ℕ} {cfg : Config C.p d}
    (R : Ready C b (k+1) cfg) (h : cfg.task=.physical) :
    ∃ F : (Slot C (k+1) cfg→E)→Packet C k cfg,
      MeasurePreserving F (Measure.pi fun _ : Slot C (k+1) cfg=>γ) (packetMeasure C k cfg) ∧
      ∀ n,F (project C (k+1) cfg n)=readPacket C k cfg n := by
  let f := fun u : Slot C (k+1) cfg→E =>u ∘ slot C k cfg h
  have hf : MeasurePreserving f (Measure.pi fun _ : Slot C (k+1) cfg=>γ)
      (Measure.pi fun _ : K C k cfg=>γ) := by
    refine ⟨measurable_pi_iff.mpr (fun i=>measurable_pi_apply _),?_⟩
    let ν := Measure.pi (fun _ : Slot C (k+1) cfg=>γ)
    have hi : iIndepFun (fun (a : Slot C (k+1) cfg) (z : Slot C (k+1) cfg→E)=>z a) ν :=
      iIndepFun_pi (μ:=fun _ : Slot C (k+1) cfg=>γ) (X:=fun _=>id) (fun _=>aemeasurable_id)
    have hj : iIndepFun (fun (a : K C k cfg) (z : Slot C (k+1) cfg→E)=>z (slot C k cfg h a)) ν :=
      iIndepFun.precomp (slot_injective C R h) hi
    have hs := iIndepFun.map_fun_eq_pi_map
      (fun a=>(measurable_pi_apply (slot C k cfg h a)).aemeasurable) hj
    have hm (a : K C k cfg) : ν.map (fun z : Slot C (k+1) cfg→E=>z (slot C k cfg h a))=γ :=
      (measurePreserving_eval (fun _ : Slot C (k+1) cfg=>γ) (slot C k cfg h a)).map_eq
    change ν.map f=_
    exact hs.trans (congrArg Measure.pi (funext hm))
  let P := fun j : Option (Ref cfg)=>Measure.pi (fun _ : Label C k cfg j=>γ)
  let D := MeasurableEquiv.piCurry (fun (j : Option (Ref cfg)) (_ : Label C k cfg j)=>E)
  have hD : MeasurePreserving D (Measure.pi fun _ : K C k cfg=>γ) (Measure.pi P) := by
    refine ⟨D.measurable,?_⟩
    simpa only [P,D,Measure.infinitePi_eq_pi] using
      Measure.infinitePi_map_piCurry (fun (j : Option (Ref cfg)) (_ : Label C k cfg j)=>γ)
  let ref := Measure.pi (fun j : Ref cfg=>Measure.pi (fun _ : ColdStartV13.VisitGaussianOffTreeAuxRequests.KR C k cfg j=>γ))
  let rotate := ((MeasurePreserving.id ref).prod (measurePreserving_funUnique γ Unit)).comp (ColdStartV13.VisitGaussianOffTreeAuxProduct.option_preserving P)
  let M : MeasurePreserving _ _ (packetMeasure C k cfg) := rotate.comp (hD.comp hf)
  refine ⟨_,M,?_⟩
  intro n
  change ((fun j a=>project C (k+1) cfg n (slot C k cfg h ⟨some j,a⟩)),
    project C (k+1) cfg n (slot C k cfg h ⟨none,()⟩))=readPacket C k cfg n
  unfold project readPacket
  simp only [read_slot,tag]
  rfl

end
end ColdStartV13.VisitGaussianV0704Step44PhysicalPacketProjection
#print axioms ColdStartV13.VisitGaussianV0704Step44PhysicalPacketProjection.actual
