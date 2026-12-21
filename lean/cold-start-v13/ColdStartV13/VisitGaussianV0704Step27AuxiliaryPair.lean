import ColdStartV13.VisitGaussianV0704Step03PhysicalPacket
import ColdStartV13.VisitGaussianOffTreeFreshHistory

namespace ColdStartV13.VisitGaussianV0704Step27AuxiliaryPair
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianOffTreeFiniteReplay ColdStartV13.VisitGaussianOffTreeHistoryState
open ColdStartV13.VisitGaussianOffTreeStoredForces ColdStartV13.VisitGaussianOffTreeTapePull
open ColdStartV13.VisitGaussianOffTreeAuxRequests ColdStartV13.VisitGaussianOffTreeSubTape
open ColdStartV13.VisitGaussianV0704Step03PhysicalPacket
open MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "Z" => E×E
local notation "γ" => stdGaussian E

/-- Literal auxiliary W and the current readGain from the same source.
Once the path traversal is imported this is definitionally its pair
of Step fields W and G; construction does not depend on path geometry. -/
def pairedRead (C : Data d) (B : ClockBank d) (k : ℕ)
    (s : State C.p d) (n : Noise C.p d) : Z :=
  (readMark C B k s n,toLp 2 (readGain n s.cfg))

private theorem packet_project (C : Data d) (k : ℕ) (cfg : Config C.p d)
    (aux : cfg.task=.auxiliary) (n : Noise C.p d) :
    (splitTape C k cfg aux (project C (k+1) cfg n)).1.1=readPacket C k cfg n := by
  refine Prod.ext ?_ ((current_project C k cfg aux n).1)
  funext j a
  exact read_project C k cfg aux n (.inl (some (some j))) a

set_option maxHeartbeats 350000 in
/-- Original auxiliary W,G on one fixed finite private tape.
Invokes the actual reference-depth induction (through Step03), so
the fresh law is for the numeric comparison renderer, not a given
transport or a separately chosen Ψ. -/
theorem render {H : Type*} [MeasurableSpace H] (C : Data d) (B : ClockBank d)
    (bank : GenuineBank C B) {b k : ℕ} {cfg : Config C.p d}
    (s : H→State C.p d) (F : Family C b (k+1) cfg s) (hQ : ∀h,Consistent C (s h))
    (aux : cfg.task=.auxiliary) :
    let Γ := Measure.pi (fun _ : Slot C (k+1) cfg=>γ)
    ∃ K : H×(Slot C (k+1) cfg→E)→Z,Measurable K ∧
      (∀h,Γ.map (fun z=>K (h,z))=Measure.prod γ γ) ∧
      ∀ h n,K (h,project C (k+1) cfg n)=pairedRead C B k (s h) n := by
  intro Γ
  obtain ⟨M,hM,hML,hSame⟩:=VisitGaussianV0704Step03PhysicalPacket.actual C B bank s F hQ
  let split := splitTape C k cfg aux
  let K := fun p : H×(Slot C (k+1) cfg→E)=>
    (M (p.1,(split p.2).1.1),(split p.2).1.2)
  have hSplit : Measurable split := split_measurable C k cfg aux
  have hRef : Measurable (fun p : H×(Slot C (k+1) cfg→E)=>(split p.2).1.1) :=
    measurable_fst.comp (measurable_fst.comp (hSplit.comp measurable_snd))
  have hG : Measurable (fun p : H×(Slot C (k+1) cfg→E)=>(split p.2).1.2) :=
    measurable_snd.comp (measurable_fst.comp (hSplit.comp measurable_snd))
  refine ⟨K,(hM.comp (measurable_fst.prodMk hRef)).prodMk hG,?_,?_⟩
  · intro h
    let f := fun z : Packet C k cfg=>M (h,z)
    have hf : Measurable f := hM.comp measurable_prodMk_left
    let PR := packetMeasure C k cfg
    let : IsProbabilityMeasure PR := by
      unfold PR packetMeasure
      infer_instance
    let PO := Measure.pi (fun j : Clock C.p=>Measure.pi (fun _ : KO C k cfg j=>γ))
    let g : Packet C k cfg × E→Z := Prod.map f id
    let N := (PR.prod γ).prod PO
    let g₀ := g ∘ (Prod.fst :
      (Packet C k cfg × E) × ((i : Clock C.p)→KO C k cfg i→E)→Packet C k cfg × E)
    have hg : Measurable g := hf.prodMap measurable_id
    have hg₀ : Measurable g₀ := hg.comp measurable_fst
    have hSp : Γ.map split=N := split_law C 0 F.ready aux
    change Γ.map (g₀ ∘ split)=_
    have hComp : (Γ.map split).map g₀=Γ.map (g₀ ∘ split) := Measure.map_map hg₀ hSplit
    have hPr : N.map (Prod.fst :
        (Packet C k cfg × E) × ((i : Clock C.p)→KO C k cfg i→E)→Packet C k cfg × E)=PR.prod γ :=
      (measurePreserving_fst (μ:=PR.prod γ) (ν:=PO)).map_eq
    have hMapFst : (N.map (Prod.fst :
        (Packet C k cfg × E) × ((i : Clock C.p)→KO C k cfg i→E)→Packet C k cfg × E)).map g=N.map g₀ :=
      Measure.map_map hg measurable_fst
    have hMid : N.map g₀=(PR.prod γ).map g := hMapFst.symm.trans (congrArg (Measure.map g) hPr)
    have hProd₀ : (PR.map f).prod (Measure.map id γ)=(PR.prod γ).map g :=
      Measure.map_prod_map PR γ hf measurable_id
    have hProd : (PR.prod γ).map g=(PR.map f).prod γ :=
      hProd₀.symm.trans (congrArg (fun q : Measure E=>(PR.map f).prod q) Measure.map_id)
    exact hComp.symm.trans
      ((congrArg (Measure.map g₀) hSp).trans
        (hMid.trans (hProd.trans (congrArg (fun q : Measure E=>q.prod γ) (hML h)))))
  · intro h n
    have ht : (s h).cfg.task=.auxiliary := (congrArg Layout.task (F.layout h)).trans aux
    have hp : (s h).cfg.path=cfg.path := congrArg Layout.path (F.layout h)
    change (M (h,(split (project C (k+1) cfg n)).1.1),
      (split (project C (k+1) cfg n)).1.2)=_
    rw [packet_project C k cfg aux n,hSame h n,(current_project C k cfg aux n).2]
    have hGain : (toLp 2 (n cfg.path .auxiliary) : E)=toLp 2 (readGain n (s h).cfg) := by
      simp only [readGain,ht,reduceCtorEq,ite_false,hp]
    exact congrArg (fun g : E=>(readMark C B k (s h) n,g)) hGain

/-- Measured random entry, with the already verified original private
subtree product attached. The entering state stays exactly h. This
is the local product law needed by the original numerical residual. -/
theorem retained {H : Type*} [MeasurableSpace H] (μ : Measure H) [IsProbabilityMeasure μ]
    (C : Data d) (B : ClockBank d) (bank : GenuineBank C B) {b k : ℕ} {cfg : Config C.p d}
    (s : H→State C.p d) (F : Family C b (k+1) cfg s) (hQ : ∀h,Consistent C (s h))
    (aux : cfg.task=.auxiliary) :
    let Γ := Measure.pi (fun _ : Slot C (k+1) cfg=>γ)
    ∃ K : H×(Slot C (k+1) cfg→E)→Z,
      MeasurePreserving (fun p=>(p.1,K p)) (μ.prod Γ) (μ.prod (Measure.prod γ γ)) ∧
      ∀ h n,K (h,project C (k+1) cfg n)=pairedRead C B k (s h) n := by
  intro Γ
  obtain ⟨K,hM,hFiber,hSame⟩:=render C B bank s F hQ aux
  exact ⟨K,⟨measurable_fst.prodMk hM,
    VisitGaussianOffTreeFreshHistory.retain μ Γ (Measure.prod γ γ) K hM hFiber⟩,hSame⟩

end
end ColdStartV13.VisitGaussianV0704Step27AuxiliaryPair
#print axioms ColdStartV13.VisitGaussianV0704Step27AuxiliaryPair.render
#print axioms ColdStartV13.VisitGaussianV0704Step27AuxiliaryPair.retained
