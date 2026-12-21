import ColdStartV13.VisitGaussianOffTreeAuxSuccessor
import ColdStartV13.VisitGaussianOffTreeRefSubProduct

open private ColdStartV13.VisitGaussianOffTreeSubTape.refIndex
  ColdStartV13.VisitGaussianOffTreeSubTape.get_equiv
  ColdStartV13.VisitGaussianOffTreeSubTape.ref_list from ColdStartV13.VisitGaussianOffTreeSubTape
namespace ColdStartV13.VisitGaussianV0704Step03PhysicalPacket
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeHistoryState
open ColdStartV13.VisitGaussianOffTreeStoredForces ColdStartV13.VisitGaussianOffTreeReferenceMass
open ColdStartV13.VisitGaussianOffTreeReferenceLaw ColdStartV13.VisitGaussianOffTreeAuxRequests
open ColdStartV13.VisitGaussianOffTreeSubTape ColdStartV13.VisitGaussianOffTreeVarianceBlock
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianOffTreeSolve
open ColdStartV13.VisitGaussianOffTreeFiniteReplay ColdStartV13.VisitGaussianOffTreeLive
open MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "γ" => stdGaussian E

abbrev Packet (C : Data d) (k : ℕ) (cfg : Config C.p d) :=
  ((j:Ref cfg)→KR C k cfg j→E)×E

def packetMeasure (C : Data d) (k : ℕ) (cfg : Config C.p d) : Measure (Packet C k cfg) :=
  (Measure.pi (fun j : Ref cfg=>Measure.pi (fun _ : KR C k cfg j=>γ))).prod γ

/-- Exactly the private part of this physical call: the original
auxiliary subtree requests and the original new N. Physical G is not
a component of this packet. -/
def readPacket (C : Data d) (k : ℕ) (cfg : Config C.p d) (n : Noise C.p d) :
    Packet C k cfg :=
  ((fun j a=>let p:=(refList C k cfg j).get a;toLp 2 (n p.1 p.2)),
    toLp 2 (n cfg.path .shift))

/-- The physical comparator's current W read from its actual reference
returns and its own N. This is definitionally PhysicalBranch.step.W
when that traversal is later imported; G is not used to construct W. -/
def readMark (C : Data d) (B : ClockBank d) (k : ℕ)
    (s : State C.p d) (n : Noise C.p d) : E :=
  let r := fun a : Addr C.p =>
    ((reference s a).map (VisitGaussianOffTreeCompareVisit.visit C B n k)).getD ⟨0,none,[]⟩
  normalizedW C s (rawShift C s k
    (((activeRefs s.cfg.row).map (fun a=>a.2 • (r a.1).ret)).sum)
    (toLp 2 (n s.cfg.path .shift)))

private theorem ref_packet (C : Data d) (k : ℕ) (cfg cfg' : Config C.p d) (j : Ref cfg)
    (h : referCfg cfg (rowAt cfg j).1=some cfg') (n : Noise C.p d) :
    refRead C k cfg cfg' j h ((readPacket C k cfg n).1 j)=project C k cfg' n := by
  funext i
  let e := ColdStartV13.VisitGaussianOffTreeSubTape.refIndex C k cfg cfg' j h
  have he : (refList C k cfg j).get (e.symm i)=
      (VisitGaussianOffTreeCompareSupport.nativeSupport C k cfg').get i :=
    ColdStartV13.VisitGaussianOffTreeSubTape.get_equiv
      (ColdStartV13.VisitGaussianOffTreeSubTape.ref_list C k cfg cfg' j h) i
  exact congrArg (fun a : List (Edge C.p)×NoiseRole=>(toLp 2 (n a.1 a.2) : E)) he

private theorem get_sum {T : Type*} (l : List T) (f : T→E) :
    (∑j : Fin l.length,f (l.get j))=(l.map f).sum := by
  simp only [Fin.sum_univ_def,List.get_eq_getElem]
  rw [←List.ofFn_eq_map,List.ofFn_getElem_eq_map l f]

private theorem variance_nonneg (C : Data d) (k : ℕ) :
    0≤ForceTree.noiseVariance (outputWeight C.p) k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    exact add_nonneg zero_le_one (mul_nonneg (Finset.sum_nonneg fun i _=>sq_nonneg (outputWeight C.p i)) ih)

set_option maxHeartbeats 420000 in
/-- Literal one-packet physical W law after the true auxiliary
variance induction. This emits the same native normalized W without
regenerating G. Each frozen history yields a standard fresh mark. -/
theorem actual {H : Type*} [MeasurableSpace H]
    (C : Data d) (B : ClockBank d) (bank : GenuineBank C B)
    {b k : ℕ} {cfg : Config C.p d} (s : H→State C.p d)
    (family : Family C b (k+1) cfg s) (stored : ∀h,Consistent C (s h)) :
    ∃ M : H×Packet C k cfg→E,Measurable M ∧
      (∀ h,(packetMeasure C k cfg).map (fun z=>M (h,z))=γ) ∧
      ∀ h n,M (h,readPacket C k cfg n)=readMark C B k (s h) n := by
  classical
  choose RC RF hrCfg hrState hrFamily hrTask hrStored hrMeas hrLaw using
    VisitGaussianOffTreeReferenceIH.actual C B k
      (VisitGaussianOffTreeAuxSuccessor.all C B bank k) s family stored
  let a := fun j : Ref cfg=>(rowAt cfg j).2
  let v := ForceTree.noiseVariance (outputWeight C.p) k
  let R := VisitScales.R C.q (cfg.row.radius*cfg.row.speed)
  let ω := VisitShift.endpoint R
  let sh := shift (d:=d) a cfg.row.radius ω v (shiftNorm cfg.scope cfg.row)
  let P := fun j : Ref cfg=>Measure.pi (fun _ : KR C k cfg j=>γ)
  let F := fun (j : Ref cfg) (q : H×(KR C k cfg j→E))=>
    centered C B k (RC j) (RF j q.1) (refRead C k cfg (RC j) j (hrCfg j) q.2)
  let M := fun q : H×Packet C k cfg=>sh (fun j=>F j (q.1,q.2.1 j),q.2.2)
  have hRef (j : Ref cfg) := VisitGaussianOffTreeRefSubProduct.actual C B k cfg (RC j) j (hrCfg j)
    (RF j) (hrMeas j) (normal (Real.sqrt v/childSpeed cfg j)) (hrLaw j)
  have hF (j : Ref cfg) : Measurable (F j) := (hRef j).1
  have hFL (h : H) (j : Ref cfg) : (P j).map (fun z=>F j (h,z))=
      normal (Real.sqrt v/childSpeed cfg j) := (hRef j).2 h
  have hm : Measurable sh := by unfold sh shift;fun_prop
  have hV := valid C family.ready
  have hGood := (shapes C family.ready.1).1
  have hω : 0<ω := by
    unfold ω VisitShift.endpoint
    apply Real.sqrt_pos.2
    nlinarith [pow_le_pow_left₀ (ratio_pos C hV).le hV.ratio_hi 2]
  refine ⟨M,?_,?_,?_⟩
  · have hM : Measurable (fun q : H×Packet C k cfg=>fun j=>F j (q.1,q.2.1 j)) :=
      measurable_pi_iff.mpr (fun j=>(hF j).comp
        (measurable_fst.prodMk ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))))
    exact hm.comp (hM.prodMk (measurable_snd.comp measurable_snd))
  · intro h
    let f := fun u : (j:Ref cfg)→KR C k cfg j→E=>fun j=>F j (h,u j)
    have hSec (j : Ref cfg) : Measurable (fun z : KR C k cfg j→E=>F j (h,z)) :=
      (hF j).comp (measurable_const.prodMk measurable_id)
    have hf : Measurable f :=
      measurable_pi_iff.mpr (fun j=>(hSec j).comp (measurable_pi_apply j))
    let : ∀j,SigmaFinite ((P j).map (fun z=>F j (h,z))) := by
      intro j
      rw [hFL]
      infer_instance
    have hPi : (Measure.pi P).map f=Measure.pi (fun j=>normal (Real.sqrt v/childSpeed cfg j)) := by
      unfold f
      rw [Measure.pi_map_pi (fun j=>(hSec j).aemeasurable)]
      simp only [hFL]
    change ((Measure.pi P).prod γ).map (sh ∘ Prod.map f id)=γ
    rw [←Measure.map_map hm (hf.prodMap measurable_id),←Measure.map_prod_map _ _ hf measurable_id,
      Measure.map_id,hPi]
    exact law a (childSpeed cfg) (radius_pos C hV) hω (variance_nonneg C k)
      (VisitGaussianOffTreeReferenceMass.actual cfg hGood) (radicand C family.ready)
  · intro h n
    let s₀:=s h
    let K := fun addr=>(((reference s₀ addr).map (visit C B n k)).getD ⟨0,none,[]⟩).ret
    have hr : s₀.cfg.row.radius=cfg.row.radius := congrArg (Label.r ∘ Layout.row) (family.layout h)
    have hd : s₀.cfg.row.speed=cfg.row.speed := congrArg (Label.δ ∘ Layout.row) (family.layout h)
    have hR' : radiusRatio C s₀=R := by simp only [radiusRatio,R,hr,hd]
    have hD : shiftNorm s₀.cfg.scope s₀.cfg.row=shiftNorm cfg.scope cfg.row :=
      VisitGaussianOffTreeCreatorError.shiftNorm_eq (family.layout h)
    have hp := congrArg Layout.path (family.layout h)
    have hRefs := VisitGaussianOffTreeLayout.active (family.layout h)
    have he (j : Ref cfg) : F j (h,(readPacket C k cfg n).1 j)=
        K (rowAt cfg j).1-s₀.forces (rowAt cfg j).1 := by
      unfold F
      rw [ref_packet C k cfg (RC j) j (hrCfg j) n,
        VisitGaussianOffTreeAuxCache.actual C B n k (RC j) (RF j h) ((hrFamily j).layout h)
          ((congrArg Layout.task ((hrFamily j).layout h)).trans (hrTask j)),←hrStored j h]
      simp only [K,s₀,hrState j h,Option.map_some,Option.getD_some]
    change M (h,readPacket C k cfg n)=normalizedW C s₀
      (rawShift C s₀ k (((activeRefs s₀.cfg.row).map (fun x=>x.2 • K x.1)).sum) (toLp 2 (n s₀.cfg.path .shift)))
    rw [VisitGaussianOffTreeAuxRenderer.normalized_eq C s₀ k K]
    have hN : (readPacket C k cfg n).2=toLp 2 (n s₀.cfg.path .shift) :=
      congrArg (fun l : List (Edge C.p)=>toLp 2 (n l .shift)) hp.symm
    unfold M sh
    simp only [shift,hr,hR',hN,a]
    simp_rw [he]
    let f : Addr C.p × ℝ → E := fun t=>t.2 • (K t.1-s₀.forces t.1)
    have h₀ : (∑ j : Ref cfg, f (rowAt cfg j))=((activeRefs cfg.row).map f).sum :=
      get_sum (activeRefs cfg.row) f
    have h₁ : (∑ j : Ref s₀.cfg, f (rowAt s₀.cfg j))=((activeRefs s₀.cfg.row).map f).sum :=
      get_sum (activeRefs s₀.cfg.row) f
    have hSum : (∑ j : Ref cfg, f (rowAt cfg j))=∑ j : Ref s₀.cfg, f (rowAt s₀.cfg j) :=
      h₀.trans ((congrArg (fun l : List (Addr C.p × ℝ)=>(l.map f).sum) hRefs.symm).trans h₁.symm)
    rw [hSum,hD]
end
end ColdStartV13.VisitGaussianV0704Step03PhysicalPacket
#print axioms ColdStartV13.VisitGaussianV0704Step03PhysicalPacket.actual
