import ColdStartV13.VisitGaussianV0704Step102DecoderExecutableValues
import ColdStartV13.VisitGaussianOffTreeCreatorError

namespace ColdStartV13.VisitGaussianV0704Step103DecoderExecutableTable
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitNoisePathTrace
open ColdStartV13.VisitGaussianOffTreeCompareVisit (State)
open ColdStartV13.VisitGaussianOffTreeHistoryState ColdStartV13.VisitGaussianOffTreeLayout
open ColdStartV13.VisitGaussianV0704Step102DecoderExecutableValues (accumulate_measurable)
open MeasureTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

def ref (C : Data d) (g : Vec d→Vec d) (n : Noise C.p d) (k : ℕ) (cfg : Config C.p d)
    (a : Addr C.p) : Result d :=
  ((referCfg cfg a).map (VisitController.visit C.q C.L g n k)).getD (bad d)

/-- The actual decoder-generated table is measurable in the two real
parent inputs computed from its own native reference returns and
same-tape elementary innovations. It does not use fitted forces or
future output tapes to build the current affine entries. -/
theorem actual {H : Type*} [MeasurableSpace H] {C : Data d}
    {b k : ℕ} {cfg : Config C.p d} {s : H→State C.p d}
    (T : Family C b (k+1) cfg s) (g : Vec d→Vec d) (n : H→Noise C.p d)
    (hn : ∀ p r,Measurable (fun h=>toLp 2 (n h p r) : H→E))
    (hR : ∀ a∈activeRefs cfg.row,Measurable (fun h=>
      toLp 2 (ref C g (n h) k (s h).cfg a.1).value : H→E)) :
    ∃ S G : H→E,Measurable S ∧ Measurable G ∧
      ∀ h,generatedTable C.q C.L g (n h) k (s h).cfg=
        gridRows C.q C.L (s h).cfg (fun j=>S h j) (fun j=>G h j) := by
  let v := fun (a : Addr C.p×ℝ) h=>ref C g (n h) k (s h).cfg a.1
  let r := cfg.row.radius
  let ω := VisitShift.endpoint (VisitScales.R C.q (cfg.row.radius*cfg.row.speed))
  let σ := ForceTree.noiseVariance (outputWeight C.p) k
  let J := r*Real.sqrt (ω^2-σ*shiftNorm cfg.scope cfg.row^2)
  let S := fun h=>toLp 2 (accumulate ((activeRefs cfg.row).map fun a=>(a.2,v a h)))+
    J • toLp 2 (n h cfg.path .shift)
  let G := fun h=>toLp 2 (readGain (n h) cfg)
  have hS : Measurable S := (accumulate_measurable (activeRefs cfg.row) Prod.snd v hR).add
    ((hn cfg.path .shift).const_smul J)
  have hG : Measurable G := by
    unfold G readGain
    exact hn cfg.path _
  refine ⟨S,G,hS,hG,?_⟩
  intro h
  have hr : (s h).cfg.row.radius=cfg.row.radius := congrArg (Label.r ∘ Layout.row) (T.layout h)
  have hδ : (s h).cfg.row.speed=cfg.row.speed := congrArg (Label.δ ∘ Layout.row) (T.layout h)
  have hp : (s h).cfg.path=cfg.path := congrArg Layout.path (T.layout h)
  have ht : (s h).cfg.task=cfg.task := congrArg Layout.task (T.layout h)
  have hD : shiftNorm (s h).cfg.scope (s h).cfg.row=shiftNorm cfg.scope cfg.row :=
    VisitGaussianOffTreeCreatorError.shiftNorm_eq (T.layout h)
  have hRefs := VisitGaussianOffTreeLayout.active (T.layout h)
  have hGain : readGain (n h) (s h).cfg=(fun j=>G h j) := by
    simp only [G,readGain,hp,ht]
  simp only [generatedTable,hGain,hRefs,hr,hδ,hp,hD,S,J,r,ω,σ,v,ref]
  congr 1

end
end ColdStartV13.VisitGaussianV0704Step103DecoderExecutableTable
#print axioms ColdStartV13.VisitGaussianV0704Step103DecoderExecutableTable.actual
