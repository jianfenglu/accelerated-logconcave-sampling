import ColdStartV13.VisitGaussianSupply
import ColdStartV13.InfiniteTapeReplay
import Mathlib.Probability.Independence.InfinitePi

/-! The actual addressed scalar Gaussian tape admits independent blocks
for seed, one full physical step, and decoder. Independent copies merely
supply unused coordinates; the merged tape has exactly the source law. -/
namespace ColdStartV13.VisitDriverTape
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitScheduledDriver
open scoped ENNReal ProbabilityTheory
noncomputable section

abbrev Block := Option (Option ℕ)
abbrev Blocks (d : ℕ) := Block → Realization d

def stepBlock (i : ℕ) : Block := some (some i)
def decoderBlock : Block := some none
def initialBlock : Block := none

def addressBlock {d : ℕ} : Address d → Block
  | .inl (i,_) => stepBlock i
  | .inr (⟨_,tag⟩,_) =>
    match tag with
    | .firstX | .firstP => initialBlock
    | .physicalBase i _ | .physicalVisit i _ _ | .position i | .refresh i => stepBlock i
    | .decoderRoot | .decoderBase _ | .decoderVisit _ _ | .decoderSmooth => decoderBlock

def mergeTape {d : ℕ} (ω : Blocks d) (a : Address d) : ℝ := ω (addressBlock a) a

def blockLaw (d : ℕ) : Measure (Blocks d) :=
  Measure.infinitePi (fun _ : Block => baseMeasure d)

instance (d : ℕ) : IsProbabilityMeasure (blockLaw d) := by unfold blockLaw; infer_instance

theorem mergeTape_measurable (d : ℕ) : Measurable (mergeTape (d:=d)) := by
  apply Measurable.of_eval
  intro a
  exact (measurable_pi_apply a).comp (measurable_pi_apply (addressBlock a))

theorem mergeTape_law (d : ℕ) : (blockLaw d).map mergeTape = baseMeasure d := by
  let μ := fun (_ : Block) (_ : Address d) => gaussianReal 0 1
  let C := MeasurableEquiv.curry Block (Address d) ℝ
  have hC : (Measure.infinitePi (fun k : Block × Address d => μ k.1 k.2)).map C = blockLaw d :=
    Measure.infinitePi_map_curry μ
  rw [← hC,Measure.map_map (mergeTape_measurable d) C.measurable]
  exact Measure.map_infinitePi_infinitePi_of_inj
    (show Function.Injective (fun a : Address d => (addressBlock a,a)) from fun _ _ h => congrArg Prod.snd h)

@[simp] theorem merge_firstX {d : ℕ} (w : Blocks d) :
    (source (mergeTape w)).firstX = (source (w initialBlock)).firstX := rfl

@[simp] theorem merge_firstP {d : ℕ} (w : Blocks d) :
    (source (mergeTape w)).firstP = (source (w initialBlock)).firstP := rfl

@[simp] theorem merge_step {d : ℕ} (w : Blocks d) (p i : ℕ) :
    (source (mergeTape w)).step p i = (source (w (stepBlock i))).step p i := rfl

@[simp] theorem merge_finish {d : ℕ} (w : Blocks d) (p : ℕ) :
    (source (mergeTape w)).finish p = (source (w decoderBlock)).finish p := rfl

theorem restricted_block_independent {d : ℕ} (s : Finset Block) {b : Block} (hb : b∉s) :
    (fun w : Blocks d => s.restrict w) ⟂ᵢ[blockLaw d] (fun w => w b) := by
  let t := ({b}:Finset Block)
  let j : t := ⟨b,by simp [t]⟩
  have hI : iIndepFun (fun i (w : Blocks d) => w i) (blockLaw d) :=
    iIndepFun_infinitePi (X:=fun _ => id) (fun _ => measurable_id)
  exact (hI.indepFun_finset s t (Finset.disjoint_singleton_right.mpr hb)
    (fun i => measurable_pi_apply i)).comp measurable_id (measurable_pi_apply j)

theorem eval_block_law {d : ℕ} (b : Block) :
    (blockLaw d).map (fun w => w b) = baseMeasure d :=
  Measure.infinitePi_map_eval _ _

section Replay
open Classical
variable {d : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def pastBlocks (j : ℕ) : Finset Block :=
  insert initialBlock ((Finset.range j).image stepBlock)

theorem initial_mem_past (j : ℕ) : initialBlock∈pastBlocks j := by simp [pastBlocks]

theorem step_mem_past {i j : ℕ} (h : i<j) : stepBlock i∈pastBlocks j :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr h))

theorem step_notMem_past (j : ℕ) : stepBlock j∉pastBlocks j := by
  simp [pastBlocks,initialBlock,stepBlock]

theorem decoder_notMem_past (j : ℕ) : decoderBlock∉pastBlocks j := by
  simp [pastBlocks,decoderBlock,initialBlock,stepBlock]

def foldDriver (S : Realization d→X) (T : ℕ→X×Realization d→X) :
    ℕ→Blocks d→X
  | 0, ω => S (ω initialBlock)
  | j+1, ω => T j (foldDriver S T j ω,ω (stepBlock j))

theorem foldDriver_measurable {S : Realization d→X} {T : ℕ→X×Realization d→X}
    (hS : Measurable S) (hT : ∀ j, Measurable (T j)) (j : ℕ) :
    Measurable (foldDriver S T j) := by
  induction j with
  | zero => exact hS.comp (measurable_pi_apply _)
  | succ j ih => exact (hT j).comp (ih.prodMk (measurable_pi_apply _))

omit [MeasurableSpace X] in
theorem foldDriver_congr {S : Realization d→X} {T : ℕ→X×Realization d→X}
    (j : ℕ) {ω ω' : Blocks d} (h : ∀ b∈pastBlocks j, ω b=ω' b) :
    foldDriver S T j ω=foldDriver S T j ω' := by
  induction j with
  | zero => exact congrArg S (h _ (initial_mem_past 0))
  | succ j ih =>
    simp only [foldDriver]
    rw [h _ (step_mem_past (Nat.lt_succ_self j)),ih]
    intro b hb
    apply h
    change b ∈ insert initialBlock ((Finset.range j).image stepBlock) at hb
    change b ∈ insert initialBlock ((Finset.range (j+1)).image stepBlock)
    exact (Finset.insert_subset_insert initialBlock
      (Finset.image_subset_image (Finset.range_mono (Nat.le_succ j)))) hb

def fillPast (j : ℕ) (ω : pastBlocks j→Realization d) (b : Block) : Realization d :=
  if h : b∈pastBlocks j then ω ⟨b,h⟩ else fun _ => 0

theorem fillPast_measurable (j : ℕ) : Measurable (fillPast (d:=d) j) := by
  apply Measurable.of_eval
  intro b
  unfold fillPast
  split
  · exact measurable_pi_apply _
  · exact measurable_const

theorem foldDriver_pair_law {S : Realization d→X} {T : ℕ→X×Realization d→X}
    (hS : Measurable S) (hT : ∀ j, Measurable (T j)) (j : ℕ) {b : Block}
    (hb : b∉pastBlocks j) :
    (blockLaw d).map (fun ω => (foldDriver S T j ω,ω b)) =
      ((blockLaw d).map (foldDriver S T j)).prod (baseMeasure d) := by
  let g := (foldDriver S T j) ∘ fillPast (d:=d) j
  have hg := (foldDriver_measurable hS hT j).comp (fillPast_measurable (d:=d) j)
  have hEq : g ∘ (pastBlocks j).restrict = foldDriver S T j := by
    funext ω
    refine foldDriver_congr j (fun k hk => ?_)
    simp only [fillPast,dite_eq_left hk]
    rfl
  have hI := (restricted_block_independent (d:=d) (pastBlocks j) hb).comp hg
    (measurable_id (α:=Realization d))
  change (g ∘ (pastBlocks j).restrict) ⟂ᵢ[blockLaw d] (fun ω : Blocks d => ω b) at hI
  rw [hEq] at hI
  exact (hI.map_prod_eq_prod_map_map (foldDriver_measurable hS hT j).aemeasurable
    (measurable_pi_apply b).aemeasurable).trans (congrArg _ (eval_block_law b))

def rawStateLaw (S : Realization d→X) (T : ℕ→X×Realization d→X)
    (j : ℕ) : Measure X :=
  (blockLaw d).map (foldDriver S T j)

def blockKernel (R : X×Realization d→Y) : Kernel X Y :=
  (Kernel.id ×ₖ Kernel.const X (baseMeasure d)).map R

theorem blockKernel_markov {R : X×Realization d→Y} (hR : Measurable R) :
    IsMarkovKernel (blockKernel R) :=
  Kernel.IsMarkovKernel.map _ hR

theorem blockKernel_apply {R : X×Realization d→Y} (hR : Measurable R) (x : X) :
    blockKernel R x = (baseMeasure d).map (fun ω => R (x,ω)) := by
  rw [blockKernel, Kernel.map_apply _ hR, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hR measurable_prodMk_left]
  rfl

theorem blockKernel_mix (p : Measure X) [SFinite p] {R : X×Realization d→Y} (hR : Measurable R) :
    blockKernel R ∘ₘ p = (p.prod (baseMeasure d)).map R := by
  rw [blockKernel,← Measure.map_comp p _ hR,← Measure.compProd_eq_comp_prod,Measure.compProd_const]

theorem rawStateLaw_zero {S : Realization d→X} (hS : Measurable S) (T : ℕ→X×Realization d→X) :
    rawStateLaw S T 0=(baseMeasure d).map S := by
  change (blockLaw d).map (S ∘ fun ω => ω initialBlock)=_
  have hEval : Measurable (fun ω : Blocks d => ω initialBlock) := measurable_pi_apply _
  rw [← Measure.map_map hS hEval,eval_block_law]

theorem rawStateLaw_probability {S : Realization d→X} {T : ℕ→X×Realization d→X}
    (hS : Measurable S) (hT : ∀ j, Measurable (T j)) (j : ℕ) :
    IsProbabilityMeasure (rawStateLaw S T j) :=
  (Measure.isProbabilityMeasure_map_iff (foldDriver_measurable hS hT j).aemeasurable).mpr inferInstance

theorem rawStateLaw_succ {S : Realization d→X} {T : ℕ→X×Realization d→X}
    (hS : Measurable S) (hT : ∀ j, Measurable (T j)) (j : ℕ) :
    rawStateLaw S T (j+1)=blockKernel (T j) ∘ₘ rawStateLaw S T j := by
  let : IsProbabilityMeasure (rawStateLaw S T j) := rawStateLaw_probability hS hT j
  rw [blockKernel_mix _ (hT j),rawStateLaw,rawStateLaw,
    ← foldDriver_pair_law hS hT j (step_notMem_past j), Measure.map_map (hT j)
        ((foldDriver_measurable hS hT j).prodMk (measurable_pi_apply _))]
  rfl

theorem rawReadout_law {S : Realization d→X} {T : ℕ→X×Realization d→X}
    (hS : Measurable S) (hT : ∀ j, Measurable (T j)) (j : ℕ)
    {R : X×Realization d→Y} (hR : Measurable R) :
    (blockLaw d).map (fun ω => R (foldDriver S T j ω,ω decoderBlock))=
      blockKernel R ∘ₘ rawStateLaw S T j := by
  let : IsProbabilityMeasure (rawStateLaw S T j) := rawStateLaw_probability hS hT j
  rw [blockKernel_mix _ hR,rawStateLaw,
    ← foldDriver_pair_law hS hT j (decoder_notMem_past j),Measure.map_map hR
        ((foldDriver_measurable hS hT j).prodMk (measurable_pi_apply _))]
  rfl

end Replay
end
end ColdStartV13.VisitDriverTape

#print axioms ColdStartV13.VisitDriverTape.mergeTape_law
#print axioms ColdStartV13.VisitDriverTape.rawStateLaw_succ
#print axioms ColdStartV13.VisitDriverTape.rawReadout_law
