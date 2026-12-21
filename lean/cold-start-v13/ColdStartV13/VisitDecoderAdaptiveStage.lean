import ColdStartV13.VisitDecoderTerminalShift
import ColdStartV13.VisitAdaptiveIndependence

/-! One adaptive decoder interval. The measured entry can use any finite
set of grouped source blocks avoiding this interval. The map then uses
exactly the current source block and the literal replayed comparison
references. The retained history and adjusted Gaussian pair have a
product law. No posterior update or RMS assertion is made. -/
namespace ColdStartV13.VisitDecoderAdaptiveStage

open MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitController ColdStartV13.VisitStorageBridge
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitRecursiveGaussian ColdStartV13.VisitRecursiveGaussianActual
open ColdStartV13.VisitComparisonReplay ColdStartV13.VisitNormalizedProgram
open ColdStartV13.VisitAddressedComparison ColdStartV13.VisitProductionComparison
open ColdStartV13.VisitDecoderTapeLaw ColdStartV13.VisitDecoderRayTape
open ColdStartV13.VisitDecoderAdjustedSlice ColdStartV13.VisitDecoderTerminalShift
open ColdStartV13.VisitGaussianBlocks ColdStartV13.VisitShiftVariance
open ColdStartV13.VisitZeroVarianceSlots ColdStartV13.VisitIgnoreGhosts
open ColdStartV13.VisitAdaptiveIndependence
open scoped ProbabilityTheory

noncomputable section
variable {p m d : ℕ}

abbrev StageBlock (p m d : ℕ) (i : Option (Fin m)) := BlockSlot p i→Space d

def stageLaw (p m d : ℕ) (i : Option (Fin m)) : Measure (StageBlock p m d i) :=
  Measure.infinitePi fun _ : BlockSlot p i => stdGaussian (Space d)

instance (i : Option (Fin m)) : IsProbabilityMeasure (stageLaw p m d i) := by
  unfold stageLaw
  infer_instance

def stageExpand (j : Fin m) (u : StageBlock p m d (some j)) : Realization d := by
  classical
  exact fun a => match a with
  | .inl _ => 0
  | .inr (⟨p',tag⟩,i) =>
    if hp : p'=p then
      match hp ▸ tag with
      | .decoderBase n => if n=j.val then (u (.inl ())).ofLp i else 0
      | .decoderVisit path role =>
        if hj : rayStage path=j.val then (u (.inr ⟨(path,role),hj⟩)).ofLp i else 0
      | _ => 0
    else 0

theorem stageExpand_measurable (j : Fin m) : Measurable (stageExpand (p:=p) (d:=d) j) := by
  classical
  have hv (a : BlockSlot p (some j)) (i : Fin d) :
      Measurable (fun u : StageBlock p m d (some j) => (u a).ofLp i) :=
    (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 (Vec d)).comp (measurable_pi_apply a))
  apply Measurable.of_eval
  rintro (a|⟨⟨p',tag⟩,i⟩)
  · exact measurable_const
  · by_cases h : p'=p
    · subst p'
      cases tag with
      | decoderBase n =>
        by_cases hn : n=j.val
        · simpa [stageExpand,hn] using hv (.inl ()) i
        · simp [stageExpand,hn]
      | decoderVisit a r =>
        by_cases ha : rayStage a=j.val
        · simpa [stageExpand,ha] using hv (.inr ⟨(a,r),ha⟩) i
        · simp [stageExpand,ha]
      | _ => simp [stageExpand]
    · simpa only [stageExpand,dite_eq_right h] using
        (show Measurable (fun _ : StageBlock p m d (some j) => (0 : ℝ)) from measurable_const)

theorem stageExpand_base (j : Fin m) (u : StageBlock p m d (some j)) :
    readVector (stageExpand j u) (VectorTag.decoderBase (p:=p) j.val)=(u (.inl ())).ofLp := by
  funext i
  simp [stageExpand,readVector]

theorem stageExpand_visit (j : Fin m) (u : StageBlock p m d (some j))
    (a : List (Edge p)) (r : NoiseRole) (hj : rayStage a=j.val) :
    readVector (stageExpand j u) (VectorTag.decoderVisit a r)=(u (.inr ⟨(a,r),hj⟩)).ofLp := by
  funext i
  simp [stageExpand,readVector,hj]

def actualStage (j : Fin m) (ω : Realization d) : StageBlock p m d (some j) :=
  groupDecoderTape (readDecoderTape ω) (some j)

theorem actualStage_preserves (j : Fin m) :
    MeasurePreserving (actualStage (p:=p) (d:=d) j) (baseMeasure d) (stageLaw p m d (some j)) := by
  have he : MeasurePreserving (fun t : GroupedDecoderTape p m d => t (some j))
      (groupedDecoderTapeLaw p m d) (stageLaw p m d (some j)) :=
    ⟨measurable_pi_apply _,Measure.infinitePi_map_eval (stageLaw p m d) (some j)⟩
  exact he.comp (actual_grouped_decoder_law p m d)

theorem actualStage_base (j : Fin m) (ω : Realization d) :
    readVector (stageExpand j (actualStage (p:=p) j ω)) (VectorTag.decoderBase (p:=p) j.val)=
      readVector ω (VectorTag.decoderBase (p:=p) j.val) :=
  stageExpand_base j (actualStage j ω)

theorem actualStage_visit (j : Fin m) (ω : Realization d) (a : List (Edge p)) (r : NoiseRole)
    (hj : rayStage a=j.val) :
    readVector (stageExpand j (actualStage (p:=p) j ω)) (.decoderVisit a r)=
      readVector ω (.decoderVisit a r) :=
  stageExpand_visit j (actualStage j ω) a r hj

variable {A K s n : ℕ} {cfg : Config (s*A) d}

theorem sourceDecoderPair_measurable (U : SourcePrior d) (live : Live A K s d n cfg)
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K)
    (k : ℕ) (depth : n+(k+1)+1=K/2) (j : ℕ) :
    Measurable (Function.uncurry (fun h => sourceDecoderPair U live hA hK hdy hcut k depth h j)) := by
  let M := actualModel hA hK hdy hcut U
  let W := referenceProjection (Precision.q A K) k cfg ∘ packingWithFirst
  have hW : Measurable W := by
    unfold W packingWithFirst
    exact (ContinuousLinearMap.continuous _).measurable.comp
      ((measurable_blockPacking _ _).comp (MeasurableEquiv.piFinSuccAbove _ _).symm.measurable)
  let V := History (s*A) d×Realization d
  let ng (v : V) := rayPair (s*A) j cfg.path v.2
  have hn : Measurable ng := (rayPair_measurable _ _ _).comp measurable_snd
  let C (v : V) := replayRef M hA hK hdy hcut k n live depth v.1
    (productionRead decoderTagOf v.2)
  have hC : Measurable C := by
    apply Measurable.of_eval
    intro i
    by_cases hi : (cfg.row.refs.get i).2=0
    · change Measurable (fun v : V => replayRef M hA hK hdy hcut k n live depth v.1
        (productionRead decoderTagOf v.2) i)
      simp only [replayRef,ite_eq_left hi,productionRead]
      exact measurable_const
    · let c := sliceTarget live i
      let hL := sliceTarget_live live (by omega) i
      let program := compile M hA hK hdy hcut k (n+1) c hL (by omega)
      let tape := compiledTapeRead M hA hK hdy hcut k (n+1) c hL (by omega)
      let f (v : V) : History (s*A) d × program.Tape :=
        (referenceHistory (cfg.row.refs.get i).1 v.1,tape (productionRead decoderTagOf v.2))
      have hT : Measurable tape := (addressed_tape_law M hA hK hdy hcut k (n+1) c hL (by omega)).measurable
      have hf : Measurable f := ((referenceHistory_measurable _).comp measurable_fst).prodMk
        (hT.comp ((productionRead_measurable _).comp measurable_snd))
      have hE : (fun v => C v i)=program.run ∘ f := by
        funext v
        change replayRef M hA hK hdy hcut k n live depth v.1 (productionRead decoderTagOf v.2) i=_
        unfold replayRef
        rw [ite_eq_right hi]
        rfl
      rw [hE]
      exact program.runMeasurable.comp hf
  exact (hW.comp ((measurable_fst.comp hn).prodMk hC)).prodMk (measurable_snd.comp hn)

attribute [local irreducible] sourceDecoderPair stageExpand

theorem stage_interpretation_eq (U : SourcePrior d) (live : Live A K s d n cfg)
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K)
    (k : ℕ) (depth : n+(k+1)+1=K/2) (j : Fin m)
    (hpath : cfg.path=rayPath (s*A) j.val) (h : History (s*A) d) (ω : Realization d) :
    sourceDecoderPair U live hA hK hdy hcut k depth h j.val (stageExpand (p:=s*A) j (actualStage j ω))=
      sourceDecoderPair U live hA hK hdy hcut k depth h j.val ω :=
  sourceDecoderPair_stage_congr U live hA hK hdy hcut k depth h j.val hpath _ _
    (actualStage_base j ω) (actualStage_visit j ω)

theorem stage_interpretation_law (U : SourcePrior d) (live : Live A K s d n cfg)
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K)
    (k : ℕ) (depth : n+(k+1)+1=K/2) (j : Fin m)
    (hpath : cfg.path=rayPath (s*A) j.val) (h : History (s*A) d) :
    (stageLaw (s*A) m d (some j)).map
      (fun z => sourceDecoderPair U live hA hK hdy hcut k depth h j.val (stageExpand j z))=
      (stdGaussian (Space d)).prod (stdGaussian (Space d)) := by
  let F := fun z : StageBlock (s*A) m d (some j) =>
    sourceDecoderPair U live hA hK hdy hcut k depth h j.val (stageExpand j z)
  have hF : Measurable F := ((sourceDecoderPair_measurable U live hA hK hdy hcut k depth j.val).comp
    (measurable_const.prodMk (stageExpand_measurable j)))
  let G := actualStage (p:=s*A) (d:=d) j
  have hG := actualStage_preserves (p:=s*A) (d:=d) j
  change (stageLaw (s*A) m d (some j)).map F=_
  rw [← hG.map_eq,Measure.map_map hF hG.measurable]
  change (baseMeasure d).map (F ∘ G)=_
  rw [show F ∘ G=sourceDecoderPair U live hA hK hdy hcut k depth h j.val from
      funext (stage_interpretation_eq U live hA hK hdy hcut k depth j hpath h),
    sourceDecoderPair_law]

section Prefix
variable {H : Type*} [MeasurableSpace H]

abbrev StagePrefix (p m d : ℕ) (S : Finset (Option (Fin m))) :=
  (i : S)→StageBlock p m d i.val

def readPrefix (S : Finset (Option (Fin m))) (ω : Realization d) : StagePrefix p m d S :=
  fun i => groupDecoderTape (readDecoderTape ω) i.val

theorem prefix_stage_joint (S : Finset (Option (Fin m))) (j : Fin m) (hj : some j∉S)
    (state : StagePrefix p m d S→H) (hm : Measurable state) :
    let enter := state ∘ readPrefix (p:=p) (d:=d) S
    (baseMeasure d).map (fun ω => (enter ω,actualStage (p:=p) (d:=d) j ω))=
      ((baseMeasure d).map enter).prod (stageLaw p m d (some j)) := by
  intro enter
  classical
  let μ := groupedDecoderTapeLaw p m d
  let : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (Measure.infinitePi (stageLaw p m d))
    infer_instance
  let g := fun t : GroupedDecoderTape p m d => state (fun i : S => t i.val)
  have hg : Measurable g := hm.comp (Measurable.of_eval (fun i => measurable_pi_apply i.val))
  let q := fun t : GroupedDecoderTape p m d => t (some j)
  have hq : Measurable q := measurable_pi_apply _
  let B : Finset (Option (Fin m)) := {some j}
  let b : B := ⟨some j,by simp [B]⟩
  have hI : iIndepFun (fun i (t : GroupedDecoderTape p m d) => t i) μ :=
    iIndepFun_infinitePi (X:=fun _ t => t) (fun _ => measurable_id)
  have hdis : Disjoint S B := Finset.disjoint_singleton_right.mpr hj
  have hind : IndepFun g q μ :=
    (hI.indepFun_finset S B hdis (fun i => measurable_pi_apply i)).comp hm (measurable_pi_apply b)
  have hqmap : μ.map q=stageLaw p m d (some j) :=
    Measure.infinitePi_map_eval (stageLaw p m d) (some j)
  have hJ := hind.map_prod_eq_prod_map_map hg.aemeasurable hq.aemeasurable
  rw [hqmap] at hJ
  let R := groupDecoderTape (p:=p) (k:=m) (d:=d) ∘ readDecoderTape
  have hR := actual_grouped_decoder_law p m d
  change (baseMeasure d).map ((fun t => (g t,q t)) ∘ R)=
    ((baseMeasure d).map (g ∘ R)).prod (stageLaw p m d (some j))
  rw [← Measure.map_map (hg.prodMk hq) hR.measurable,← Measure.map_map hg hR.measurable,hR.map_eq,hJ]

/-- Exact conditional law at one actual decoder-ray level. The prefix
can contain the root and all earlier levels, and the state extracted
from it can be any jointly measurable history. This assertion concerns
the true source Gaussian pair before the posterior center map. -/
theorem adjusted_stage_given_prefix (U : SourcePrior d) (live : Live A K s d n cfg)
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K)
    (k : ℕ) (depth : n+(k+1)+1=K/2) (j : Fin m)
    (hpath : cfg.path=rayPath (s*A) j.val)
    (S : Finset (Option (Fin m))) (hj : some j∉S)
    (state : StagePrefix (s*A) m d S→H) (hm : Measurable state)
    (entry : H→History (s*A) d) (he : Measurable entry) :
    let enter := state ∘ readPrefix (p:=s*A) (d:=d) S
    (baseMeasure d).map (fun ω =>
      (enter ω,sourceDecoderPair U live hA hK hdy hcut k depth (entry (enter ω)) j.val ω))=
      ((baseMeasure d).map enter).prod ((stdGaussian (Space d)).prod (stdGaussian (Space d))) := by
  intro enter
  let R := fun ω : Realization d => (enter ω,actualStage (p:=s*A) j ω)
  let G := fun h (v : StageBlock (s*A) m d (some j)) =>
    sourceDecoderPair U live hA hK hdy hcut k depth (entry h) j.val (stageExpand j v)
  have hG : Measurable (Function.uncurry G) :=
    (sourceDecoderPair_measurable U live hA hK hdy hcut k depth j.val).comp
      ((he.comp measurable_fst).prodMk ((stageExpand_measurable j).comp measurable_snd))
  have hR : Measurable R := by
    have hg := (actual_grouped_decoder_law (s*A) m d).measurable
    have hh : Measurable enter :=
      hm.comp ((Measurable.of_eval (fun i : S => measurable_pi_apply i.val)).comp hg)
    exact hh.prodMk (actualStage_preserves (p:=s*A) (d:=d) j).measurable
  have hRlaw := prefix_stage_joint (p:=s*A) S j hj state hm
  let F := fun t : H×StageBlock (s*A) m d (some j) => (t.1,G t.1 t.2)
  have hf : Measurable F := measurable_fst.prodMk hG
  have hlaw : ∀ h, (stageLaw (s*A) m d (some j)).map (G h)=
      (stdGaussian (Space d)).prod (stdGaussian (Space d)) :=
    fun h => stage_interpretation_law U live hA hK hdy hcut k depth j hpath (entry h)
  have hAdapt := adaptive_pair_map ((baseMeasure d).map enter) (stageLaw (s*A) m d (some j))
    ((stdGaussian (Space d)).prod (stdGaussian (Space d))) G hG (Filter.Eventually.of_forall hlaw)
  rw [show (fun ω => (enter ω,sourceDecoderPair U live hA hK hdy hcut k depth (entry (enter ω)) j.val ω))=
      F ∘ R from funext fun ω => Prod.ext rfl
        (stage_interpretation_eq U live hA hK hdy hcut k depth j hpath (entry (enter ω)) ω).symm,
    ← Measure.map_map hf hR]
  exact (congrArg (Measure.map F) hRlaw).trans hAdapt

end Prefix
end
end ColdStartV13.VisitDecoderAdaptiveStage

#print axioms ColdStartV13.VisitDecoderAdaptiveStage.actualStage_preserves
#print axioms ColdStartV13.VisitDecoderAdaptiveStage.stage_interpretation_law
#print axioms ColdStartV13.VisitDecoderAdaptiveStage.adjusted_stage_given_prefix
