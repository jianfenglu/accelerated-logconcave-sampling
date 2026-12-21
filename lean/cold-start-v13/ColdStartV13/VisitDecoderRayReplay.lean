import ColdStartV13.VisitDecoderAdaptiveStage
import ColdStartV13.ComparisonTableBounds
import ColdStartV13.VisitNoisePathTrace

/-! Exact law induction for the signed comparison ray, on the original
decoder tape. The root uses the manuscript's signed implicit table.
Each subsequent state includes the whole stored comparison scope and
uses the real adjusted shift of the selected output-zero node. After
the prescribed depth, the trace is unchanged. The numerical discrepancy
between this comparison ray and the executed point queries is separate. -/
namespace ColdStartV13.VisitDecoderRayReplay

open MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitController ColdStartV13.VisitStorageBridge
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitRecursiveGaussian ColdStartV13.VisitRecursiveGaussianActual
open ColdStartV13.VisitDecoderTapeLaw ColdStartV13.VisitDecoderRayTape
open ColdStartV13.VisitDecoderTerminalShift ColdStartV13.VisitDecoderAdaptiveStage
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ComparisonImpulseGrowth ColdStartV13.GainActualForwardClock
open ColdStartV13.VisitNoisePathTrace ColdStartV13.Precision
open scoped ProbabilityTheory

noncomputable section
variable {A K s d m : ℕ}

structure Setup (A K s d m : ℕ) where
  prior : SourcePrior d
  large : 90≤A
  grid : 16≤K
  dyadic : K=2^s
  cutoff : A^2≤K
  depth : m+1=K/2

def geometry (A K s d : ℕ) : ℕ→Config (s*A) d
  | 0 => initialCfg .decode 0 0 (firstRoot (s*A))
  | n+1 => outTarget (A:=A) (K:=K) (geometry A K s d n) 0

theorem geometry_live (P : Setup A K s d m) {n : ℕ} (hn : n≤m) :
    Live A K s d n (geometry A K s d n) := by
  induction n with
  | zero => exact Live.root .decode 0 0 _
  | succ n ih =>
    exact Live.output (ih (by omega)) 0 0 0 (by have := P.depth; omega)

theorem geometry_path (A K s d j : ℕ) :
    (geometry A K s d j).path=rayPath (s*A) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change Edge.output 0 :: (geometry A K s d j).path=_
    rw [ih]
    rfl

def Setup.frame (P : Setup A K s d m) : Frame (s*A) (Precision.q A K) (bits A K s) (Space d) :=
  scheduledFrame P.large P.grid P.dyadic P.cutoff (P.prior.force A K)
    (fun hr hr₁ => actual_meanForce_lipschitz P.prior.kappa_ge (Precision.a_pos (by have := P.grid; omega))
      P.prior.differentiable P.prior.stronglyConvex P.prior.gradientLip P.prior.mode P.prior.mode_min _ hr hr₁)

abbrev Hist (A s d : ℕ) := History (s*A) d
abbrev Trace (A s d : ℕ) := ℕ→Hist A s d
abbrev Pair (d : ℕ) := Space d×Space d

def rootHistory (P : Setup A K s d m) (x z : Space d) : Hist A s d :=
  let Y := P.frame.rootSolve x z
  (Y (firstRoot (s*A)),fun a =>
    if a.1=0 then a.2.elim Y (fun _ => 0) else 0)

theorem rootHistory_measurable (P : Setup A K s d m) (x : Space d) :
    Measurable (rootHistory P x) := by
  let F := P.frame
  have hRight : Continuous (fun z : Space d => rootRight (s*A) x z) := by
    apply continuous_pi
    intro i
    change Continuous (fun z : Space d => x+(Quadrature.node ((2^(s*A))^2) i/2) • z)
    let c := Quadrature.node ((2^(s*A))^2) i/2
    have hc : Continuous (fun z : Space d => c • z) := (continuous_id (X:=Space d)).const_smul c
    have hx : Continuous (fun _ : Space d => x) := continuous_const
    exact hx.add hc
  have hSolve : Measurable (F.rootSolve x) :=
    (solve_lipschitz _ _ F.root_force_lip F.root_row F.root_contract).continuous.measurable.comp
      hRight.measurable
  apply ((measurable_pi_apply _).comp hSolve).prodMk
  apply Measurable.of_eval
  rintro ⟨i,a|a⟩ <;> by_cases hi : i=0
  · simpa only [rootHistory,ite_eq_left hi,Sum.elim_inl,Function.comp_def,F] using
      (measurable_pi_apply a).comp hSolve
  · simp [hi]
  · simp [hi]
  · simp [hi]

def rootTrace (P : Setup A K s d m) (x z : Space d) : Trace A s d :=
  fun i => if i=0 then rootHistory P x z else 0

theorem rootTrace_measurable (P : Setup A K s d m) (x : Space d) :
    Measurable (rootTrace P x) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i=0
  · simpa only [rootTrace,ite_eq_left hi] using rootHistory_measurable P x
  · simp [rootTrace,hi]

def updatedHistory (P : Setup A K s d m) (j : Fin m)
    (v : Hist A s d×Pair d) : Hist A s d :=
  outputHistory (geometry A K s d j.val).scope.length 0
    ((actualModel P.large P.grid P.dyadic P.cutoff P.prior).comparison
      (geometry_live P j.isLt.le)) v

theorem updatedHistory_measurable (P : Setup A K s d m) (j : Fin m) :
    Measurable (updatedHistory P j) :=
  outputHistory_measurable _ _ _ ((actualModel P.large P.grid P.dyadic P.cutoff P.prior).comparison_measurable _)

def appendHistory (P : Setup A K s d m) (j : Fin m)
    (v : Trace A s d×Pair d) : Trace A s d :=
  fun i => if i=j.val+1 then updatedHistory P j (v.1 j.val,v.2) else v.1 i

theorem appendHistory_measurable (P : Setup A K s d m) (j : Fin m) :
    Measurable (appendHistory P j) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i=j.val+1
  · simpa only [appendHistory,ite_eq_left hi,Function.comp_def] using
      (updatedHistory_measurable P j).comp
        (((measurable_pi_apply j.val).comp measurable_fst).prodMk measurable_snd)
  · simpa only [appendHistory,ite_eq_right hi,Function.comp_def] using
      (measurable_pi_apply i).comp (measurable_fst (α:=Trace A s d) (β:=Pair d))

def stagePair (P : Setup A K s d m) (j : Fin m)
    (h : Hist A s d) (u : StageBlock (s*A) m d (some j)) : Pair d :=
  sourceDecoderPair P.prior (geometry_live P j.isLt.le) P.large P.grid P.dyadic P.cutoff
    (m-(j.val+1)) (by have := P.depth; have := j.isLt; omega) h j.val (stageExpand j u)

attribute [local irreducible] sourceDecoderPair stageExpand

theorem stagePair_measurable (P : Setup A K s d m) (j : Fin m) :
    Measurable (Function.uncurry (stagePair P j)) := by
  let r := m-(j.val+1)
  have hd : j.val+(r+1)+1=K/2 := by
    dsimp [r]
    have := P.depth
    have := j.isLt
    omega
  have hm := sourceDecoderPair_measurable P.prior (geometry_live P j.isLt.le) P.large P.grid P.dyadic
    P.cutoff r hd j.val
  have hs : Measurable (stageExpand (p:=s*A) (d:=d) j) := stageExpand_measurable j
  exact hm.comp (measurable_fst.prodMk (hs.comp measurable_snd))

def groupedRead (A s d m : ℕ) (ω : Realization d) : GroupedDecoderTape (s*A) m d :=
  groupDecoderTape (readDecoderTape ω)

def rayRun (P : Setup A K s d m) (x : Space d)
    (w : GroupedDecoderTape (s*A) m d) : ℕ→Trace A s d
  | 0 => rootTrace P x (w none ())
  | j+1 =>
    let T := rayRun P x w j
    if hj : j<m then
      let i : Fin m := ⟨j,hj⟩
      appendHistory P i (T,stagePair P i (T j) (w (some i)))
    else T

theorem rayRun_measurable (P : Setup A K s d m) (x : Space d) (j : ℕ) :
    Measurable (fun w => rayRun P x w j) := by
  induction j with
  | zero => exact (rootTrace_measurable P x).comp ((measurable_pi_apply ()).comp (measurable_pi_apply none))
  | succ j ih =>
    by_cases hj : j<m
    · let i : Fin m := ⟨j,hj⟩
      have hI := (stagePair_measurable P i).comp
        (((measurable_pi_apply j).comp ih).prodMk (measurable_pi_apply (some i)))
      have hA := (appendHistory_measurable P i).comp (ih.prodMk hI)
      simpa only [rayRun,dite_eq_left hj,Function.comp_def,Function.uncurry_apply_pair,i] using hA
    · simpa only [rayRun,dite_eq_right hj] using ih

def stageSet (m j : ℕ) : Finset (Option (Fin m)) := by
  classical
  exact Finset.univ.filter fun i => i.elim True (fun r => r.val<j)

theorem stageSet_none (m j : ℕ) : none∈stageSet m j := by simp [stageSet]

theorem stageSet_some (j : ℕ) (i : Fin m) : some i∈stageSet m j ↔ i.val<j := by simp [stageSet]

theorem stageSet_mono {i j : ℕ} (h : i≤j) : stageSet m i⊆stageSet m j := by
  rintro (i'|i') hi'
  · exact stageSet_none _ _
  · exact (stageSet_some j i').2 (((stageSet_some i i').1 hi').trans_le h)

theorem rayRun_congr (P : Setup A K s d m) (x : Space d) (j : ℕ)
    (w w' : GroupedDecoderTape (s*A) m d) (hEq : ∀ i∈stageSet m j, w i=w' i) :
    rayRun P x w j=rayRun P x w' j := by
  induction j with
  | zero =>
    change rootTrace P x (w none ())=rootTrace P x (w' none ())
    rw [hEq none (stageSet_none _ _)]
  | succ j ih =>
    have hp := ih (fun i hi => hEq i (stageSet_mono (show j≤j+1 by omega) hi))
    by_cases hj : j<m
    · let i : Fin m := ⟨j,hj⟩
      have hI := hEq (some i) ((stageSet_some (j+1) i).2 (Nat.lt_succ_self j))
      simp only [rayRun,dite_eq_left hj]
      rw [hp,hI]
    · simpa only [rayRun,dite_eq_right hj] using hp

variable {p : ℕ}

def fillPrefix (S : Finset (Option (Fin m))) (w : StagePrefix p m d S) : GroupedDecoderTape p m d := by
  classical
  exact fun i => if hi : i∈S then w ⟨i,hi⟩ else 0

theorem fillPrefix_measurable (S : Finset (Option (Fin m))) :
    Measurable (fillPrefix (p:=p) (d:=d) S) := by
  classical
  apply Measurable.of_eval
  intro i
  by_cases hi : i∈S
  · simpa only [fillPrefix,dite_eq_left hi] using
      (measurable_pi_apply (⟨i,hi⟩ : S) : Measurable (fun w : StagePrefix p m d S => w ⟨i,hi⟩))
  · simp [fillPrefix,hi]

theorem rayRun_through_prefix (P : Setup A K s d m) (x : Space d) (j : ℕ) :
    (fun w : StagePrefix (s*A) m d (stageSet m j) => rayRun P x (fillPrefix _ w) j) ∘
      readPrefix (stageSet m j)=
    (fun ω => rayRun P x (groupedRead A s d m ω) j) := by
  funext ω
  apply rayRun_congr
  intro i hi
  simp [fillPrefix,readPrefix,groupedRead,hi]

def traceLaw (P : Setup A K s d m) (x : Space d) : ℕ→Measure (Trace A s d)
  | 0 => (stdGaussian (Space d)).map (rootTrace P x)
  | j+1 =>
    if hj : j<m then
      ((traceLaw P x j).prod ((stdGaussian (Space d)).prod (stdGaussian (Space d)))).map
        (appendHistory P ⟨j,hj⟩)
    else traceLaw P x j

/-- Full trace law on the real addressed tape. The accumulated trace,
including stored comparison rows and every earlier visited center, is
kept on the left of the adaptive law at each step. -/
theorem rayRun_law (P : Setup A K s d m) (x : Space d) (j : ℕ) :
    (baseMeasure d).map (fun ω => rayRun P x (groupedRead A s d m ω) j)=traceLaw P x j := by
  let γ := stdGaussian (Space d)
  let law := groupedDecoderTapeLaw (s*A) m d
  let R := groupedRead A s d m
  have hR : MeasurePreserving R (baseMeasure d) law := actual_grouped_decoder_law _ _ _
  induction j with
  | zero =>
    let a : BlockSlot (s*A) (none : Option (Fin m)) := ()
    let ev := fun w : StageBlock (s*A) m d none => w a
    let E := fun w : GroupedDecoderTape (s*A) m d => w none
    let eval := ev ∘ E
    have ha : Measurable ev := measurable_pi_apply a
    have hE : Measurable E := measurable_pi_apply none
    have hm : Measurable eval := ha.comp hE
    have he : law.map eval=γ := by
      have hEl : law.map E=stageLaw (s*A) m d none :=
        Measure.infinitePi_map_eval (stageLaw (s*A) m d) none
      change law.map (ev ∘ E)=γ
      rw [← Measure.map_map ha hE,hEl]
      exact Measure.infinitePi_map_eval (fun _ : BlockSlot (s*A) (none : Option (Fin m)) => γ) a
    change (baseMeasure d).map (rootTrace P x ∘ (eval ∘ R))=γ.map (rootTrace P x)
    rw [← Measure.map_map (rootTrace_measurable P x) (hm.comp hR.measurable),
      ← Measure.map_map hm hR.measurable,hR.map_eq,he]
  | succ j ih =>
    by_cases hj : j<m
    · let i : Fin m := ⟨j,hj⟩
      have hd : i.val+(m-(j+1)+1)+1=K/2 := by
        change j+(m-(j+1)+1)+1=K/2
        have := P.depth
        omega
      let state := fun v : StagePrefix (s*A) m d (stageSet m j) => rayRun P x (fillPrefix _ v) j
      have hs : Measurable state := (rayRun_measurable P x j).comp (fillPrefix_measurable _)
      let entry := fun T : Trace A s d => T j
      have hentry : Measurable entry := measurable_pi_apply _
      have hno : some i∉stageSet m j := fun h => (Nat.lt_irrefl j) ((stageSet_some j i).1 h)
      let C := fun ω : Realization d => rayRun P x (R ω) j
      have hC : Measurable C := (rayRun_measurable P x j).comp hR.measurable
      let G := fun ω : Realization d =>
        sourceDecoderPair P.prior (geometry_live P i.isLt.le) P.large P.grid P.dyadic P.cutoff
          (m-(j+1)) hd (entry (C ω)) j ω
      have hG : Measurable G := (sourceDecoderPair_measurable P.prior (geometry_live P i.isLt.le)
        P.large P.grid P.dyadic P.cutoff _ hd _).comp
          ((hentry.comp hC).prodMk measurable_id)
      have hJ := adjusted_stage_given_prefix P.prior (geometry_live P i.isLt.le) P.large P.grid P.dyadic
        P.cutoff (m-(j+1)) hd i (geometry_path _ _ _ _ _) (stageSet m j)
        hno state hs entry hentry
      change (baseMeasure d).map (fun ω =>
        ((state ∘ readPrefix (stageSet m j)) ω,
          sourceDecoderPair P.prior (geometry_live P i.isLt.le) P.large P.grid P.dyadic P.cutoff
            (m-(j+1)) hd (entry ((state ∘ readPrefix (stageSet m j)) ω)) j ω))=
          ((baseMeasure d).map (state ∘ readPrefix (stageSet m j))).prod _ at hJ
      have hstate : state ∘ readPrefix (stageSet m j)=C := rayRun_through_prefix P x j
      rw [hstate] at hJ
      change (baseMeasure d).map (fun ω => (C ω,G ω))=((baseMeasure d).map C).prod (γ.prod γ) at hJ
      have hEq : (fun ω => rayRun P x (R ω) (j+1))=appendHistory P i ∘ (fun ω => (C ω,G ω)) := by
        funext ω
        simp only [rayRun,dite_eq_left hj,Function.comp_apply]
        have he := stage_interpretation_eq P.prior (geometry_live P i.isLt.le) P.large P.grid P.dyadic
          P.cutoff (m-(j+1)) hd i (geometry_path _ _ _ _ _) (entry (C ω)) ω
        change appendHistory P i (C ω,stagePair P i (entry (C ω)) (actualStage i ω))=
          appendHistory P i (C ω,G ω)
        exact congrArg (fun z => appendHistory P i (C ω,z)) he
      rw [traceLaw,dite_eq_left hj]
      change (baseMeasure d).map (fun ω => rayRun P x (R ω) (j+1))=
        ( (traceLaw P x j).prod (γ.prod γ)).map (appendHistory P i)
      rw [hEq,← Measure.map_map (appendHistory_measurable P i) (hC.prodMk hG),hJ]
      exact congrArg (fun μ : Measure (Trace A s d) => (μ.prod (γ.prod γ)).map (appendHistory P i)) ih
    · simpa only [rayRun,traceLaw,dite_eq_right hj] using ih

theorem rayRun_after_stop (P : Setup A K s d m) (x : Space d)
    (w : GroupedDecoderTape (s*A) m d) (j : ℕ) :
    rayRun P x w (m+j)=rayRun P x w m := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.add_succ]
    simpa only [rayRun,dite_eq_right (by omega : ¬ m+j<m)] using ih

end
end ColdStartV13.VisitDecoderRayReplay

#print axioms ColdStartV13.VisitDecoderRayReplay.rayRun_law
#print axioms ColdStartV13.VisitDecoderRayReplay.rayRun_after_stop
