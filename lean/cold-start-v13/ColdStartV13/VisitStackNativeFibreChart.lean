import ColdStartV13.VisitStackTapeIso
import ColdStartV13.VisitStackProgramRegularity

namespace ColdStartV13.VisitStackNativeFibreChart
open ContinuousLinearMap
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackProgramRoutes
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackTapeIso
open ColdStartV13.VisitStackScaledExtension ColdStartV13.VisitStackProgramRegularity
open scoped ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Each primitive in the actual native program carries its own
physical invertibility, forward and backward C³. -/
inductive KnownFibres : {n : ℕ}→Program E n→Prop
  | root (r : ℝ) (f : E×E→E) (e : E→E≃E)
      (h : ∀ z : E×E,e z.1 z.2=f z)
      (he : ContDiff ℝ 3 (fun z : E×E=>e z.1 z.2))
      (hi : ContDiff ℝ 3 (fun z : E×E=>(e z.1).symm z.2)) :
      KnownFibres (.root r f)
  | block {n : ℕ} {P : Program E n} (hP : KnownFibres P)
      (a b : ℝ) (f : E×(E×E)→E×E) (e : E→(E×E)≃(E×E))
      (h : ∀ z : E×(E×E),e z.1 z.2=f z)
      (he : ContDiff ℝ 3 (fun z : E×(E×E)=>e z.1 z.2))
      (hi : ContDiff ℝ 3 (fun z : E×(E×E)=>(e z.1).symm z.2)) :
      KnownFibres (.block P a b f)

theorem center_smooth {n : ℕ} (P : Program E n) :
    ContDiff ℝ 3 (center P) := by
  induction P with
  | root r f =>
    change ContDiff ℝ 3 (fun z : E×E=>z.1+r • z.2)
    exact contDiff_fst.add (contDiff_snd.const_smul _)
  | block P a b f ih => exact nextCenter_jets _ _ _ ih

theorem chart_equiv {n : ℕ} (P : Program E n) (h : KnownFibres P) :
    ∃ e : Tape E n ≃ Tape E n,
      (∀ z,e z=chart P z) ∧ (∀ z,(splitCLM n (e z)).1=(splitCLM n z).1) ∧
      ContDiff ℝ 3 e ∧ ContDiff ℝ 3 e.symm := by
  induction h with
  | root r f e h he hi =>
    let T := extend (Equiv.refl E) (id : E→E) e
    have hT := extend_jets (Equiv.refl E) (id : E→E) e contDiff_id contDiff_id contDiff_id he hi
    refine ⟨T,?_,fun _=>rfl,hT.1,hT.2⟩
    intro z
    exact Prod.ext rfl (h z)
  | @block n P hP a b f e h he hi ih =>
    obtain ⟨C,hC,hp,hs,hiC⟩ := ih
    let T := extend C (center P) e
    have hT := tape_extend_jets C (center P) e hs hiC (center_smooth P) he hi
    refine ⟨T,?_,?_,hT.1,hT.2⟩
    · intro z
      let y : Tape E n×(E×E) := z
      change (C y.1,e (center P (C y.1)) y.2)=
        (chart P y.1,f (center P (chart P y.1),y.2))
      rw [hC]
      exact Prod.ext rfl (h (center P (chart P y.1),y.2))
    · intro z
      change (splitCLM n (C z.1)).1=(splitCLM n z.1).1
      exact hp z.1

/-- Same physical chart in the native (X,A) coordinates used
by the manuscript's fixed-observation derivative. It agrees with
the true chart throughout the input space, not just almost surely. -/
theorem native_equiv {n : ℕ} (P : Program E n) (h : KnownFibres P) :
    ∃ e : (E×Array E n)≃(E×Array E n),
      (∀ z,(e z).1=z.1) ∧ (∀ z,(e z).2=observedArray P z) ∧
      ContDiff ℝ 3 e ∧ ContDiff ℝ 3 e.symm := by
  obtain ⟨C,hC,hp,hF,hI⟩ := chart_equiv P h
  let T := tapeIso (E:=E) n
  let e := T.toEquiv.trans (C.trans T.symm.toEquiv)
  refine ⟨e,?_,?_,?_,?_⟩
  · intro z
    change (splitCLM n (C (packCLM n z))).1=z.1
    rcases z with ⟨x,a⟩
    rw [hp,packCLM_apply,split_pack]
  · intro z
    change (splitCLM n (C (packCLM n z))).2=observedArray P z
    rw [split_second,hC]
    change unpack (chart P (packCLM n (z.1,z.2)))=unpack (chart P (pack z.1 z.2))
    rw [packCLM_apply]
  · exact T.symm.contDiff.comp (hF.comp T.contDiff)
  · exact T.symm.contDiff.comp (hI.comp T.contDiff)

#print axioms native_equiv
end
end ColdStartV13.VisitStackNativeFibreChart
