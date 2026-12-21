import ColdStartV13.VisitStackSameFibre
import ColdStartV13.VisitStackProgramRegularity

namespace ColdStartV13.VisitStackAnalyticFibreChart
open ContinuousLinearMap
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackProgramRoutes
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackTapeIso
open ColdStartV13.VisitStackScaledExtension ColdStartV13.VisitStackProgramRegularity
open scoped ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Each primitive in the actual native program carries its own
physical invertibility, forward and backward analytic. -/
inductive AnalyticFibres : {n : ℕ}→Program E n→Prop
  | root (r : ℝ) (f : E×E→E) (e : E→E≃E)
      (h : ∀ z : E×E,e z.1 z.2=f z)
      (he : ContDiff ℝ ω (fun z : E×E=>e z.1 z.2))
      (hi : ContDiff ℝ ω (fun z : E×E=>(e z.1).symm z.2)) :
      AnalyticFibres (.root r f)
  | block {n : ℕ} {P : Program E n} (hP : AnalyticFibres P)
      (a b : ℝ) (f : E×(E×E)→E×E) (e : E→(E×E)≃(E×E))
      (h : ∀ z : E×(E×E),e z.1 z.2=f z)
      (he : ContDiff ℝ ω (fun z : E×(E×E)=>e z.1 z.2))
      (hi : ContDiff ℝ ω (fun z : E×(E×E)=>(e z.1).symm z.2)) :
      AnalyticFibres (.block P a b f)

section Extension
variable {S X B : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem extend_analytic (e : S≃S) (C : S→X) (f : X→B≃B)
    (he : ContDiff ℝ ω e) (hi : ContDiff ℝ ω e.symm)
    (hC : ContDiff ℝ ω C) (hF : ContDiff ℝ ω (fun z : X×B => f z.1 z.2))
    (hI : ContDiff ℝ ω (fun z : X×B => (f z.1).symm z.2)) :
    ContDiff ℝ ω (extend e C f) ∧ ContDiff ℝ ω (extend e C f).symm := by
  have hf := he.comp (contDiff_fst (E:=S) (F:=B))
  exact ⟨hf.prodMk (hF.comp ((hC.comp hf).prodMk contDiff_snd)),
    (hi.comp contDiff_fst).prodMk (hI.comp ((hC.comp contDiff_fst).prodMk contDiff_snd))⟩
end Extension

theorem center_analytic {n : ℕ} (P : Program E n) :
    ContDiff ℝ ω (center P) := by
  induction P with
  | root r f =>
    change ContDiff ℝ ω (fun z : E×E=>z.1+r • z.2)
    exact contDiff_fst.add (contDiff_snd.const_smul _)
  | block P a b f ih =>
    change ContDiff ℝ ω (nextCenter (center P) a b)
    exact ((ih.comp contDiff_fst).add ((contDiff_fst.comp contDiff_snd).const_smul _)).add
      ((contDiff_snd.comp contDiff_snd).const_smul _)

theorem chart_analytic {n : ℕ} (P : Program E n) (h : AnalyticFibres P) :
    ∃ e : Tape E n ≃ Tape E n,
      (∀ z,e z=chart P z) ∧ (∀ z,(splitCLM n (e z)).1=(splitCLM n z).1) ∧
      ContDiff ℝ ω e ∧ ContDiff ℝ ω e.symm := by
  induction h with
  | root r f e h he hi =>
    let T := extend (Equiv.refl E) (id : E→E) e
    have hT := extend_analytic (Equiv.refl E) (id : E→E) e contDiff_id contDiff_id contDiff_id he hi
    refine ⟨T,?_,fun _=>rfl,hT.1,hT.2⟩
    intro z
    exact Prod.ext rfl (h z)
  | @block n P hP a b f e h he hi ih =>
    obtain ⟨C,hC,hp,hs,hiC⟩ := ih
    let T := extend C (center P) e
    have hT := extend_analytic C (center P) e hs hiC (center_analytic P) he hi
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
theorem native_analytic {n : ℕ} (P : Program E n) (h : AnalyticFibres P) :
    ∃ e : (E×Array E n)≃(E×Array E n),
      (∀ z,(e z).1=z.1) ∧ (∀ z,(e z).2=observedArray P z) ∧
      ContDiff ℝ ω e ∧ ContDiff ℝ ω e.symm := by
  obtain ⟨C,hC,hp,hF,hI⟩ := chart_analytic P h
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

/-- Any existing exact native chart agrees everywhere with the
analytic construction, so upgrading smoothness never swaps the
physical map or the observed coordinate convention. -/
theorem same_native_analytic {n : ℕ} (P : Program E n) (h : AnalyticFibres P)
    (e : (E×Array E n)≃(E×Array E n)) (hp : ∀ z,(e z).1=z.1)
    (ho : ∀ z,(e z).2=observedArray P z) :
    ContDiff ℝ ω e ∧ ContDiff ℝ ω e.symm := by
  obtain ⟨f,hp',ho',hF,hI⟩ := native_analytic P h
  have he : e=f := by
    apply Equiv.ext
    intro z
    exact Prod.ext ((hp z).trans (hp' z).symm) ((ho z).trans (ho' z).symm)
  rw [he]
  exact ⟨hF,hI⟩

#print axioms same_native_analytic
#print axioms native_analytic
end
end ColdStartV13.VisitStackAnalyticFibreChart
