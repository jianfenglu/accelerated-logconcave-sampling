import ColdStartV13.VisitStackBoundedJetLinear
import ColdStartV13.VisitStackAnalyticFibreChart

namespace ColdStartV13.VisitStackBoundedTriangular

open Set ContinuousLinearMap
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackProgramRoutes
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackTapeIso
open ColdStartV13.VisitStackScaledExtension ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackFiniteJetEnvelope ColdStartV13.VisitStackBoundedJetLinear
open ColdStartV13.VisitStackAnalyticFibreChart
open scoped ContDiff
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Extension
variable {S X B : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem extend_bounded (e : S≃S) (C : S→X) (f : X→B≃B) (n : ℕ)
    (he : ContDiff ℝ ω e) (hi : ContDiff ℝ ω e.symm)
    (hC : ContDiff ℝ ω C) (hF : ContDiff ℝ ω (fun z : X×B=>f z.1 z.2))
    (hI : ContDiff ℝ ω (fun z : X×B=>(f z.1).symm z.2))
    (heB : Bounded e n) (hiB : Bounded e.symm n) (hCB : Bounded C n)
    (hFB : Bounded (fun z : X×B=>f z.1 z.2) n)
    (hIB : Bounded (fun z : X×B=>(f z.1).symm z.2) n) :
    Bounded (extend e C f) n ∧ Bounded (extend e C f).symm n := by
  have h1 := linear (ContinuousLinearMap.fst ℝ S B) n
  have h2 := linear (ContinuousLinearMap.snd ℝ S B) n
  have hE1 := comp e Prod.fst he contDiff_fst heB h1
  have hEI := comp e.symm Prod.fst hi contDiff_fst hiB h1
  have hc1 := comp C (e ∘ Prod.fst) hC (he.comp contDiff_fst) hCB hE1
  have hc2 := comp C Prod.fst hC contDiff_fst hCB h1
  have hI1 := pair (hC.comp (he.comp contDiff_fst)) contDiff_snd hc1 h2
  have hI2 := pair (hC.comp contDiff_fst) contDiff_snd hc2 h2
  have hL1 := comp (fun z : X×B=>f z.1 z.2) (fun z : S×B=>(C (e z.1),z.2))
    hF ((hC.comp (he.comp contDiff_fst)).prodMk contDiff_snd) hFB hI1
  have hL2 := comp (fun z : X×B=>(f z.1).symm z.2) (fun z : S×B=>(C z.1,z.2))
    hI ((hC.comp contDiff_fst).prodMk contDiff_snd) hIB hI2
  exact ⟨pair (he.comp contDiff_fst) (hF.comp ((hC.comp
      (he.comp contDiff_fst)).prodMk contDiff_snd)) hE1 hL1,
    pair (hi.comp contDiff_fst) (hI.comp ((hC.comp contDiff_fst).prodMk contDiff_snd)) hEI hL2⟩

end Extension

/-- Derivative envelopes on the exact physical primitive maps. The
position coordinate retained by each chart is the original one. -/
inductive BoundedFibres (k : ℕ) : {n : ℕ}→Program E n→Prop
  | root (r : ℝ) (f : E×E→E) (e : E→E≃E)
      (h : ∀ z : E×E,e z.1 z.2=f z)
      (he : ContDiff ℝ ω (fun z : E×E=>e z.1 z.2))
      (hi : ContDiff ℝ ω (fun z : E×E=>(e z.1).symm z.2))
      (heB : Bounded (fun z : E×E=>e z.1 z.2) k)
      (hiB : Bounded (fun z : E×E=>(e z.1).symm z.2) k) :
      BoundedFibres k (.root r f)
  | block {n : ℕ} {P : Program E n} (hP : BoundedFibres k P)
      (a b : ℝ) (f : E×(E×E)→E×E) (e : E→(E×E)≃(E×E))
      (h : ∀ z : E×(E×E),e z.1 z.2=f z)
      (he : ContDiff ℝ ω (fun z : E×(E×E)=>e z.1 z.2))
      (hi : ContDiff ℝ ω (fun z : E×(E×E)=>(e z.1).symm z.2))
      (heB : Bounded (fun z : E×(E×E)=>e z.1 z.2) k)
      (hiB : Bounded (fun z : E×(E×E)=>(e z.1).symm z.2) k) :
      BoundedFibres k (.block P a b f)

theorem center_bounded {n : ℕ} (P : Program E n) (k : ℕ) :
    Bounded (center P) k := by
  induction P with
  | root r f =>
    let L : E×E→L[ℝ]E := ContinuousLinearMap.fst ℝ E E+r • ContinuousLinearMap.snd ℝ E E
    exact (linear L k)
  | @block n P a b f ih =>
    let L : Tape E n×(E×E)→L[ℝ]Tape E n := ContinuousLinearMap.fst ℝ (Tape E n) (E×E)
    let R : Tape E n×(E×E)→L[ℝ](E×E) := ContinuousLinearMap.snd ℝ (Tape E n) (E×E)
    let A := a • (ContinuousLinearMap.fst ℝ E E).comp R
    let B := b • (ContinuousLinearMap.snd ℝ E E).comp R
    have h := comp (center P) L (center_analytic P) L.contDiff ih (linear L k)
    exact add ((center_analytic P).comp L.contDiff |>.add A.contDiff) B.contDiff
      (add ((center_analytic P).comp L.contDiff) A.contDiff h (linear A k)) (linear B k)

/-- Finite derivative bounds survive composition into the actual
triangular chart and its exact native inverse, including every
center based on earlier observed blocks. -/
theorem chart_bounded {n k : ℕ} (P : Program E n) (h : BoundedFibres k P) :
    ∃ e : Tape E n≃Tape E n,
      (∀ z,e z=chart P z) ∧ (∀ z,(splitCLM n (e z)).1=(splitCLM n z).1) ∧
      ContDiff ℝ ω e ∧ ContDiff ℝ ω e.symm ∧ Bounded e k ∧ Bounded e.symm k := by
  induction h with
  | root r f e h he hi heB hiB =>
    let T := extend (Equiv.refl E) (id : E→E) e
    have hT := extend_analytic (Equiv.refl E) (id : E→E) e contDiff_id contDiff_id contDiff_id he hi
    have h0 : Bounded (id : E→E) k := linear (ContinuousLinearMap.id ℝ E) k
    have hTB := extend_bounded (Equiv.refl E) id e k contDiff_id contDiff_id contDiff_id he hi h0 h0 h0 heB hiB
    refine ⟨T,?_,fun _=>rfl,hT.1,hT.2,hTB.1,hTB.2⟩
    intro z
    exact Prod.ext rfl (h z)
  | @block n P hP a b f e h he hi heB hiB ih =>
    obtain ⟨C,hC,hp,hs,hiC,hbC,hbiC⟩ := ih
    let T := extend C (center P) e
    have hT := extend_analytic C (center P) e hs hiC (center_analytic P) he hi
    have hTB := extend_bounded C (center P) e k hs hiC (center_analytic P) he hi hbC hbiC
      (center_bounded P k) heB hiB
    refine ⟨T,?_,?_,hT.1,hT.2,hTB.1,hTB.2⟩
    · intro z
      let y : Tape E n×(E×E) := z
      change (C y.1,e (center P (C y.1)) y.2)=
        (chart P y.1,f (center P (chart P y.1),y.2))
      rw [hC]
      exact Prod.ext rfl (h (center P (chart P y.1),y.2))
    · intro z
      change (splitCLM n (C z.1)).1=(splitCLM n z.1).1
      exact hp z.1

/-- The bounded derivatives hold in the original native product of
position and observed rows, preserving the exact coordinate projection. -/
theorem native_bounded {n k : ℕ} (P : Program E n) (h : BoundedFibres k P) :
    ∃ e : (E×Array E n)≃(E×Array E n),
      (∀ z,(e z).1=z.1) ∧ (∀ z,(e z).2=observedArray P z) ∧
      ContDiff ℝ ω e ∧ ContDiff ℝ ω e.symm ∧ Bounded e k ∧ Bounded e.symm k := by
  obtain ⟨C,hC,hp,hF,hI,hFB,hIB⟩ := chart_bounded P h
  let T := tapeIso (E:=E) n
  let e := T.toEquiv.trans (C.trans T.symm.toEquiv)
  have hT := linear T.toContinuousLinearMap k
  have hS := linear T.symm.toContinuousLinearMap k
  refine ⟨e,?_,?_,?_,?_,?_,?_⟩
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
  · exact comp T.symm _ T.symm.contDiff (hF.comp T.contDiff) hS
      (comp C T hF T.contDiff hFB hT)
  · exact comp T.symm _ T.symm.contDiff (hI.comp T.contDiff) hS
      (comp C.symm T hI T.contDiff hIB hT)

#print axioms chart_bounded
#print axioms native_bounded
end
end ColdStartV13.VisitStackBoundedTriangular
