import ColdStartV13.VisitTraceExtension
import ColdStartV13.VisitStackActualLocalPrice

namespace ColdStartV13.VisitStackPriceCalculus
open ColdStartV13.VisitFreshRootHigher ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitTraceExtension
open scoped NNReal
noncomputable section

variable {S T X B : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup B] [NormedSpace ℝ B]

def Priced (f : S → T) := ∃ L M : NNReal, Price f L M

namespace Priced
theorem linear (A : S →L[ℝ] T) : Priced A :=
  ⟨‖A‖₊,0,Price.linear A (by rfl)⟩

theorem comp {f : T → X} {g : S → T} (hf : Priced f) (hg : Priced g) : Priced (f ∘ g) := by
  obtain ⟨_,_,hf⟩ := hf
  obtain ⟨_,_,hg⟩ := hg
  exact ⟨_,_,hf.comp hg⟩

theorem add {f g : S → T} (hf : Priced f) (hg : Priced g) : Priced (f+g) := by
  obtain ⟨_,_,hf⟩ := hf
  obtain ⟨_,_,hg⟩ := hg
  exact ⟨_,_,hf.add hg⟩

theorem sub {f g : S → T} (hf : Priced f) (hg : Priced g) : Priced (f-g) := by
  obtain ⟨_,_,hf⟩ := hf
  obtain ⟨_,_,hg⟩ := hg
  exact ⟨_,_,hf.sub hg⟩

theorem pair {f : S → T} {g : S → X} (hf : Priced f) (hg : Priced g) :
    Priced (fun s => (f s,g s)) := by
  have h := (((linear (ContinuousLinearMap.inl ℝ T X)).comp hf).add
    ((linear (ContinuousLinearMap.inr ℝ T X)).comp hg))
  refine Eq.mp ?_ h
  congr 1
  funext s
  simp

theorem of_bound {f : S → T} (h : ContDiff ℝ 2 f) {L M : NNReal}
    (hL : LipschitzWith L f) (hM : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ (M:ℝ)) :
    Priced f := by
  refine ⟨L,M,⟨h.differentiable (by norm_num),hL,?_⟩⟩
  apply lipschitzWith_of_nnnorm_fderiv_le (h.fderiv_right (m:=1) (by norm_num)).differentiable_one
  exact fun x => NNReal.coe_le_coe.mp (hM x)

theorem bound {f : S → T} (hf : Priced f) (h : ContDiff ℝ 2 f) :
    ∃ M : NNReal, ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ (M:ℝ) := by
  obtain ⟨_,M,hP⟩ := hf
  refine ⟨M,fun x => ?_⟩
  exact ((h.fderiv_right (m:=1) (by norm_num)).differentiable_one x).hasFDerivAt.le_of_lipschitz hP.dlip

end Priced

theorem extend_priced (e : S ≃ S) (C : S → X) (f : X → B ≃ B)
    (he : Priced e) (hi : Priced e.symm) (hC : Priced C)
    (hF : Priced (fun z : X×B => f z.1 z.2))
    (hI : Priced (fun z : X×B => (f z.1).symm z.2)) :
    Priced (extend e C f) ∧ Priced (extend e C f).symm := by
  have hfst := Priced.linear (ContinuousLinearMap.fst ℝ S B)
  have hsnd := Priced.linear (ContinuousLinearMap.snd ℝ S B)
  have hp := he.comp hfst
  exact ⟨hp.pair (hF.comp ((hC.comp hp).pair hsnd)),
    (hi.comp hfst).pair (hI.comp ((hC.comp hfst).pair hsnd))⟩

theorem next_center_priced (C : S→X) (a b : ℝ) (hC : Priced C) :
    Priced (nextCenter C a b) := by
  let P := ContinuousLinearMap.fst ℝ S (X×X)
  let Q := ContinuousLinearMap.snd ℝ S (X×X)
  let A := a • (ContinuousLinearMap.fst ℝ X X).comp Q
  let B := b • (ContinuousLinearMap.snd ℝ X X).comp Q
  exact ((hC.comp (Priced.linear P)).add (Priced.linear A)).add (Priced.linear B)

theorem parallel_priced (P : S →L[ℝ] T) (I : T →L[ℝ] S)
    (h : P.comp I = ContinuousLinearMap.id ℝ T) (e : T ≃ T)
    (he : Priced e) (hi : Priced e.symm) :
    Priced (parallelChart P I h e) ∧ Priced (parallelChart P I h e).symm := by
  have hP := Priced.linear P
  have hI := Priced.linear I
  have hId := Priced.linear (ContinuousLinearMap.id ℝ S)
  exact ⟨hId.add (hI.comp ((he.comp hP).sub hP)),hId.add (hI.comp ((hi.comp hP).sub hP))⟩

#print axioms Priced.of_bound
#print axioms extend_priced
#print axioms parallel_priced
end
end ColdStartV13.VisitStackPriceCalculus
