import ColdStartV13.VisitStackPriceCalculus

namespace ColdStartV13.VisitStackThirdCalculus
open ColdStartV13.VisitStackPriceCalculus ColdStartV13.VisitFreshRootHigher
open ColdStartV13.VisitFreshThirdCalculus
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitTraceExtension
open scoped NNReal
noncomputable section

variable {S T U X B : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

private local instance {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
private local instance {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) := ContinuousLinearMap.toNormedSpace

structure PricedThird (f : S→T) : Prop where
  smooth : ContDiff ℝ 3 f
  price : Priced f
  bound : ∃ k : NNReal, ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ (k:ℝ)

namespace PricedThird

theorem linear (F : S →L[ℝ] T) : PricedThird F := by
  refine ⟨F.contDiff,Priced.linear F,0,fun x => ?_⟩
  simp [third_linear_zero]

theorem comp {f : T→U} {g : S→T} (hf : PricedThird f) (hg : PricedThird g) :
    PricedThird (f ∘ g) := by
  obtain ⟨Lf,Mf,hF⟩ := hf.price
  obtain ⟨Lg,Mg,hG⟩ := hg.price
  obtain ⟨Nf,hNf⟩ := hf.bound
  obtain ⟨Ng,hNg⟩ := hg.bound
  refine ⟨hf.smooth.comp hg.smooth,hf.price.comp hg.price,
    Lf*Ng+3*Mf*Lg*Mg+Nf*Lg^3,fun x => ?_⟩
  have h := third_chain_bound hf.smooth hg.smooth x
  dsimp only at h
  simp_rw [third_norm,second_norm] at h
  have hF' : ‖fderiv ℝ f (g x)‖ ≤ (Lf:ℝ) := (hF.diff _).hasFDerivAt.le_of_lipschitz hF.lip
  have hG' : ‖fderiv ℝ g x‖ ≤ (Lg:ℝ) := (hG.diff _).hasFDerivAt.le_of_lipschitz hG.lip
  have hF₂ : ‖iteratedFDeriv ℝ 2 f (g x)‖ ≤ (Mf:ℝ) := by
    rw [← second_norm]
    exact ((hf.smooth.fderiv_right (m:=1) (by norm_num)).differentiable_one _).hasFDerivAt.le_of_lipschitz hF.dlip
  have hG₂ : ‖iteratedFDeriv ℝ 2 g x‖ ≤ (Mg:ℝ) := by
    rw [← second_norm]
    exact ((hg.smooth.fderiv_right (m:=1) (by norm_num)).differentiable_one _).hasFDerivAt.le_of_lipschitz hG.dlip
  refine h.trans ?_
  push_cast
  gcongr <;> first | exact hF' | exact hG' | exact hF₂ | exact hG₂ | exact hNg x | exact hNf _

theorem add {f g : S→T} (hf : PricedThird f) (hg : PricedThird g) :
    PricedThird (f+g) := by
  obtain ⟨k,hk⟩ := hf.bound
  obtain ⟨l,hl⟩ := hg.bound
  refine ⟨hf.smooth.add hg.smooth,hf.price.add hg.price,k+l,fun x => ?_⟩
  rw [iteratedFDeriv_add_apply hf.smooth.contDiffAt hg.smooth.contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (hk x) (hl x))

theorem pair {f : S→T} {g : S→X} (hf : PricedThird f) (hg : PricedThird g) :
    PricedThird (fun s => (f s,g s)) := by
  have h := (((linear (ContinuousLinearMap.inl ℝ T X)).comp hf).add
    ((linear (ContinuousLinearMap.inr ℝ T X)).comp hg))
  refine Eq.mp ?_ h
  congr 1
  funext s
  simp

end PricedThird

theorem extend_priced_third (e : S ≃ S) (C : S → X) (f : X → B ≃ B)
    (he : PricedThird e) (hC : PricedThird C)
    (hF : PricedThird (fun z : X×B => f z.1 z.2)) :
    PricedThird (extend e C f) := by
  have hfst := PricedThird.linear (ContinuousLinearMap.fst ℝ S B)
  have hsnd := PricedThird.linear (ContinuousLinearMap.snd ℝ S B)
  have hp := he.comp hfst
  exact hp.pair (hF.comp ((hC.comp hp).pair hsnd))

theorem next_center_priced_third (C : S→X) (a b : ℝ) (hC : PricedThird C) :
    PricedThird (nextCenter C a b) := by
  let P := ContinuousLinearMap.fst ℝ S (X×X)
  let Q := ContinuousLinearMap.snd ℝ S (X×X)
  let A := a • (ContinuousLinearMap.fst ℝ X X).comp Q
  let B := b • (ContinuousLinearMap.snd ℝ X X).comp Q
  exact ((hC.comp (PricedThird.linear P)).add (PricedThird.linear A)).add (PricedThird.linear B)

theorem parallel_priced_third (P : S →L[ℝ] T) (I : T →L[ℝ] S)
    (h : P.comp I = ContinuousLinearMap.id ℝ T) (e : T ≃ T)
    (he : PricedThird e) : PricedThird (parallelChart P I h e) := by
  have hP := PricedThird.linear P
  have hI := PricedThird.linear I
  have hId := PricedThird.linear (ContinuousLinearMap.id ℝ S)
  have hN := PricedThird.linear (-P)
  have hA := hId.add (hI.comp ((he.comp hP).add hN))
  convert hA using 1
  funext x
  change x+I (e (P x)-P x)=x+I (e (P x)+(-P) x)
  simp [sub_eq_add_neg]

#print axioms PricedThird.comp
#print axioms extend_priced_third
#print axioms parallel_priced_third
end
end ColdStartV13.VisitStackThirdCalculus
