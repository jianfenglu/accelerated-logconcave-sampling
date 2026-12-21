import ColdStartV13.VisitTerminalAllLayers

namespace ColdStartV13.VisitStackAuxiliaryLayerDerivative
open ContinuousLinearMap
open ColdStartV13.VisitTerminalAllLayers
noncomputable section
set_option maxHeartbeats 850000
variable {I S B Z : Type*} [Fintype I] [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "V" => Bank S I B

def pick (i : I) : V→L[ℝ]B :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ S (I→B))

def previous (lvl : I→ℕ) (k : ℕ) : V→L[ℝ]V :=
  (ContinuousLinearMap.fst ℝ S (I→B)).prod
    (ContinuousLinearMap.pi fun i=>if lvl i<k then pick i else 0)

omit [Fintype I] in
theorem previous_apply (lvl : I→ℕ) (k : ℕ) (x : V) :
    previous lvl k x=earlier lvl k x := by
  apply Prod.ext
  · rfl
  · funext i
    by_cases h : lvl i<k <;> simp [previous,earlier,pick,h]

omit [Fintype I] in
theorem previous_idem (lvl : I→ℕ) (k : ℕ) :
    (previous (S:=S) (B:=B) lvl k).comp (previous lvl k)=previous lvl k := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.comp_apply,previous_apply]
  apply Prod.ext
  · rfl
  · funext i
    by_cases h : lvl i<k <;> simp [earlier,h]

/-- Differentiating a simultaneous layer reads its center tangent
only from the unchanged earlier coordinates. Its own coordinate
derivative is the physical fibre derivative at the same raw center. -/
theorem actual (lvl : I→ℕ) (c : I→V→Z) (f : I→Z→B→B) (k : ℕ)
    (hc : ∀i,ContDiff ℝ 3 (c i))
    (hf : ∀i,ContDiff ℝ 3 (Function.uncurry (f i))) (x v : V) :
    let z := earlier lvl k x
    let P := previous lvl k
    let J := fderiv ℝ (setLayer lvl c f k) x
    J v=(v.1,fun i=>if lvl i=k then
      fderiv ℝ (f i (c i z)) (x.2 i) (v.2 i)+
      fderiv ℝ (fun w=>f i w (x.2 i)) (c i z) (fderiv ℝ (c i) z (P v))
      else v.2 i) := by
  intro z P J
  let H (i : I) := fderiv ℝ (Function.uncurry (f i)) (c i z,x.2 i)
  have hPrev : HasFDerivAt (earlier lvl k) P x := by
    have e : earlier (S:=S) (B:=B) lvl k=previous lvl k :=
      funext (fun y=>(previous_apply lvl k y).symm)
    rw [e]
    exact (previous lvl k : V→L[ℝ]V).hasFDerivAt
  have h := fun i=>
    ((hf i).differentiable (by decide) (c i z,x.2 i)).hasFDerivAt
  have hC (i : I) : HasFDerivAt (fun w=>c i (earlier lvl k w))
      ((fderiv ℝ (c i) z).comp P) x :=
    ((hc i).differentiable (by decide) z).hasFDerivAt.comp x hPrev
  let N (i : I) : V→L[ℝ]B := (H i).comp (((fderiv ℝ (c i) z).comp P).prod (pick i))
  have hRow (i : I) : HasFDerivAt (fun w : V => (setLayer lvl c f k w).2 i)
      (if lvl i=k then N i else pick i) x := by
    let Pᵢ : V→L[ℝ]B := pick i
    have hPick : HasFDerivAt (fun w : V=>w.2 i) Pᵢ x := Pᵢ.hasFDerivAt
    by_cases hi : lvl i=k
    · simp only [setLayer,hi,ite_true]
      change HasFDerivAt (Function.uncurry (f i) ∘ (fun w : V=>(c i (earlier lvl k w),w.2 i))) (N i) x
      exact (h i).comp x ((hC i).prodMk hPick)
    · simpa only [setLayer,hi,ite_false] using hPick
  have hD : HasFDerivAt (setLayer lvl c f k) ((ContinuousLinearMap.fst ℝ S (I→B)).prod
      (ContinuousLinearMap.pi fun i=>if lvl i=k then N i else pick i)) x :=
    (hasFDerivAt_fst (p:=x)).prodMk (hasFDerivAt_pi.mpr hRow)
  rw [show J=_ from hD.fderiv]
  apply Prod.ext
  · rfl
  · funext i
    change (if lvl i=k then N i else pick i) v=_
    by_cases hi : lvl i=k
    · simp only [hi,ite_true]
      let p := fderiv ℝ (c i) z (P v)
      have hB : HasFDerivAt (f i (c i z))
          ((H i).comp (ContinuousLinearMap.inr ℝ Z B)) (x.2 i) := by
        exact (h i).comp (x.2 i) ((hasFDerivAt_const (x:=x.2 i) (c i z)).prodMk (hasFDerivAt_id (x.2 i)))
      have hZ : HasFDerivAt (fun w=>f i w (x.2 i))
          ((H i).comp (ContinuousLinearMap.inl ℝ Z B)) (c i z) := by
        have hPair : HasFDerivAt (fun w : Z=>(w,x.2 i))
            ((ContinuousLinearMap.id ℝ Z).prod (0 : Z→L[ℝ]B)) (c i z) :=
          (hasFDerivAt_id (𝕜:=ℝ) (c i z)).prodMk (hasFDerivAt_const (x:=c i z) (x.2 i))
        exact (h i).comp (c i z) hPair
      rw [hB.fderiv,hZ.fderiv]
      change H i (p,v.2 i)=H i (0,v.2 i)+H i (p,0)
      rw [←map_add]
      simp
    · simpa only [hi,ite_false] using (show (pick i : V→L[ℝ]B) v=v.2 i from rfl)
end
end ColdStartV13.VisitStackAuxiliaryLayerDerivative
#print axioms ColdStartV13.VisitStackAuxiliaryLayerDerivative.actual
