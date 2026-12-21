import ColdStartV13.GaussianSobolevGrowth
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Fin
namespace ColdStartV13.VisitAllGaussianSlots
open MeasureTheory ProbabilityTheory Finset Set
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
private def D₁ (ρ:ℝ) (j:ι) (f:E→ℝ):E→ℝ:=fun z=>ρ*partialD j f z
private theorem D_zero (ρ:ℝ) (i:ι):D₁ ρ i (0:E→ℝ)=0:=by
  funext x;change ρ*fderiv ℝ (fun _:E=>(0:ℝ)) x (basisDir i)=0;simp
/-- A Gaussian derivative hitting the adjoint coordinate removes
exactly that slot; this equality keeps the remaining order intact. -/
theorem projection_insert (ρ:ℝ) (U:ι→E→ℝ) {n:ℕ} (k:Fin (n+1)) (j:ι) (w:Fin n→ι):
    (projectionTerms ρ (List.ofFn (k.insertNth j w)) U).getD k.val 0=
      scaledDerivatives ρ (List.ofFn w) (U j):=by
  induction n with
  | zero=>
    have hk:k=0:=Fin.ext (by omega)
    subst k
    rw [Fin.insertNth_zero',List.ofFn_cons]
    rfl
  | succ n ih =>
    cases k using Fin.cases with
    | zero=>
      rw [Fin.insertNth_zero',List.ofFn_cons]
      rfl
    | succ k=>
      obtain ⟨a,v,rfl⟩:=Fin.exists_cons w
      rw [Fin.insertNth_succ_cons,List.ofFn_cons,List.ofFn_cons]
      simp only [projectionTerms,Fin.val_succ,List.getD_cons_succ]
      let ps:=projectionTerms ρ (List.ofFn (k.insertNth j v)) U
      show (ps.map (D₁ ρ a)).getD k.val 0=D₁ ρ a (scaledDerivatives ρ (List.ofFn v) (U j))
      rw [←D_zero ρ a,List.getD_map];change D₁ ρ a ((projectionTerms ρ (List.ofFn (k.insertNth j v)) U).getD k.val 0)=_;rw [ih k v]

/-- Sum the entire family of projected coordinates before pricing it.
No dimension is paid for deleting a slot; there are m choices and
the resulting energy is exactly m times the energy of order m-1. -/
theorem projection_sum (ρ:ℝ) (U:ι→E→ℝ) (n:ℕ) (B:(E→ℝ)→ℝ):
    (∑ w:Fin (n+1)→ι,((projectionTerms ρ (List.ofFn w) U).map B).sum)=
    ((n+1:ℕ):ℝ)*(∑ j:ι,∑ v:Fin n→ι,B (scaledDerivatives ρ (List.ofFn v) (U j))):=by
  classical
  have H (w:Fin (n+1)→ι) :
      projectionTerms ρ (List.ofFn w) U=List.ofFn (fun k:Fin (n+1)=>
        scaledDerivatives ρ (List.ofFn (k.removeNth w)) (U (w k))):=by
    apply List.ext_getElem
    · simp [projectionTerms_length]
    · intro i hi hj
      have hl:i<n+1:=by simpa only [projectionTerms_length,List.length_ofFn] using hi
      let k:Fin (n+1):=⟨i,hl⟩
      have HH:=projection_insert ρ U k (w k) (k.removeNth w)
      rw [Fin.insertNth_self_removeNth] at HH
      rw [List.getD_eq_getElem _ _ hi] at HH
      simpa only [List.getElem_ofFn] using HH
  simp_rw [H,List.map_ofFn,List.sum_ofFn]
  rw [Finset.sum_comm]
  have rate (k:Fin (n+1)) :
      (∑ w:Fin (n+1)→ι,B (scaledDerivatives ρ (List.ofFn (k.removeNth w)) (U (w k))))=
      ∑ j:ι,∑ v:Fin n→ι,B (scaledDerivatives ρ (List.ofFn v) (U j)):=by
    let e:=Fin.insertNthEquiv (fun _:Fin (n+1)=>ι) k
    rw [←Fintype.sum_equiv e (fun z:ι×(Fin n→ι)=>B (scaledDerivatives ρ (List.ofFn z.2) (U z.1))) (fun w=>B (scaledDerivatives ρ (List.ofFn (k.removeNth w)) (U (w k)))) (by
      intro z;change B _ = B (scaledDerivatives ρ (List.ofFn (k.removeNth ((k.insertNth (α:=fun _:Fin (n+1)=>ι) z.1 z.2)))) (U (((k.insertNth (α:=fun _:Fin (n+1)=>ι) z.1 z.2)) k)));simp)]
    exact Fintype.sum_prod_type _
  change (∑ k:Fin (n+1),∑ w:Fin (n+1)→ι,B (scaledDerivatives ρ (List.ofFn (k.removeNth w)) (U (w k))))=_
  simp_rw [rate]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end
end ColdStartV13.VisitAllGaussianSlots
#print axioms ColdStartV13.VisitAllGaussianSlots.projection_sum
