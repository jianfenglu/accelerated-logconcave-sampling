import ColdStartV13.VisitAllGaussianSlots
namespace ColdStartV13.VisitAllGaussianEnergy
open MeasureTheory ProbabilityTheory Finset Set
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth ColdStartV13.VisitAllGaussianSlots
open scoped ContDiff
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
def price (f:E→ℝ):ℝ:=∫ z,(f z)^2 ∂gaussian ι
def scalarEnergy (ρ:ℝ) (n:ℕ) (f:E→ℝ):ℝ:=
  ∑ w:Fin n→ι,price (scaledDerivatives ρ (List.ofFn w) f)
def fieldEnergy (ρ:ℝ) (n:ℕ) (U:ι→E→ℝ):ℝ:=
  ∑ w:Fin n→ι,∑ j,price (scaledDerivatives ρ (List.ofFn w) (U j))

private theorem proj_rep (ρ:ℝ) (U:ι→E→ℝ) (I:List ι) (f:E→ℝ) (hf:f∈projectionTerms ρ I U):
    ∃ j v,f=scaledDerivatives ρ v (U j):=by
  induction I generalizing f with
  | nil=>simp [projectionTerms] at hf
  | cons i I ih=>
    simp only [projectionTerms,List.mem_cons,List.mem_map] at hf
    rcases hf with rfl|⟨g,hg,rfl⟩
    · exact ⟨i,I,rfl⟩
    · obtain ⟨j,w,rfl⟩:=ih g hg
      exact ⟨j,i::w,rfl⟩

theorem next_energy (ρ:ℝ) (U:ι→E→ℝ) (n:ℕ):
    (∑ w:Fin n→ι,∑ j,∑ l,price (fun z=>ρ*partialD l (scaledDerivatives ρ (List.ofFn w) (U j)) z))=
      fieldEnergy ρ (n+1) U:=by
  let D:=fun (l:ι) (w:Fin n→ι) (j:ι)=>price (fun z=>ρ*partialD l (scaledDerivatives ρ (List.ofFn w) (U j)) z)
  change (∑ w,∑ j,∑ l,D l w j)=_
  calc _ = ∑ w,∑ l,∑ j,D l w j:=sum_congr rfl (fun _ _=>sum_comm)
       _ = ∑ l,∑ w,∑ j,D l w j:=sum_comm
       _ = fieldEnergy ρ (n+1) U:=by
         rw [←Fintype.sum_prod_type (fun z:ι×(Fin n→ι)=>∑ j,D z.1 z.2 j)]
         exact Fintype.sum_equiv (Fin.consEquiv (fun _:Fin (n+1)=>ι))
           (fun z:ι×(Fin n→ι)=>∑ j,D z.1 z.2 j)
           (fun w:Fin (n+1)→ι=>∑ j,price (scaledDerivatives ρ (List.ofFn w) (U j)))
           (fun z=>by simp [D,Fin.consEquiv,scaledDerivatives])

/-- The true Gaussian Sobolev divergence bound at every order, summing all
source and derivative slots before estimating. Commuting m derivatives
pays exactly m² times the preceding energy, not a power of the ambient
dimension. No abstract projection-energy inequality is assumed. -/
theorem all_order_energy {ρ:ℝ} (hρ:ρ^2≤1) (U:ι→E→ℝ)
    (hU:∀ i,ContDiff ℝ ∞ (U i)) (hG:∀ i I,GrowthTwo (scaledDerivatives ρ I (U i))) (n:ℕ):
    scalarEnergy ρ (n+1) (fun z=>ρ*divergence U z)≤
      2*(fieldEnergy ρ (n+1) U+fieldEnergy ρ ((n+1)+1) U)+
      2*ρ^4*((n+1:ℕ):ℝ)^2*fieldEnergy ρ n U:=by
  let A:=fun w:Fin (n+1)→ι=>∑ i,price (scaledDerivatives ρ (List.ofFn w) (U i))
  let B:=fun w:Fin (n+1)→ι=>∑ i,∑ j,price (fun z=>ρ*partialD j (scaledDerivatives ρ (List.ofFn w) (U i)) z)
  let C:=fun w:Fin (n+1)→ι=>((projectionTerms ρ (List.ofFn w) U).map (fun z:E→ℝ=>price z)).sum
  let K:=2*ρ^4*((n+1:ℕ):ℝ)
  have H (w:Fin (n+1)→ι):
      price (scaledDerivatives ρ (List.ofFn w) (fun z=>ρ*divergence U z))≤2*(A w+B w)+K*C w:=by
    have hh:=iterated_divergence_row_energy U hU hρ (List.ofFn w) (fun i=>hG i _) (by
      intro f hf
      obtain ⟨i,I,rfl⟩:=proj_rep ρ U (List.ofFn w) f hf
      exact (hG i I).value)
    simpa only [A,B,C,K,price,List.length_ofFn] using hh
  have HA:(∑ w,A w)=fieldEnergy ρ (n+1) U:=rfl
  have HB:(∑ w,B w)=fieldEnergy ρ ((n+1)+1) U:=next_energy _ _ _
  have HC:(∑ w,C w)=((n+1:ℕ):ℝ)*fieldEnergy ρ n U:=by
    have hh:=projection_sum ρ U n price
    rw [Finset.sum_comm (f:=fun (j:ι) (v:Fin n→ι)=>price (scaledDerivatives ρ (List.ofFn v) (U j)))] at hh
    exact hh
  calc _ ≤ ∑ w,(2*(A w+B w)+K*C w):=sum_le_sum (fun w _=>H w)
       _ = 2*((∑ w,A w)+(∑ w,B w))+K*(∑ w,C w):=by
         rw [sum_add_distrib,←mul_sum,←mul_sum,sum_add_distrib]
       _ = _:=by rw [HA,HB,HC];dsimp [K];ring
end
end ColdStartV13.VisitAllGaussianEnergy
#print axioms ColdStartV13.VisitAllGaussianEnergy.all_order_energy
