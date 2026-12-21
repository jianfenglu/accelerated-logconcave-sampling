import ColdStartV13.VisitGaussianCarriedDivergence
namespace ColdStartV13.VisitGaussianSplitRule
open MeasureTheory Finset Set
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth ColdStartV13.VisitAllGaussianEnergy
open ColdStartV13.VisitGaussianLeibniz ColdStartV13.VisitGaussianCutAction ColdStartV13.VisitGaussianMultiplier
open ColdStartV13.VisitGaussianCarriedDivergence
open private ColdStartV13.GaussianSobolevGrowth.partial_smooth from ColdStartV13.GaussianSobolevGrowth
open scoped ContDiff
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι] {α β:Type} [Fintype α] [Fintype β]
local notation "E"=>V ι

def gradField (ρ:ℝ) (V:α→E→ℝ) (p:α×ι) (z:E):ℝ:=ρ*partialD p.2 (V p.1) z
def divKernel (ρ:ℝ) (T:α→β→ι→E→ℝ) (i:α) (j:β) (z:E):ℝ:=ρ*divergence (T i j) z
def out (T:α→β→ι→E→ℝ) (i:α) (p:β×ι):E→ℝ:=T i p.1 p.2
def inn (T:α→β→ι→E→ℝ) (p:α×ι) (j:β):E→ℝ:=T p.1 j p.2

private theorem sum_div (U:α→ι→E→ℝ) (hU:∀ i k,ContDiff ℝ ∞ (U i k)) (z:E):
    (∑ i,divergence (U i) z)=divergence (fun k x=>∑ i,U i k x) z:=by
  simp only [divergence,adjoint]
  rw [sum_comm]
  apply sum_congr rfl;intro k _
  rw [sum_sub_distrib,←mul_sum]
  congr 1
  change _=fderiv ℝ (fun x=>∑ i,U i k x) z (basisDir k)
  rw [fderiv_fun_sum (u:=univ) (fun i _=>(hU i k).differentiable (by simp) z),_root_.sum_apply];rfl

omit [Fintype β] in
/-- The Gaussian contraction index changes sides when a true (random)
test is multiplied into a divergence. α and β are arbitrary bundles of all
other free Gaussian and non-Gaussian indices. -/
theorem tested_div (ρ:ℝ) (T:α→β→ι→E→ℝ) (V:α→E→ℝ) (hT:∀ i j k,ContDiff ℝ ∞ (T i j k))
    (hV:∀ i,ContDiff ℝ ∞ (V i)) (j:β):
    act (divKernel ρ T) V j=fun z=>divField ρ (act (out T) V) j z+act (inn T) (gradField ρ V) j z:=by
  funext z
  change (∑ i,(ρ*divergence (T i j) z)*V i z)=ρ*divergence (fun k x=>∑ i,T i j k x*V i x) z+
    ∑ d:α×ι,T d.1 j d.2 z*(ρ*partialD d.2 (V d.1) z)
  simp_rw [mul_assoc,divergence_mul_test (hU:=fun i=>(hT _ _ i).differentiable (by simp) z) (hf:=(hV _).differentiable (by simp) z),mul_add]
  rw [sum_add_distrib,←mul_sum,Fintype.sum_prod_type]
  congr 1
  · rw [sum_div _ (fun i k=>(hT i j k).mul (hV i))]
  · apply sum_congr rfl;intro i _;rw [mul_sum];apply sum_congr rfl;intro k _;ring

private theorem append_sd (ρ:ℝ) (I J:List ι) (V:E→ℝ):
    scaledDerivatives ρ (I++J) V=scaledDerivatives ρ I (scaledDerivatives ρ J V):=by
  induction I with
  | nil=>rfl
  | cons i I ih=>simp only [List.cons_append,scaledDerivatives,ih]

/-- Taking a gradient costs one derivative with no carried-dimension
loss, even when the new derivative slot must be moved to the input. -/
theorem grad_energy (ρ:ℝ) (V:α→E→ℝ) (n:ℕ):
    familyEnergy ρ n (gradField ρ V)=familyEnergy ρ (n+1) V:=by
  let A:=fun (v:Fin n→ι) (k:ι) (i:α)=>price (scaledDerivatives ρ (List.ofFn v) (gradField ρ V (i,k)))
  have h (v:Fin n→ι) (k:ι) (i:α):A v k i=price (scaledDerivatives ρ (List.ofFn (Fin.snoc v k)) (V i)):=by
    have hl:List.ofFn (Fin.snoc v k)=(List.ofFn v)++[k]:=by
      rw [List.ofFn_succ'];simp
    rw [hl,append_sd];rfl
  change (∑ w:Fin n→ι,∑ p:α×ι,A w p.2 p.1)=_
  simp only [Fintype.sum_prod_type]
  calc _ = ∑ w,∑ k,∑ i,A w k i:=sum_congr rfl (fun _ _=>sum_comm)
       _ = ∑ k,∑ w,∑ i,A w k i:=sum_comm
       _ = familyEnergy ρ (n+1) V:=by
         rw [←Fintype.sum_prod_type (fun p:ι×(Fin n→ι)=>∑ i,A p.2 p.1 i)]
         apply Fintype.sum_equiv (Fin.snocEquiv (fun _:Fin (n+1)=>ι))
         intro a;exact sum_congr rfl (fun i _=>h _ _ i)
end
end ColdStartV13.VisitGaussianSplitRule
#print axioms ColdStartV13.VisitGaussianSplitRule.tested_div
#print axioms ColdStartV13.VisitGaussianSplitRule.grad_energy
