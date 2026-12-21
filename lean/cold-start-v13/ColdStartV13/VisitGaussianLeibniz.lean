import ColdStartV13.VisitAllGaussianEnergy
import Mathlib.Data.Fintype.Basic
namespace ColdStartV13.VisitGaussianLeibniz
open Set Filter Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open private ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth ColdStartV13.GaussianSobolevGrowth.partial_mul from ColdStartV13.GaussianSobolevGrowth
open scoped ContDiff
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
def picks {α:Type*} {n:ℕ} (w:Fin n→α) (b:Fin n→Bool) (side:Bool):List α:=
  (List.ofFn (fun k=>(b k,w k))).filterMap (fun p=>if p.1=side then some p.2 else none)
theorem pick_cons {α:Type*} {n:ℕ} (a:α) (w:Fin n→α) (q:Bool) (b:Fin n→Bool) (s:Bool):
    picks (Fin.cons a w) (Fin.cons q b) s=if q=s then a::picks w b s else picks w b s:=by
  unfold picks
  rw [List.ofFn_succ]
  by_cases h:q=s <;> simp [h]
theorem pick_map {α β:Type*} {n:ℕ} (f:α→β) (w:Fin n→α) (b:Fin n→Bool) (s:Bool):
    picks (f ∘ w) b s=(picks w b s).map f:=by
  induction n with
  | zero=>simp [picks]
  | succ n ih=>
    obtain ⟨a,w,rfl⟩:=Fin.exists_cons w
    obtain ⟨q,b,rfl⟩:=Fin.exists_cons b
    have h:f ∘ Fin.cons a w=Fin.cons (f a) (f ∘ w):=by funext j;cases j using Fin.cases <;> simp
    rw [h,pick_cons,pick_cons,ih]
    split <;> simp
theorem perm {α:Type*} {n:ℕ} (w:Fin n→α) (b:Fin n→Bool):
    List.Perm (picks w b true++picks w b false) (List.ofFn w):=by
  induction n with
  | zero=>simp [picks]
  | succ n ih=>
    obtain ⟨a,w,rfl⟩:=Fin.exists_cons w
    obtain ⟨q,b,rfl⟩:=Fin.exists_cons b
    simp only [pick_cons,List.ofFn_cons]
    cases q
    · simp only [Bool.false_eq_true,ite_false,ite_true]
      exact List.perm_middle.trans ((ih w b).cons a)
    · simpa using (ih w b).cons a

theorem sum_heads {α β:Type*} [Fintype α] [AddCommMonoid β] {n:ℕ} (S:(Fin (n+1)→α)→β):
    (∑ w,S w)=∑ a:α,∑ v:Fin n→α,S (Fin.cons a v):=by
  rw [←Fintype.sum_prod_type (fun z:α×(Fin n→α)=>S (Fin.cons z.1 z.2))]
  exact ((Fin.consEquiv (fun _:Fin (n+1)=>α)).sum_comp S).symm

def D₁ (ρ:ℝ) (i:ι) (f:E→ℝ) (z:E):ℝ:=ρ*partialD i f z

private theorem dsum {β:Type*} [Fintype β] (ρ:ℝ) (i:ι) (F:β→E→ℝ) (h:∀ j,Differentiable ℝ (F j)) (z:E):
    D₁ ρ i (fun p=>∑ j,F j p) z=∑ j,D₁ ρ i (F j) z:=by
  change ρ*fderiv ℝ _ z (basisDir i)=_
  rw [fderiv_fun_sum (u:=univ) (fun j _=>h j z),_root_.sum_apply,mul_sum];rfl

/-- The actual derivative Leibniz expansion indexed by all labelled cuts.
No collapsed repeated coordinate, no symbolic jet assumption. -/
theorem mul_cuts (ρ:ℝ) (f g:E→ℝ) (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g)
    {n:ℕ} (w:Fin n→ι):
    scaledDerivatives ρ (List.ofFn w) (fun x=>f x*g x)=fun z=>
      ∑ b:Fin n→Bool,scaledDerivatives ρ (picks w b true) f z*scaledDerivatives ρ (picks w b false) g z:=by
  induction n with
  | zero=>simp [picks,scaledDerivatives]
  | succ n ih=>
    obtain ⟨i,w,rfl⟩:=Fin.exists_cons w
    rw [List.ofFn_cons]
    change D₁ ρ i (scaledDerivatives ρ (List.ofFn w) (fun x=>f x*g x))=_
    rw [ih w]
    let A:=fun b:Fin n→Bool=>scaledDerivatives ρ (picks w b true) f
    let B:=fun b:Fin n→Bool=>scaledDerivatives ρ (picks w b false) g
    have hA (b):Differentiable ℝ (A b):=(ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth ρ _ hf).differentiable (by simp)
    have hB (b):Differentiable ℝ (B b):=(ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth ρ _ hg).differentiable (by simp)
    funext z
    rw [sum_heads (S:=fun b:Fin (n+1)→Bool=>scaledDerivatives ρ (picks (Fin.cons i w) b true) f z*scaledDerivatives ρ (picks (Fin.cons i w) b false) g z)]
    simp only [Fintype.sum_bool,pick_cons,ite_true,Bool.false_eq_true,ite_false,Bool.true_eq_false,scaledDerivatives]
    change D₁ ρ i (fun x=>∑ b,A b x*B b x) z=_
    rw [dsum _ _ (fun b x=>A b x*B b x) (fun b=>(hA b).mul (hB b)),←sum_add_distrib]
    apply sum_congr rfl
    intro b _
    unfold D₁
    rw [ColdStartV13.GaussianSobolevGrowth.partial_mul (hA b z) (hB b z)]
    dsimp only [A,B];ring
end
end ColdStartV13.VisitGaussianLeibniz
#print axioms ColdStartV13.VisitGaussianLeibniz.mul_cuts
