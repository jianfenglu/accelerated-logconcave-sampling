import ColdStartV13.VisitGaussianOperatorAlgebra
import ColdStartV13.ClockDivergenceSobolev
namespace ColdStartV13.VisitGaussianOperatorJet
open MeasureTheory Finset Set
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.VisitGaussianCutAction ColdStartV13.VisitGaussianMultiplier ColdStartV13.VisitGaussianAdmissible
open ColdStartV13.VisitGaussianSplitRule ColdStartV13.VisitGaussianOperator ColdStartV13.VisitGaussianOperatorAlgebra
open scoped ContDiff
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι] {α β:Type} [Fintype α] [Fintype β]
local notation "E"=>V ι
def diffK (ρ:ℝ) (T:α→β→ι→E→ℝ) {n:ℕ} (d:α→β→Fin (n+1)→ι) (i:α) (j:β) (k:ι):E→ℝ:=
  scaledDerivatives ρ (List.ofFn (d i j)) (T i j k)
def remainderK (ρ:ℝ) (T:α→β→ι→E→ℝ) {n:ℕ} (d:α→β→Fin (n+1)→ι) (p:Fin (n+1)) (i:α) (j:β):E→ℝ:=
  scaledDerivatives ρ (List.ofFn (p.removeNth (d i j))) (T i j (d i j p))
def divJet (ρ:ℝ) (T:α→β→ι→E→ℝ) {n:ℕ} (d:α→β→Fin (n+1)→ι) (i:α) (j:β):E→ℝ:=
  scaledDerivatives ρ (List.ofFn (d i j)) (divKernel ρ T i j)

omit [Fintype α] [Fintype β] in
theorem decompose (ρ:ℝ) (T:α→β→ι→E→ℝ) (hT:∀ i j k,Good (T i j k))
    {n:ℕ} (d:α→β→Fin (n+1)→ι):
    let K:=fun u:Option (Fin (n+1))=>u.elim (divKernel ρ (diffK ρ T d)) (remainderK ρ T d)
    let a:=fun u:Option (Fin (n+1))=>u.elim 1 (fun _=>ρ^2)
    divJet ρ T d=mix a K:=by
  intro K a
  funext i j z
  change scaledDerivatives ρ (List.ofFn (d i j)) (fun z=>ρ*divergence (T i j) z) z=_
  rw [scaled_divergence_iterated_commutator (T i j) (fun k=>(hT i j k).smooth),
    ColdStartV13.ClockDivergenceSobolev.projections_eq_deleted,List.sum_ofFn]
  simp only [mix,Fintype.sum_option,K,a,Option.elim_none,Option.elim_some,one_mul,Finset.sum_apply,←mul_sum,
    divKernel,remainderK]
  unfold diffK
  rfl

/-- The full differentiated Gaussian divergence induction step, with
arbitrary splitting of all carried derivative labels between tests
and outputs (d can read labels from either bundle). Hypotheses price
only T and its spatial derivatives in the two changed slot layouts
and the single-slot-deleted layouts; none prices a divergence of T.
The loss is one random-test derivative, independent of n. -/
theorem step {ρ Λ C D B:ℝ} (hρ:ρ^2≤1) (hΛ:1≤Λ) (hC:0<C) (hD:0<D) (hB:0<B)
    (T:α→β→ι→E→ℝ) (hT:∀ i j k,Good (T i j k)) {n:ℕ} (d:α→β→Fin (n+1)→ι) (s m:ℕ)
    (hOut:Operator ρ Λ (s+1) m C (out (diffK ρ T d)))
    (hIn:Operator ρ Λ s m D (inn (diffK ρ T d)))
    (hRem:∀ p,Operator ρ Λ s m B (remainderK ρ T d p)):
    Operator ρ Λ s (m+1)
      (2*(2*(Λ+(s:ℝ)/Λ)*C+Λ*D)+((n+1:ℕ):ℝ)*B) (divJet ρ T d):=by
  let A:=2*(2*(Λ+(s:ℝ)/Λ)*C+Λ*D)
  let K:=fun u:Option (Fin (n+1))=>u.elim (divKernel ρ (diffK ρ T d)) (remainderK ρ T d)
  let a:=fun u:Option (Fin (n+1))=>u.elim 1 (fun _=>ρ^2)
  let cost:=fun u:Option (Fin (n+1))=>u.elim A (fun _=>B)
  have Λp:0<Λ:=by linarith
  have hA:0<A:=by dsimp [A];positivity
  have hK (u:Option (Fin (n+1))) (i:α) (j:β):Good (K u i j):=by
    cases u with
    | none=>exact Good.div (fun k=>(hT i j k).scaleDer ρ _) ρ
    | some p=>exact (hT i j (d i j p)).scaleDer ρ _
  have hcost (u:Option (Fin (n+1))):0<cost u:=by cases u with
    | none=>exact hA
    | some _=>exact hB
  have hcoeff (u:Option (Fin (n+1))):|a u|≤1:=by
    cases u with
    | none=>simp [a]
    | some _=>exact (abs_of_nonneg (sq_nonneg ρ)).le.trans hρ
  have hKK (u:Option (Fin (n+1))):Operator ρ Λ s (m+1) (cost u) (K u):=by
    cases u with
    | none=>exact divergence_operator hρ hΛ hC.le hD.le (diffK ρ T d) (fun i j k=>(hT i j k).scaleDer ρ _) s m hOut hIn
    | some p=>
      intro V hV M hM HB
      exact hRem p V hV M hM (fun k hk=>HB k (by omega))
  have HS:=mix_op Λp.le a hcoeff K hK cost hcost hKK
  have he:(∑ u,cost u)=A+((n+1:ℕ):ℝ)*B:=by simp [cost,Fintype.sum_option,add_comm]
  rw [he] at HS
  rw [decompose ρ T hT d];exact HS
end
end ColdStartV13.VisitGaussianOperatorJet
#print axioms ColdStartV13.VisitGaussianOperatorJet.decompose
#print axioms ColdStartV13.VisitGaussianOperatorJet.step
