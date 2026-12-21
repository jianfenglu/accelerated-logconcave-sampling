import ColdStartV13.VisitGaussianPhysicalLeaves
namespace ColdStartV13.VisitGaussianClockPowers
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth ColdStartV13.VisitAllGaussianEnergy
open ColdStartV13.VisitGaussianMultiplier ColdStartV13.VisitGaussianCutAction ColdStartV13.VisitGaussianAdmissible
open ColdStartV13.VisitGaussianOperator ColdStartV13.VisitGaussianSplitRule ColdStartV13.VisitGaussianSobolevBudget
open scoped ContDiff
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
abbrev Matrix (ι:Type) [Fintype ι]:=ι→ι→V ι→ℝ
def grad (ρ:ℝ) (f:E→ℝ) (i:ι) (z:E):ℝ:=ρ*partialD i f z
def flux (ρ:ℝ) (K:Matrix ι) (G:ι→E→ℝ) (z:E):ℝ:=ρ*divergence (act K G) z
def powers (ρ:ℝ) (K:Matrix ι) (G:ι→E→ℝ):ℕ→E→ℝ
 | 0=>flux ρ K G
 | n+1=>flux ρ K (grad ρ (powers ρ K G n))

theorem gradient_energy (ρ:ℝ) (f:E→ℝ) (n:ℕ):familyEnergy ρ n (grad ρ f)=scalarEnergy ρ (n+1) f:=by
  have H:=grad_energy ρ (fun _:PUnit.{1}=>f) n
  simp only [familyEnergy,Fintype.sum_prod_type,Fintype.sum_unique] at H
  exact H

private theorem grad_good {f:E→ℝ} (hf:Good f) (ρ:ℝ) (i:ι):Good (grad ρ f i):=(good_const ρ).times (hf.partial i)

theorem powers_good (ρ:ℝ) (K:Matrix ι) (hK:∀ i j,Good (K i j))
    (G:ι→E→ℝ) (hG:∀ i,Good (G i)) (n:ℕ):Good (powers ρ K G n):=by
  induction n with
  | zero=>exact Good.div (Good.contraction hK hG) ρ
  | succ n ih=>exact Good.div (Good.contraction hK (grad_good ih ρ)) ρ

def Sob (ρ Λ:ℝ) (s:ℕ) (M:ℝ) (f:E→ℝ):Prop:=∀ n≤s,scalarEnergy ρ n f≤Λ^(2*n)*M

private theorem step {ρ Λ C M:ℝ} (hρ:ρ^2≤1) (hΛ:1≤Λ) (hM:0≤M)
    (K:Matrix ι) (hK:∀ i j,Good (K i j)) (G:ι→E→ℝ) (hG:∀ i,Good (G i))
    (s:ℕ) (hs:(s:ℝ)≤Λ) (hOp:Operator ρ Λ (s+1) 0 C K)
    (hI:Budget ρ Λ (s+1) M G):Sob ρ Λ s (16*Λ^2*C^2*M) (flux ρ K G):=by
  have lp:0<Λ:=by linarith
  have hU:=Good.contraction hK hG
  have H:=hOp G hG M hM (by simpa using hI)
  intro n hn
  have h:=sobolev_budget hρ hΛ (mul_nonneg (sq_nonneg C) hM) (act K G) (fun i=>(hU i).smooth)
    (fun i I=>((hU i).scaleDer ρ I).growthTwo) s H n hn
  have hd:0≤(s:ℝ)/Λ:=by positivity
  have hd':(s:ℝ)/Λ≤Λ:=((div_le_one lp).2 hs).trans hΛ
  have cap:4*(Λ+(s:ℝ)/Λ)^2≤16*Λ^2:=by nlinarith only [(sq_le_sq₀ (add_nonneg lp.le hd) (by positivity:0≤2*Λ)).2 (by linarith:Λ+(s:ℝ)/Λ≤2*Λ)]
  apply h.trans
  calc _≤16*Λ^2*Λ^(2*n)*(C^2*M):=by gcongr
       _=_:=by ring

/-- n+1 applications of the clock flux cost s+2n+1 source-gradient
derivatives. There is no input bound on the mean of the force. -/
theorem iterated {ρ Λ C M:ℝ} (hρ:ρ^2≤1) (hΛ:1≤Λ) (hM:0≤M)
    (K:Matrix ι) (hK:∀ i j,Good (K i j)) (G:ι→E→ℝ) (hG:∀ i,Good (G i))
    (N:ℕ) (hN:(N:ℝ)≤Λ) (hOp:∀ s≤N,Operator ρ Λ s 0 C K)
    (hI:Budget ρ Λ N M G) (n s:ℕ) (hs:s+2*n+1≤N):
    Sob ρ Λ s ((16*Λ^4*C^2)^n*(16*Λ^2*C^2*M)) (powers ρ K G n):=by
  have lp:0<Λ:=by linarith
  induction n generalizing s with
  | zero=>
    have ht:(s:ℝ)≤Λ:=(show (s:ℝ)≤N by exact_mod_cast (show s≤N by omega)).trans hN
    simpa only [pow_zero,one_mul,powers] using step hρ hΛ hM K hK G hG s ht (hOp (s+1) (by omega)) (fun k hk=>hI k (by omega))
  | succ n ih=>
    let A:=(16*Λ^4*C^2)^n*(16*Λ^2*C^2*M)
    have ha:0≤A:=by dsimp [A];positivity
    have h₁:=ih (s+2) (by omega)
    have hgrad:Budget ρ Λ (s+1) (Λ^2*A) (grad ρ (powers ρ K G n)):=by
      intro k hk
      rw [gradient_energy]
      apply (h₁ (k+1) (by omega)).trans_eq
      dsimp [A];ring
    have ht:(s:ℝ)≤Λ:=(show (s:ℝ)≤N by exact_mod_cast (show s≤N by omega)).trans hN
    have h:=step hρ hΛ (mul_nonneg (sq_nonneg Λ) ha) K hK _ (grad_good (powers_good ρ K hK G hG n) ρ) s ht
      (hOp (s+1) (by omega)) hgrad
    change Sob ρ Λ s _ (flux ρ K (grad ρ (powers ρ K G n)))
    have he:(16*Λ^4*C^2)^(n+1)*(16*Λ^2*C^2*M)=16*Λ^2*C^2*(Λ^2*A):=by dsimp [A];ring
    rw [he];exact h
end
end ColdStartV13.VisitGaussianClockPowers
#print axioms ColdStartV13.VisitGaussianClockPowers.iterated
