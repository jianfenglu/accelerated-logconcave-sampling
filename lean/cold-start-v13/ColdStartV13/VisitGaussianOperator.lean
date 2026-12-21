import ColdStartV13.VisitGaussianAdmissible
namespace ColdStartV13.VisitGaussianOperator
open Finset Set MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth ColdStartV13.VisitAllGaussianEnergy
open ColdStartV13.VisitGaussianLeibniz ColdStartV13.VisitGaussianCutAction ColdStartV13.VisitGaussianMultiplier
open ColdStartV13.VisitGaussianAdmissible ColdStartV13.VisitGaussianSplitRule ColdStartV13.VisitGaussianCarriedDivergence
open private ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth ColdStartV13.GaussianSobolevGrowth.partial_add from ColdStartV13.GaussianSobolevGrowth
open scoped ContDiff
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι] {α β γ:Type} [Fintype α] [Fintype β] [Fintype γ]
local notation "E"=>V ι

def Budget (ρ Λ:ℝ) (s:ℕ) (M:ℝ) (V:α→E→ℝ):Prop:=
  ∀ n≤s,familyEnergy ρ n V≤Λ^(2*n)*M
def Operator (ρ Λ:ℝ) (s loss:ℕ) (C:ℝ) (T:α→β→E→ℝ):Prop:=
  ∀ V:α→E→ℝ,(∀ i,Good (V i))→∀ M:ℝ,0≤M→Budget ρ Λ (s+loss) M V→Budget ρ Λ s (C^2*M) (act T V)

private theorem sd_plus (ρ:ℝ) (I:List ι) (f g:E→ℝ) (hf:Good f) (hg:Good g):
    scaledDerivatives ρ I (fun z=>f z+g z)=fun z=>scaledDerivatives ρ I f z+scaledDerivatives ρ I g z:=by
  induction I with
  | nil=>rfl
  | cons i I ih=>
    funext z
    change ρ*partialD i (scaledDerivatives ρ I _) z=_
    rw [ih]
    change ρ*partialD i (scaledDerivatives ρ I f+scaledDerivatives ρ I g) z=_
    rw [ColdStartV13.GaussianSobolevGrowth.partial_add i z ((hf.scaleDer ρ I).smooth.differentiable (by simp) z) ((hg.scaleDer ρ I).smooth.differentiable (by simp) z)]
    change ρ*(_+_)=ρ*_+ρ*_ ;ring

theorem add_energy (ρ:ℝ) (V W:β→E→ℝ) (hV:∀ j,Good (V j)) (hW:∀ j,Good (W j)) (n:ℕ):
    familyEnergy ρ n (fun j z=>V j z+W j z)≤2*(familyEnergy ρ n V+familyEnergy ρ n W):=by
  have hP (w:Fin n→ι) (j:β):
      price (scaledDerivatives ρ (List.ofFn w) (fun z=>V j z+W j z))≤
      2*(price (scaledDerivatives ρ (List.ofFn w) (V j))+price (scaledDerivatives ρ (List.ofFn w) (W j))):=by
    let A:=scaledDerivatives ρ (List.ofFn w) (V j)
    let B:=scaledDerivatives ρ (List.ofFn w) (W j)
    have hA:MemLp A 2 (gaussian ι):=((hV j).scaleDer ρ _).memSq
    have hB:MemLp B 2 (gaussian ι):=((hW j).scaleDer ρ _).memSq
    rw [sd_plus ρ _ _ _ (hV j) (hW j)]
    change (∫ z,(A z+B z)^2 ∂gaussian ι) ≤ 2*((∫ z,(A z)^2 ∂gaussian ι)+∫ z,(B z)^2 ∂gaussian ι)
    rw [←integral_add hA.integrable_sq hB.integrable_sq,←integral_const_mul]
    exact integral_mono (hA.add hB).integrable_sq ((hA.integrable_sq.add hB.integrable_sq).const_mul 2)
      (fun z=>by nlinarith only [sq_nonneg (A z-B z)])
  have H:=sum_le_sum (s:=univ) (fun w _=>sum_le_sum (s:=univ) (fun j _=>hP w j))
  simpa only [familyEnergy,←mul_sum,sum_add_distrib] using H

/-- The same true Sobolev loss-one rule holds for any tensor bundle
of free input and output labels. The source Gaussian slot is an output
in T V and an input in T (∇V); the two hypotheses concern T, never δT.
All qualitative L²/growth of the generated divergence is discharged. -/
theorem divergence_operator {ρ Λ C D:ℝ} (hρ:ρ^2≤1) (hΛ:1≤Λ) (hC:0≤C) (hD:0≤D)
    (T:α→β→ι→E→ℝ) (hT:∀ i j k,Good (T i j k)) (s loss:ℕ)
    (hO:Operator ρ Λ (s+1) loss C (out T)) (hI:Operator ρ Λ s loss D (inn T)):
    Operator ρ Λ s (loss+1) (2*(2*(Λ+(s:ℝ)/Λ)*C+Λ*D)) (divKernel ρ T):=by
  intro V hV M hM hV₀
  have Λp:0<Λ:=by linarith
  let A:=act (out T) V
  let Z:=gradField ρ V
  let B:=act (inn T) Z
  let P:=divField ρ A
  have hA (p:β×ι):Good (A p):=Good.contraction (T:=out T) (fun i p=>hT i p.1 p.2) hV p
  have hZ (p:α×ι):Good (Z p):=(good_const ρ).times ((hV p.1).partial p.2)
  have hB (j:β):Good (B j):=Good.contraction (T:=inn T) (fun p j=>hT p.1 j p.2) hZ j
  have hP (j:β):Good (P j):=Good.div (fun k=>hA (j,k)) ρ
  have hAB:Budget ρ Λ (s+1) (C^2*M) A:=hO V hV M hM (by
    intro n hn;exact hV₀ n (by omega))
  have hZB:Budget ρ Λ (s+loss) (Λ^2*M) Z:=by
    intro n hn
    have H:=hV₀ (n+1) (by omega)
    change familyEnergy ρ n (gradField ρ V)≤_
    rw [grad_energy];apply H.trans_eq;ring
  have hBB:Budget ρ Λ s (D^2*(Λ^2*M)) B:=hI Z hZ _ (mul_nonneg (sq_nonneg _) hM) hZB
  have he (j:β):act (divKernel ρ T) V j=fun z=>P j z+B j z:=tested_div ρ T V (fun i j k=>(hT i j k).smooth) (fun i=>(hV i).smooth) j
  have hfun:act (divKernel ρ T) V=fun j z=>P j z+B j z:=funext he
  intro n hn
  have hPB:=carried_budget hρ hΛ (mul_nonneg (sq_nonneg C) hM) A (fun p=>(hA p).smooth)
    (fun p I=>((hA p).scaleDer ρ I).growthTwo) s hAB n hn
  rw [hfun]
  apply (add_energy ρ P B hP hB n).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add hPB (hBB n hn)) (by norm_num)).trans
  let a:=2*(Λ+(s:ℝ)/Λ)*C
  let b:=Λ*D
  have ha:0≤a:=mul_nonneg (mul_nonneg (by norm_num) (add_nonneg Λp.le (div_nonneg (Nat.cast_nonneg _) Λp.le))) hC
  have hb:0≤b:=mul_nonneg Λp.le hD
  have cap:2*(a^2+b^2)≤(2*(a+b))^2:=by nlinarith only [sq_nonneg a,sq_nonneg b,mul_nonneg ha hb]
  have H:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cap hM) (pow_nonneg Λp.le (2*n))
  dsimp only [a,b] at H; ring_nf at H ⊢;exact H
end
end ColdStartV13.VisitGaussianOperator
#print axioms ColdStartV13.VisitGaussianOperator.divergence_operator
