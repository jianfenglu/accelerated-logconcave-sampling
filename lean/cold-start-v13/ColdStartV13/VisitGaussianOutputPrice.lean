import ColdStartV13.VisitGaussianFactorialBudget
namespace ColdStartV13.VisitGaussianOutputPrice
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth ColdStartV13.VisitAllGaussianEnergy
open ColdStartV13.VisitGaussianCutAction ColdStartV13.VisitGaussianMultiplier ColdStartV13.VisitGaussianAdmissible
open ColdStartV13.VisitGaussianOperator ColdStartV13.VisitGaussianCarriedDivergence
open scoped ContDiff
noncomputable section
variable {ι β:Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
local notation "E"=>V ι

private theorem sd_const (ρ c:ℝ) (I:List ι):
    scaledDerivatives ρ I (fun _:E=>c)= fun _=>if I=[] then c else 0:=by
  induction I with
  | nil=>rfl
  | cons i I ih=>
    funext z
    change ρ*partialD i (scaledDerivatives ρ I (fun _:E=>c)) z=_
    rw [ih]
    simp [partialD]

def basisField (b:β) (j:β) (_:E):ℝ:=if j=b then 1 else 0

/-- Constants have unit degree-zero energy and no positive-degree energy, uniformly
in the requested number of Gaussian derivatives. -/
theorem basis_budget (ρ Λ:ℝ) (hΛ:0≤Λ) (b:β) (N:ℕ):Budget ρ Λ N 1 (basisField (ι:=ι) b):=by
  intro n _
  unfold familyEnergy
  have e (w:Fin n→ι) (i:β):scaledDerivatives ρ (List.ofFn w) (basisField (ι:=ι) b i)=fun _=>if List.ofFn w=[] then (if i=b then 1 else 0) else 0:=sd_const ρ _ _
  simp_rw [e]
  cases n with
  | zero=>simp [price,apply_ite,ite_pow]
  | succ n=>
    simp only [List.ofFn_succ,List.cons_ne_nil,ite_false,price,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,integral_zero,sum_const_zero,mul_one]
    exact pow_nonneg hΛ _

/-- A tested transpose estimate yields the true vector-valued Gaussian output cost.
No Hilbert--Schmidt bound on the full tensor is assumed; the only dimensional
loss is the count of its output coordinates, after testing one basis vector each. -/
theorem output_price {ρ Λ C:ℝ} (hρ:ρ^2≤1) (hΛ:1≤Λ) (m:ℕ)
    (T:β→ι→E→ℝ) (hT:∀ i j,Good (T i j)) (hOp:Operator ρ Λ 1 m C T):
    let Q:E→V β:=fun z=>WithLp.toLp 2 (fun b=>ρ*(ρ*divergence (T b) z))
    MemLp Q 2 (gaussian ι) ∧
      (∫ z,‖Q z‖^2 ∂gaussian ι)≤(Fintype.card β:ℝ)*(1+Λ^2)*C^2:=by
  intro Q
  have qp:0≤Λ:=by linarith
  have ht (b:β):Budget ρ Λ 1 (C^2) (T b):=by
    have H:=hOp (basisField b) (fun i=>good_const _) 1 zero_le_one (basis_budget ρ Λ qp b _)
    have he:act T (basisField (ι:=ι) b)=T b:=by
      funext j z;simp [act,basisField,mul_ite]
    simpa only [he,mul_one] using H
  have hvol (b:β):price (fun z=>ρ*divergence (T b) z)≤(1+Λ^2)*C^2:=by
    have H:=ColdStartV13.VisitGaussianSobolevBudget.zero_energy hρ (T b) (fun i=>(hT b i).smooth)
      (fun i I=>((hT b i).scaleDer ρ I).growthTwo)
    have A:=ht b 0 (by omega);have B:=ht b 1 (by omega)
    change scalarEnergy ρ 0 _≤familyEnergy ρ 0 (T b)+familyEnergy ρ 1 (T b) at H
    have H':price (fun z=>ρ*divergence (T b) z)≤familyEnergy ρ 0 (T b)+familyEnergy ρ 1 (T b):=by
      simpa [scalarEnergy,scaledDerivatives] using H
    exact (H'.trans (add_le_add A B)).trans_eq (by ring)
  have hgood (b:β):Good (fun z=>Q z b):=(good_const ρ).times (Good.div (hT b) ρ)
  have hrow (b:β):price (fun z=>Q z b)≤(1+Λ^2)*C^2:=by
    change (∫ z,(ρ*(ρ*divergence (T b) z))^2 ∂gaussian ι)≤_
    simp_rw [mul_pow ρ (ρ*_)];rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_right hρ (integral_nonneg (fun z=>sq_nonneg _))).trans ((one_mul _).le.trans (hvol b))
  have hr (b:β):Integrable (fun z=>(Q z b)^2) (gaussian ι):=(hgood b).memSq.integrable_sq
  have hn:(fun z=>‖Q z‖^2)=(fun z=>∑ b,(Q z b)^2):=funext (fun z=>EuclideanSpace.real_norm_sq_eq _)
  have hc:Continuous Q:=(PiLp.continuous_toLp _ _).comp (continuous_pi (fun b=>(hgood b).smooth.continuous))
  refine ⟨(memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 (hn ▸ integrable_finsetSum univ (fun b _=>hr b)),?_⟩
  rw [hn,integral_finsetSum univ (fun b _=>hr b)]
  have HH:=sum_le_sum (s:=univ) (fun b _=>hrow b)
  simpa only [sum_const,card_univ,nsmul_eq_mul,←mul_assoc,price] using HH
end
end ColdStartV13.VisitGaussianOutputPrice
#print axioms ColdStartV13.VisitGaussianOutputPrice.output_price
