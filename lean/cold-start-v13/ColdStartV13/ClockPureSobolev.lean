import ColdStartV13.ClockWeightedProduct

/-! The pure clock Sobolev recurrence when the skew coefficient C
is frozen. No operator splits beyond the contracted input vs all
other Gaussian indices are consumed by this theorem. -/
namespace ColdStartV13.ClockPureSobolev
open MeasureTheory Finset
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.ClockProductRows ColdStartV13.ClockDivergenceSobolev
open ColdStartV13.ClockWeightedProduct ColdStartV13.CumulantMajorant
open private ColdStartV13.ClockProductRows.jet_smooth
  from ColdStartV13.ClockProductRows
open private ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth
  ColdStartV13.GaussianSobolevGrowth.growth_finset_sum ColdStartV13.GaussianSobolevGrowth.div_smooth
  ColdStartV13.GaussianSobolevGrowth.adjoint_growth ColdStartV13.GaussianSobolevGrowth.growth_list_sum
  ColdStartV13.GaussianSobolevGrowth.partial_const_mul
  from ColdStartV13.GaussianSobolevGrowth
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "sm∞" => ((⊤ : ENat) : WithTop ENat)

def sd (ρ : ℝ) (i : ι) (f : V ι→ℝ) : V ι→ℝ := fun x => ρ*partialD i f x

def GrowthAll (ρ : ℝ) (f : V ι→ℝ) : Prop :=
  ∀ (n : ℕ) (d : Fin n→ι), PolyGrowth (jet ρ d f)

def smoothGrowth (ρ : ℝ) (f : V ι→ℝ) : Prop :=
  ContDiff ℝ sm∞ f ∧ GrowthAll ρ f

theorem sd_smooth {ρ : ℝ} {f : V ι→ℝ} (hf : ContDiff ℝ sm∞ f) (i : ι) :
    ContDiff ℝ sm∞ (sd ρ i f) :=
  contDiff_const.mul ((hf.fderiv_right (m:=sm∞) (by simp)).clm_apply contDiff_const)

private theorem derivatives_append (ρ : ℝ) (l m : List ι) (f : V ι→ℝ) :
    scaledDerivatives ρ (l++m) f = scaledDerivatives ρ l (scaledDerivatives ρ m f) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append,scaledDerivatives,ih]

theorem jet_snoc (ρ : ℝ) {n : ℕ} (d : Fin n→ι) (i : ι) (f : V ι→ℝ) :
    jet ρ (Fin.snoc d i) f=jet ρ d (sd ρ i f) := by
  unfold jet
  rw [List.ofFn_succ']
  simp only [Fin.snoc_last,Fin.snoc_castSucc,List.concat_eq_append,derivatives_append,scaledDerivatives]
  rfl

theorem gradient_energy_eq (ρ : ℝ) (n : ℕ) (f : V ι→ℝ) :
    (∑ i,scalarEnergy ρ n (sd ρ i f))=scalarEnergy ρ (n+1) f := by
  unfold scalarEnergy
  symm
  have h (d : Fin (n+1)→ι) :
      jet ρ d f=jet ρ (Fin.removeNth (Fin.last n) d) (sd ρ (d (Fin.last n)) f) := by
    rw [← jet_snoc,Fin.removeNth_last,Fin.snoc_init_self]
  change (∑ d : Fin (n+1)→ι, ∫ x,(jet ρ d f x)^2 ∂gaussian ι) = _
  simp_rw [h]
  exact sum_deleted (Fin.last n) (fun i d=>∫ x,(jet ρ d (sd ρ i f) x)^2 ∂gaussian ι)

theorem sd_growth {ρ : ℝ} {f : V ι→ℝ} (hf : GrowthAll ρ f) (i : ι) :
    GrowthAll ρ (sd ρ i f) := by
  intro n d
  rw [← jet_snoc]
  exact hf _ _

private theorem jet_cons (ρ : ℝ) {n : ℕ} (d : Fin n→ι) (i : ι) (f : V ι→ℝ) :
    jet ρ (Fin.cons (α:=fun _ => ι) i d) f=sd ρ i (jet ρ d f) := by
  unfold jet
  rw [List.ofFn_cons]
  rfl

theorem jet_growthTwo {ρ : ℝ} (hρ : 0<ρ) {f : V ι→ℝ} (hf : GrowthAll ρ f) (hS : ContDiff ℝ sm∞ f)
    (n : ℕ) (d : Fin n→ι) : GrowthTwo (jet ρ d f) := by
  refine ⟨hf n d,fun i=>?_,fun i j=>?_⟩
  · have h := (growth_const ρ⁻¹).mul (hf (n+1) (Fin.cons i d))
    rw [jet_cons] at h
    convert h using 1
    funext x
    simp only [sd, ← mul_assoc,inv_mul_cancel₀ hρ.ne',one_mul]
  · have h := (growth_const ((ρ^2)⁻¹)).mul (hf (n+2) (Fin.cons i (Fin.cons j d)))
    simp only [jet_cons] at h
    have he (g : V ι→ℝ) (hg : Differentiable ℝ g) (j : ι) :
        partialD j (fun x=>ρ*g x)=fun x=>ρ*partialD j g x := by
      funext x
      exact ColdStartV13.GaussianSobolevGrowth.partial_const_mul j x (f:=g) (hg x) ρ
    have hs : ContDiff ℝ 2 (jet ρ d f) :=
      (ColdStartV13.ClockProductRows.jet_smooth ρ d f hS).of_le (by simp)
    have hj : Differentiable ℝ (partialD j (jet ρ d f)) :=
      ((hs.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const :
          ContDiff ℝ 1 (partialD j (jet ρ d f))).differentiable_one
    change PolyGrowth (fun x => (ρ^2)⁻¹*(ρ*partialD i (fun y=>ρ*partialD j (jet ρ d f) y) x)) at h
    rw [he _ hj] at h
    convert h using 1
    funext x
    rw [← mul_assoc ρ,← pow_two,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hρ.ne'),one_mul]


private theorem contract_growth {ρ : ℝ} {A : ι→V ι→ℝ} {C : ι→ι→V ι→ℝ}
    (hA : ∀ i, smoothGrowth ρ (A i)) (hC : ∀ i j, smoothGrowth ρ (C i j)) (j : ι) :
    smoothGrowth ρ (contracted A C j) := by
  refine ⟨ContDiff.sum (fun i _ => (hA i).1.mul (hC i j).1),fun n d => ?_⟩
  rw [contracted_jet ρ n d A C (fun i=>(hA i).1) (fun i j=>(hC i j).1)]
  apply ColdStartV13.GaussianSobolevGrowth.growth_list_sum
  intro f hf
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hf
  apply ColdStartV13.GaussianSobolevGrowth.growth_finset_sum
  intro k _
  exact ((hA k).2 _ _).mul ((hC k j).2 _ _)

private theorem scaled_div_growth {ρ : ℝ} (hρ : 0<ρ) {U : ι→V ι→ℝ}
    (hU : ∀ i,smoothGrowth ρ (U i)) : smoothGrowth ρ (fun x=>ρ*divergence U x) := by
  refine ⟨contDiff_const.mul (ColdStartV13.GaussianSobolevGrowth.div_smooth U (fun i=>(hU i).1)),
    fun n d=>?_⟩
  unfold jet
  rw [scaled_divergence_iterated_commutator U (fun i=>(hU i).1)]
  apply PolyGrowth.add
  · apply (growth_const ρ).mul
    apply ColdStartV13.GaussianSobolevGrowth.growth_finset_sum
    intro j _
    have h := jet_growthTwo hρ (hU j).2 (hU j).1 n d
    exact ColdStartV13.GaussianSobolevGrowth.adjoint_growth h.value (h.first j)
  · apply (growth_const (ρ^2)).mul
    apply ColdStartV13.GaussianSobolevGrowth.growth_list_sum
    cases n with
    | zero => simp [List.ofFn_zero,projectionTerms]
    | succ n =>
      rw [projections_eq_deleted]
      intro f hf
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
      exact (hU (d i)).2 _ _

/-- Autonomous clock recurrence in divergence form. For a frozen
skew matrix C=K/ρ² this is the iterated true clock generator once
the Hessian-skew cancellation is used. -/
def clockStep (ρ : ℝ) (C : ι→ι→V ι→ℝ) (f : V ι→ℝ) : V ι→ℝ :=
  fun x=>ρ*divergence (contracted (fun i=>sd ρ i f) C) x

theorem clockStep_smoothGrowth {ρ : ℝ} (hρ : 0<ρ) {C : ι→ι→V ι→ℝ} {f : V ι→ℝ}
    (hC : ∀ i j, smoothGrowth ρ (C i j)) (hf : smoothGrowth ρ f) :
    smoothGrowth ρ (clockStep ρ C f) :=
  scaled_div_growth hρ (contract_growth (fun i=>⟨sd_smooth hf.1 i,sd_growth hf.2 i⟩) hC)

private theorem small_weight (N n : ℕ) (hn : n≤N) :
    (1+1/((N:ℝ)+1))^(2*n)≤(Real.exp 1)^2 := by
  let q := 1/((N:ℝ)+1)
  have hq : 0<q := by dsimp [q]; positivity
  have he : (n:ℝ)*q≤1 := by
    dsimp [q]
    rw [mul_one_div,div_le_one (by positivity)]
    exact_mod_cast Nat.le_succ_of_le hn
  have hExp : 1+q≤Real.exp q := by simpa only [add_comm] using Real.add_one_le_exp q
  have ha : (1+q)^n≤Real.exp 1 := by
    calc
      _ ≤ (Real.exp q)^n := pow_le_pow_left₀ (by positivity) hExp _
      _ = Real.exp ((n:ℝ)*q) := (Real.exp_nat_mul q n).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr he
  change (1+q)^(2*n)≤(Real.exp 1)^2
  rw [mul_comm 2 n,pow_mul]
  simpa using (pow_le_pow_left₀ (show 0≤(1+q)^n by positivity) ha 2)


set_option maxHeartbeats 800000 in
/-- A frozen-coefficient clock derivative consumes exactly two
spatial Sobolev orders. All constants are independent of the
number of Gaussian coordinates. -/
theorem clockStep_energy {ρ lam K B : ℝ} (hρ : 0<ρ) (hρ₁ : ρ^2≤1)
    (hK : 0≤K) {N k : ℕ} (hk : k+1≤N) (hl : (N:ℝ)+1≤lam)
    {C : ι→ι→V ι→ℝ} {f : V ι→ℝ}
    (hC : ∀ i j, smoothGrowth ρ (C i j)) (hf : smoothGrowth ρ f)
    (hcap : ∀ l≤N, ∀ x, splitBound (fun i (d : (Fin l→ι)×ι) => jet ρ d.1 (C i d.2) x)
      (K*(lam*(1/((N:ℝ)+1)))^l))
    (hF : ∀ l, 0<l → l≤k+2 → scalarEnergy ρ l f≤B^2*lam^(2*l)) :
    scalarEnergy ρ k (clockStep ρ C f)≤(B*(3*Real.exp 1*K*lam^2))^2*lam^(2*k) := by
  let G := fun i=>sd ρ i f
  let U := contracted G C
  let e := Real.exp 1
  let H := B^2*K^2*e^2
  have hH : 0≤H := by dsimp [H]; positivity
  have hlam : 1≤lam := by linarith [show (0:ℝ)≤N by positivity]
  have hlam' : 0<lam := zero_lt_one.trans_le hlam
  have hU : ∀ j, smoothGrowth ρ (U j) :=
    contract_growth (fun i=>⟨sd_smooth hf.1 i,sd_growth hf.2 i⟩) hC
  have hRow (j : ℕ) (hj : j≤k+1) : rowEnergy ρ j U ≤ H*lam^(2*(j+1)) := by
    have hA (l : ℕ) (hl' : l≤j) : (∑ i,scalarEnergy ρ l (G i)) ≤ (B*lam)^2*lam^(2*l) := by
      change (∑ i,scalarEnergy ρ l (sd ρ i f))≤_
      rw [gradient_energy_eq]
      refine (hF (l+1) (by omega) (by omega)).trans_eq ?_
      rw [mul_pow, show 2*(l+1)=2+2*l by omega,pow_add]
      ring
    have ht := contracted_weighted_energy ρ j G C (fun i=>sd_smooth hf.1 i)
      (fun i j=>(hC i j).1) (fun n d i=>sd_growth hf.2 i n d)
      (fun n d i j=>(hC i j).2 n d) hK hlam' (by positivity : 0<1/((N:ℝ)+1))
      hA (fun l hl'=>hcap l (by omega))
    refine ht.trans ((mul_le_mul_of_nonneg_left (small_weight N j (by omega)) (by positivity)).trans_eq ?_)
    dsimp [H,e]
    rw [mul_pow,show 2*(j+1)=2+2*j by omega,pow_add]
    ring
  change scalarEnergy ρ k (fun x=>ρ*divergence U x) ≤ _
  have hTarget : (B*(3*e*K*lam^2))^2*lam^(2*k) = 9*H*lam^(2*(k+2)) := by
    dsimp [H]
    rw [show 2*(k+2)=2*k+4 by omega,pow_add]
    ring
  rw [hTarget]
  cases k with
  | zero =>
    have he := divergence_zero_energy U (fun j=>(hU j).1.of_le (by simp)) hρ₁
      (fun j => by simpa only [jet,List.ofFn_zero,scaledDerivatives] using
        jet_growthTwo hρ (hU j).2 (hU j).1 0 (fun d=>Fin.elim0 d))
    refine he.trans ((add_le_add (hRow 0 (by omega)) (hRow 1 (by omega))).trans ?_)
    have hpow : lam^(2*(0+1):ℕ)≤lam^(2*(0+2):ℕ) := pow_le_pow_right₀ hlam (by decide)
    have HM := mul_le_mul_of_nonneg_left hpow hH
    have HH : 0≤H*lam^(2*(0+2):ℕ) := by positivity
    nlinarith only [HM,HH]
  | succ k =>
    have he := divergence_succ_energy U (fun j=>(hU j).1) hρ₁ k
      (fun d j=>jet_growthTwo hρ (hU j).2 (hU j).1 (k+1) d) (fun d j=>(hU j).2 k d)
    have hr4 : ρ^4≤1 := by
      rw [show (4:ℕ)=2*2 by decide,pow_mul]
      exact pow_le_one₀ (sq_nonneg ρ) hρ₁
    have hklt : (((k+1:ℕ):ℝ))≤lam := by
      have : (((k+1:ℕ):ℝ))≤N := by exact_mod_cast (show k+1≤N by omega)
      linarith
    have hk2 : (((k+1:ℕ):ℝ))^2≤lam^2 := pow_le_pow_left₀ (by positivity) hklt _
    have hleft : rowEnergy ρ (k+1) U≤H*lam^(2*(k+1+2)) :=
      (hRow (k+1) (by omega)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlam (by omega)) hH)
    have hright : rowEnergy ρ (k+2) U≤H*lam^(2*(k+1+2)) := by exact hRow (k+2) le_rfl
    have hlast : 2*ρ^4*(((k+1:ℕ):ℝ))^2*rowEnergy ρ k U≤2*H*lam^(2*(k+1+2)) := by
      calc
        _ ≤ 2*ρ^4*(((k+1:ℕ):ℝ))^2*(H*lam^(2*(k+1))) :=
          mul_le_mul_of_nonneg_left (hRow k (by omega)) (by positivity)
        _ ≤ 2*1*lam^2*(H*lam^(2*(k+1))) := by gcongr
        _ ≤ _ := by
          simp only [mul_one]
          rw [show 2*(k+1+2)=2*(k+1)+4 by omega,pow_add]
          have hmul : lam^2≤lam^4 := pow_le_pow_right₀ hlam (by decide)
          have hp := mul_le_mul_of_nonneg_left hmul (show 0≤2*H*lam^(2*(k+1)) by positivity)
          nlinarith only [hp]
    have hsum := add_le_add (mul_le_mul_of_nonneg_left (add_le_add hleft hright) (show 0≤(2:ℝ) by norm_num)) hlast
    have hfin : 0≤H*lam^(2*(k+1+2)) := by positivity
    exact he.trans (hsum.trans (by nlinarith only [hfin]))


/-- All pure clock orders are controlled by a fixed geometric
multiplier per time differentiation. The initial undifferentiated
observable need not have a quantitative bound: it only requires
integrability, because the first clock step already differentiates it. -/
theorem clock_iterated_energy {ρ lam K B : ℝ} (hρ : 0<ρ) (hρ₁ : ρ^2≤1)
    (hK : 0≤K) {N m k : ℕ} (hk : 2*m+k≤N+1) (hm : 0<m ∨ 0<k)
    (hl : (N:ℝ)+1≤lam) {C : ι→ι→V ι→ℝ} {f : V ι→ℝ}
    (hC : ∀ i j, smoothGrowth ρ (C i j)) (hf : smoothGrowth ρ f)
    (hcap : ∀ l≤N, ∀ x, splitBound (fun i (d : (Fin l→ι)×ι) => jet ρ d.1 (C i d.2) x)
      (K*(lam*(1/((N:ℝ)+1)))^l))
    (hF : ∀ l, 0<l → l≤N+1 → scalarEnergy ρ l f≤B^2*lam^(2*l)) :
    let T := 3*Real.exp 1*K*lam^2
    scalarEnergy ρ k ((clockStep ρ C)^[m] f)≤(B*T^m)^2*lam^(2*k) := by
  intro T
  have hS (m : ℕ) : smoothGrowth ρ ((clockStep ρ C)^[m] f) := by
    induction m with
    | zero => exact hf
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact clockStep_smoothGrowth hρ hC ih
  induction m generalizing k with
  | zero => simpa using hF k (by omega) (by omega)
  | succ m ih =>
    rw [Function.iterate_succ_apply',pow_succ T m,← mul_assoc]
    exact clockStep_energy hρ hρ₁ hK (N:=N) (k:=k) (by omega) hl hC (hS m) hcap
      (fun l hl' hl''=>ih (by omega) (Or.inr hl'))

/-- The n-th true divergence iterate has L² norm at most B Tⁿ.
The free output dimension may enter B but nowhere in T. -/
theorem clock_pure_l2 {ρ lam K B : ℝ} (hρ : 0<ρ) (hρ₁ : ρ^2≤1)
    (hK : 0≤K) {L : ℕ} (hL : 0<L) (hl : (2*(L:ℝ))≤lam)
    {C : ι→ι→V ι→ℝ} {f : V ι→ℝ}
    (hC : ∀ i j, smoothGrowth ρ (C i j)) (hf : smoothGrowth ρ f)
    (hcap : ∀ l≤2*L-1, ∀ x, splitBound (fun i (d : (Fin l→ι)×ι) => jet ρ d.1 (C i d.2) x)
      (K*(lam*(1/(2*(L:ℝ))))^l))
    (hF : ∀ l, 0<l → l≤2*L → scalarEnergy ρ l f≤B^2*lam^(2*l)) :
    (∫ x, ((clockStep ρ C)^[L] f x)^2 ∂gaussian ι)≤
      (B*(3*Real.exp 1*K*lam^2)^L)^2 := by
  have hN : (2*L-1)+1=2*L := by omega
  have hN' : (((2*L-1:ℕ):ℝ)+1)=2*(L:ℝ) := by exact_mod_cast hN
  have h := clock_iterated_energy hρ hρ₁ hK (N:=2*L-1) (m:=L) (k:=0) (by omega)
    (Or.inl hL) (hN'.symm ▸ hl) hC hf
    (fun l hn x=>by rw [hN']; exact hcap l hn x)
    (fun l he hn=>hF l he (by omega))
  simpa only [scalarEnergy_zero,mul_zero,pow_zero,mul_one] using h

end
end ColdStartV13.ClockPureSobolev
#print axioms ColdStartV13.ClockPureSobolev.clockStep_smoothGrowth
#print axioms ColdStartV13.ClockPureSobolev.clock_pure_l2
