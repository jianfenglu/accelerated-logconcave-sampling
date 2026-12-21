import ColdStartV13.ClockProductRows

/-! Arbitrary-order weighted singleton-split multiplication on
the Gaussian Sobolev spaces, the frozen clock C-row case of
Appendix A. -/
namespace ColdStartV13.ClockWeightedProduct
open MeasureTheory Finset
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.ClockProductRows ColdStartV13.ClockDivergenceSobolev ColdStartV13.CumulantMajorant
open private ColdStartV13.ClockProductRows.jet_smooth ColdStartV13.ClockProductRows.term_eval_sum
  ColdStartV13.ClockProductRows.allocation_pointwise_energy from ColdStartV13.ClockProductRows
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "sm∞" => ((⊤ : ENat) : WithTop ENat)

omit [Fintype ι] [DecidableEq ι] in
private theorem allocation_index_sum {β : Type*} [AddCommMonoid β] (n : ℕ)
    (f : Allocation ι n→β) :
    (∑ i : Fin ((allocations (ι:=ι) n).length),f ((allocations n).get i)) =
      ((allocations n).map f).sum := by
  rw [← List.sum_ofFn]
  rw [List.ofFn_comp']
  have h : List.ofFn (allocations (ι:=ι) n).get = allocations n := List.ofFn_getElem
  rw [h]

open private ColdStartV13.GaussianSobolevGrowth.growth_finset_sum
  from ColdStartV13.GaussianSobolevGrowth

private theorem term_square_integrable {m : Type*} [Fintype m] (ρ : ℝ)
    {n : ℕ} (p : Allocation ι n) (d : Fin n→ι) (A : m→V ι→ℝ) (C : m→ι→V ι→ℝ) (j : ι)
    (hA : ∀ k,ContDiff ℝ sm∞ (A k)) (hC : ∀ k j,ContDiff ℝ sm∞ (C k j))
    (hAg : ∀ (l : Fin p.left→ι) k,PolyGrowth (jet ρ l (A k)))
    (hCg : ∀ (r : Fin p.right→ι) k j,PolyGrowth (jet ρ r (C k j))) :
    Integrable (fun x => (contractedTerm ρ d A C j p x)^2) (gaussian ι) := by
  let f := contractedTerm ρ d A C j p
  have hc : Continuous f := continuous_finsetSum _ (fun k _ =>
    ((ColdStartV13.ClockProductRows.jet_smooth ρ _ _ (hA k)).continuous).mul (ColdStartV13.ClockProductRows.jet_smooth ρ _ _ (hC k j)).continuous)
  have hg : PolyGrowth f := ColdStartV13.GaussianSobolevGrowth.growth_finset_sum _ _ (fun k _ =>
    (hAg _ k).mul (hCg _ k j))
  exact (show PolyGrowth (fun x=>f x*f x) from hg.mul hg).integrable (hc.mul hc).measurable |>.congr
    (ae_of_all _ (fun _ => (pow_two _).symm))

private theorem allocation_integrated_energy {m : Type*} [Fintype m] (ρ : ℝ)
    {n : ℕ} (p : Allocation ι n) (A : m→V ι→ℝ) (C : m→ι→V ι→ℝ)
    (hA : ∀ k,ContDiff ℝ sm∞ (A k)) (hC : ∀ k j,ContDiff ℝ sm∞ (C k j))
    (hAg : ∀ (l : Fin p.left→ι) k,PolyGrowth (jet ρ l (A k)))
    (hCg : ∀ (r : Fin p.right→ι) k j,PolyGrowth (jet ρ r (C k j)))
    {c : ℝ} (hc : 0≤c)
    (hCap : ∀ x, splitBound (fun k (d : (Fin p.right→ι)×ι) => jet ρ d.1 (C k d.2) x) c) :
    (∑ j,∑ d : Fin n→ι, ∫ x,(contractedTerm ρ d A C j p x)^2 ∂gaussian ι) ≤
      c^2*∑ k, scalarEnergy ρ p.left (A k) := by
  have hA2 (l : Fin p.left→ι) (k : m) :
      Integrable (fun x=>(jet ρ l (A k) x)^2) (gaussian ι) := by
    have h := (hAg l k).mul (hAg l k)
    exact h.integrable (((ColdStartV13.ClockProductRows.jet_smooth ρ l _ (hA k)).continuous).mul
       (ColdStartV13.ClockProductRows.jet_smooth ρ l _ (hA k)).continuous).measurable |>.congr (ae_of_all _ (fun _ => (pow_two _).symm))
  have hterm (j : ι) (d : Fin n→ι) := term_square_integrable ρ p d A C j hA hC hAg hCg
  unfold scalarEnergy
  have hL (j : ι) := integral_finsetSum (univ : Finset (Fin n→ι)) (fun d _=>hterm j d)
  have hR (k : m) := integral_finsetSum (univ : Finset (Fin p.left→ι)) (fun l _=>hA2 l k)
  have hJ : (∑ j,∑ d : Fin n→ι, ∫ x,(contractedTerm ρ d A C j p x)^2 ∂gaussian ι) =
      ∑ j, ∫ x, ∑ d : Fin n→ι, (contractedTerm ρ d A C j p x)^2 ∂gaussian ι :=
    sum_congr rfl (fun j _=> (hL j).symm)
  have hK : (∑ k,∑ l : Fin p.left→ι, ∫ x,(jet ρ l (A k) x)^2 ∂gaussian ι) =
      ∑ k, ∫ x, ∑ l : Fin p.left→ι, (jet ρ l (A k) x)^2 ∂gaussian ι :=
    sum_congr rfl (fun k _=> (hR k).symm)
  change _ ≤ c^2*∑ k,∑ l : Fin p.left→ι, ∫ x,(jet ρ l (A k) x)^2 ∂gaussian ι
  rw [hJ,hK]
  rw [← integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun d _=>hterm j d)),
    ← integral_finsetSum _ (fun k _=>integrable_finsetSum _ (fun l _=>hA2 l k)),← integral_const_mul]
  apply integral_mono (integrable_finsetSum _ (fun j _=>integrable_finsetSum _ (fun d _=>hterm j d)))
    ((integrable_finsetSum _ (fun k _=>integrable_finsetSum _ (fun l _=>hA2 l k))).const_mul _)
  intro x
  exact ColdStartV13.ClockProductRows.allocation_pointwise_energy ρ p A C x hc (hCap x)

private theorem weight_cauchy {I : Type*} [Fintype I] (f w : I→ℝ) (hw : ∀ i,0<w i) :
    (∑ i,f i)^2 ≤ (∑ i,w i)*(∑ i,(f i)^2/w i) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _=>(hw i).le)
    (fun i _=>div_nonneg (sq_nonneg _) (hw i).le)
  intro i _
  rw [mul_div_cancel₀ _ (hw i).ne']

/-- Derivative-graded, dimension-free product bound. Without the
geometric weighting, paying 2^n for each Leibniz product would cost
exponentially in the square of the clock derivative order. -/
theorem contracted_weighted_energy {m : Type*} [Fintype m] (ρ : ℝ) (n : ℕ)
    (A : m→V ι→ℝ) (C : m→ι→V ι→ℝ)
    (hA : ∀ k,ContDiff ℝ sm∞ (A k)) (hC : ∀ k j,ContDiff ℝ sm∞ (C k j))
    (hAg : ∀ (l : ℕ) (d : Fin l→ι) k, PolyGrowth (jet ρ d (A k)))
    (hCg : ∀ (l : ℕ) (d : Fin l→ι) k j, PolyGrowth (jet ρ d (C k j)))
    {B K lam q : ℝ} (hK : 0≤K) (hlam : 0<lam) (hq : 0<q)
    (hAE : ∀ l≤n, (∑ k,scalarEnergy ρ l (A k))≤ B^2*lam^(2*l))
    (hCap : ∀ l≤n, ∀ x, splitBound (fun k (d : (Fin l→ι)×ι) => jet ρ d.1 (C k d.2) x)
      (K*(lam*q)^l)) :
    rowEnergy ρ n (contracted A C) ≤ B^2*K^2*lam^(2*n)*(1+q)^(2*n) := by
  let P := fun i : Fin ((allocations (ι:=ι) n).length) => (allocations n).get i
  let w := fun i => q^(P i).right
  let c := fun i => K*(lam*q)^(P i).right
  let T := fun i (j : ι) (d : Fin n→ι) => contractedTerm ρ d A C j (P i)
  have hw (i) : 0<w i := pow_pos hq _
  have hws : (∑ i,w i)=(1+q)^n :=
    (allocation_index_sum n (fun p => q^p.right)).trans (allocations_weight n q)
  have hx (j : ι) (d : Fin n→ι) (x : V ι) :
      jet ρ d (contracted A C j) x= ∑ i,T i j d x := by
    rw [contracted_jet ρ n d A C hA hC j,ColdStartV13.ClockProductRows.term_eval_sum]
    exact (allocation_index_sum n (fun p => contractedTerm ρ d A C j p x)).symm
  have hI (i) (j : ι) (d : Fin n→ι) : Integrable (fun x=>(T i j d x)^2) (gaussian ι) :=
    term_square_integrable ρ (P i) d A C j hA hC (hAg _) (hCg _)
  have hSq (j : ι) (d : Fin n→ι) :
      Integrable (fun x => (jet ρ d (contracted A C j) x)^2) (gaussian ι) := by
    have hCc : ContDiff ℝ sm∞ (contracted A C j) :=
      ContDiff.sum (fun k _ => (hA k).mul (hC k j))
    have hcc := (ColdStartV13.ClockProductRows.jet_smooth ρ d _ hCc).continuous
    have hgg : PolyGrowth (jet ρ d (contracted A C j)) := by
      have he : jet ρ d (contracted A C j)=fun x=>∑ i,T i j d x := funext (hx j d)
      rw [he]
      apply ColdStartV13.GaussianSobolevGrowth.growth_finset_sum
      intro i _
      unfold T contractedTerm term
      exact ColdStartV13.GaussianSobolevGrowth.growth_finset_sum _ _ (fun k _=>
        (hAg _ _ k).mul (hCg _ _ k j))
    exact (hgg.mul hgg).integrable (hcc.mul hcc).measurable |>.congr
      (ae_of_all _ (fun _ => (pow_two _).symm))
  have hW (j : ι) (d : Fin n→ι) :
      (∫ x,(jet ρ d (contracted A C j) x)^2 ∂gaussian ι) ≤
        (∑ i,w i) * ∑ i,(∫ x,(T i j d x)^2 ∂gaussian ι)/w i := by
    have hi (i) : Integrable (fun x=>(T i j d x)^2/w i) (gaussian ι) := (hI i j d).div_const _
    have hEq (i) := integral_div (f:=fun x=>(T i j d x)^2) (μ:=gaussian ι) (w i)
    simp only [← hEq]
    rw [← integral_finsetSum _ (fun i _=>hi i),← integral_const_mul]
    exact integral_mono (hSq j d)
      ((integrable_finsetSum _ (fun i _=>hi i)).const_mul _) fun x => by
        rw [hx]
        exact weight_cauchy _ _ hw
  have hEach (i) :
      (∑ j,∑ d : Fin n→ι, ∫ x,(T i j d x)^2 ∂gaussian ι) ≤
        B^2*K^2*lam^(2*n)*(w i)^2 := by
    have hP := (P i).length_eq
    have hl : (P i).left≤n := by omega
    have hr : (P i).right≤n := by omega
    have H := allocation_integrated_energy ρ (P i) A C hA hC (hAg _) (hCg _)
      (show 0≤c i from mul_nonneg hK (pow_nonneg (mul_nonneg hlam.le hq.le) _)) (hCap _ hr)
    have HH := H.trans (mul_le_mul_of_nonneg_left (hAE _ hl) (sq_nonneg (c i)))
    refine HH.trans_eq ?_
    dsimp only [c,w]
    have hlin : 2*(P i).right+2*(P i).left=2*n := by omega
    have hb : ((lam*q)^(P i).right)^2=lam^(2*(P i).right)*q^(2*(P i).right) := by
      simp only [mul_pow,← pow_mul]
      rw [mul_comm (P i).right 2]
    have hq' : (q^(P i).right)^2=q^(2*(P i).right) := by
      rw [← pow_mul,mul_comm (P i).right 2]
    rw [mul_pow,hb,hq']
    rw [show lam^(2*n)=lam^(2*(P i).right)*lam^(2*(P i).left) by rw [← pow_add,hlin]]
    ring
  unfold rowEnergy scalarEnergy
  change (∑ j,∑ d : Fin n→ι, ∫ x,(jet ρ d (contracted A C j) x)^2 ∂gaussian ι) ≤ _
  calc
    _ ≤ ∑ j, ∑ d : Fin n→ι,(∑ i,w i)*∑ i,(∫ x,(T i j d x)^2 ∂gaussian ι)/w i :=
      sum_le_sum (fun j _=>sum_le_sum (fun d _=>hW j d))
    _ = (∑ i,w i)*∑ i,(∑ j,∑ d : Fin n→ι,∫ x,(T i j d x)^2 ∂gaussian ι)/w i := by
      simp only [← mul_sum,sum_div]
      congr 1
      let F := fun (j : ι) (d : Fin n→ι) i =>
        (∫ x,(T i j d x)^2 ∂gaussian ι)/w i
      change (∑ j,∑ d,∑ i,F j d i)=∑ i,∑ j,∑ d,F j d i
      calc
        _ = ∑ j,∑ i,∑ d,F j d i := sum_congr rfl (fun j _=>sum_comm)
        _ = _ := sum_comm
    _ ≤ (∑ i,w i)*∑ i,(B^2*K^2*lam^(2*n)*(w i)^2)/w i := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum (fun i _=>div_le_div_of_nonneg_right (hEach i) (hw i).le))
        (sum_nonneg (fun i _=>(hw i).le))
    _ = _ := by
      have hcancel (i) : (B^2*K^2*lam^(2*n)*(w i)^2)/w i =
          (B^2*K^2*lam^(2*n))*(w i) := by field_simp [(hw i).ne']
      simp_rw [hcancel,← mul_sum,hws]
      rw [pow_mul']
      ring

end
end ColdStartV13.ClockWeightedProduct
#print axioms ColdStartV13.ClockWeightedProduct.contracted_weighted_energy
