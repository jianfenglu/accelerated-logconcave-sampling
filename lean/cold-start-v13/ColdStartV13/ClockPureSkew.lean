import ColdStartV13.ClockPureSobolev
import ColdStartV13.GainClockJets
import ColdStartV13.ImplicitRowStarCML

/-! Pointwise antisymmetric cancellation and the stationary
clock derivative resulting from the frozen pure Sobolev recurrence. -/
namespace ColdStartV13.ClockPureSkew
open MeasureTheory Finset Set
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.ClockProductRows ColdStartV13.ClockPureSobolev ColdStartV13.ClockDivergenceSobolev
open ColdStartV13.CumulantMajorant ColdStartV13.GainClockJets
open private ColdStartV13.GaussianSobolev.partial_swap from ColdStartV13.GaussianSobolev
open private ColdStartV13.ImplicitRowStarCML.basisDir_sum from ColdStartV13.ImplicitRowStarCML
open private ColdStartV13.GaussianSobolevGrowth.partial_const_mul from ColdStartV13.GaussianSobolevGrowth
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "sm∞" => ((⊤ : ENat) : WithTop ENat)

private theorem adjoint_sum {m : Type*} [Fintype m] (j : ι)
    (f : m→V ι→ℝ) (x : V ι) (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    adjoint j (fun y=>∑ i,f i y) x=∑ i,adjoint j (f i) x := by
  have he : (fun y=>∑ i,f i y)=∑ i,f i := by
    funext y
    simp only [Finset.sum_apply]
  unfold adjoint partialD
  rw [he,Finset.sum_apply,fderiv_sum (fun i _=>hf i)]
  simp only [_root_.sum_apply,mul_sum,sum_sub_distrib]

private theorem skew_cancel (C : ι→ι→V ι→ℝ) (x : V ι) (f : V ι→ℝ) (hf : ContDiff ℝ 2 f)
    (hsk : ∀ i j,C i j x= -C j i x) :
    (∑ i,∑ j,C i j x*partialD j (partialD i f) x)=0 := by
  let B : ℝ := ∑ i,∑ j,C i j x*partialD j (partialD i f) x
  have h : B = -B := by
    conv_lhs => unfold B; rw [sum_comm]
    unfold B
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    rw [hsk j i,ColdStartV13.GaussianSobolev.partial_swap hf i j]
    ring
  change B=0
  linarith only [h]

/-- The Hessian term in δρ((∇P)C) vanishes pointwise under exact
antisymmetry. Thus the frozen recurrence equals the true
directional derivative if C has the displayed Gaussian divergence. -/
theorem skew_step_eq_lie (ρ : ℝ) (C : ι→ι→V ι→ℝ) (S : V ι→V ι) (f : V ι→ℝ)
    (hC : ∀ i j,Differentiable ℝ (C i j)) (hf : ContDiff ℝ 2 f)
    (hsk : ∀ x i j,C i j x= -C j i x)
    (hS : ∀ x i,S x i=ρ^2*divergence (C i) x) :
    clockStep ρ C f = clockLie S f := by
  funext x
  have hsd (i : ι) : Differentiable ℝ (sd ρ i f) :=
    (contDiff_const.mul ((hf.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const) :
      ContDiff ℝ 1 (sd ρ i f)).differentiable_one
  have hComm (i : ι) := divergence_mul_test (C i) (sd ρ i f) x
    (fun j=> hC i j x) (hsd i x)
  have hExp : divergence (contracted (fun i=>sd ρ i f) C) x =
      ∑ i,divergence (fun j y=>C i j y*sd ρ i f y) x := by
    have he (j : ι) : contracted (fun i=>sd ρ i f) C j =
        fun x => ∑ i,C i j x*sd ρ i f x := by
      funext x
      simp only [contracted,mul_comm]
    unfold divergence
    simp_rw [he]
    calc
      _ = ∑ j, ∑ i, adjoint j (fun y=>C i j y*sd ρ i f y) x := by
        apply sum_congr rfl
        intro j _
        exact adjoint_sum j _ x (fun i=>(hC i j x).mul (hsd i x))
      _ = _ := sum_comm
  have hc (i j : ι) :
      partialD j (sd ρ i f) x= ρ*partialD j (partialD i f) x :=
    ColdStartV13.GaussianSobolevGrowth.partial_const_mul j x
      (((hf.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const :
        ContDiff ℝ 1 (partialD i f)).differentiable_one x) ρ
  have hzero : (∑ i,∑ j,C i j x*partialD j (sd ρ i f) x)=0 := by
    simp_rw [hc,mul_left_comm (C _ _ x) ρ,← mul_sum,skew_cancel C x f hf (hsk x),mul_zero]
  have hEval : clockLie S f x=∑ i,S x i*partialD i f x := by
    unfold clockLie
    conv_lhs => rw [← ColdStartV13.ImplicitRowStarCML.basisDir_sum (S x)]
    simp only [map_sum,map_smul,partialD,smul_eq_mul]
  have ht (i : ι) := (eq_sub_of_add_eq (hComm i).symm)
  unfold clockStep
  rw [hExp]
  simp_rw [ht,sum_sub_distrib,hzero,sub_zero,mul_sum,hEval,hS,sd]
  apply sum_congr rfl
  intro i _
  ring

theorem clock_iterate_eq_jet (ρ : ℝ) (hρ : 0<ρ) (C : ι→ι→V ι→ℝ) (S : V ι→V ι)
    (f : V ι→ℝ) (hf : smoothGrowth ρ f)
    (hC : ∀ i j,smoothGrowth ρ (C i j))
    (hsk : ∀ x i j,C i j x= -C j i x)
    (hS : ∀ x i,S x i=ρ^2*divergence (C i) x) (n : ℕ) :
    (clockStep ρ C)^[n] f=clockJet S f n := by
  have hG (n : ℕ) : smoothGrowth ρ ((clockStep ρ C)^[n] f) := by
    induction n with
    | zero => exact hf
    | succ n ih => rw [Function.iterate_succ_apply']; exact clockStep_smoothGrowth hρ hC ih
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',skew_step_eq_lie ρ C S _ (fun i j=>(hC i j).1.differentiable (by simp))
      ((hG n).1.of_le (by simp)) hsk hS,ih]
    rfl


/-- Evaluated at any true Gaussian-stationary clock time, the
frozen skew recurrence is precisely the L-th derivative of the
observable. This formulation leaves only the physical coefficient
split cap, not an assumed analytic clock regularity estimate. -/
theorem stationary_clock_pure_l2 {ρ lam K B : ℝ} (hρ : 0<ρ) (hρ₁ : ρ^2≤1)
    (hK : 0≤K) {L : ℕ} (hL : 0<L) (hl : (2*(L:ℝ))≤lam)
    {C : ι→ι→V ι→ℝ} {f : V ι→ℝ} (Ψ : ℝ→V ι→V ι) (S : V ι→V ι)
    (hC : ∀ i j,smoothGrowth ρ (C i j)) (hf : smoothGrowth ρ f)
    (hsk : ∀ x i j,C i j x= -C j i x)
    (hS : ∀ x i,S x i=ρ^2*divergence (C i) x)
    (hSC : ContDiff ℝ ((L-1:ℕ):WithTop ℕ∞) S)
    (hΨ : ∀ t ∈ Icc (0:ℝ) 1, ∀ p, HasDerivAt (fun q => Ψ q p) (S (Ψ t p)) t)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, Measure.map (Ψ t) (gaussian ι) = gaussian ι)
    (hcap : ∀ l≤2*L-1, ∀ x, splitBound (fun i (d : (Fin l→ι)×ι) => jet ρ d.1 (C i d.2) x)
      (K*(lam*(1/(2*(L:ℝ))))^l))
    (hF : ∀ l, 0<l → l≤2*L → scalarEnergy ρ l f≤B^2*lam^(2*l))
    {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    (∫ x, (iteratedDerivWithin L (fun t=>f (Ψ t x)) (Icc (0:ℝ) 1) u)^2 ∂gaussian ι)≤
      (B*(3*Real.exp 1*K*lam^2)^L)^2 := by
  have hF' : ContDiff ℝ (L:WithTop ℕ∞) f := hf.1.of_le (by simp)
  have h := clockJet_square_of_invariant S f (gaussian ι) zero_lt_one Ψ hΨ hm L hSC hF' hu
  simp only [Real.norm_eq_abs,sq_abs] at h
  rw [h, ← clock_iterate_eq_jet ρ hρ C S f hf hC hsk hS L]
  exact clock_pure_l2 hρ hρ₁ hK hL hl hC hf hcap hF

end
end ColdStartV13.ClockPureSkew
#print axioms ColdStartV13.ClockPureSkew.skew_step_eq_lie
#print axioms ColdStartV13.ClockPureSkew.clock_iterate_eq_jet
#print axioms ColdStartV13.ClockPureSkew.stationary_clock_pure_l2
