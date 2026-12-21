import ColdStartV13.VisitStackActualRootPrice
import ColdStartV13.VisitFreshChartControls
import ColdStartV13.VisitInitialEntropyScoreDot
import ColdStartV13.VisitHardPolynomialInputs

/-! Native initial mixed multiplier at a fixed retained root coordinate.
It is the vertical derivative of the actual inverse momentum chart, with
the manuscript's length factor. Smoothness and the bounded multiplier
are derived from the real collocation chart, not imposed in Regular. -/
namespace ColdStartV13.VisitGainTimeInitialSideMultiplier
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.VisitInitialPhysicalCotangent (initial_is_b)
open ColdStartV13.VisitInitialEntropyScoreDot (lift_vertical)
open ColdStartV13.VisitFreshOutputEnergy (liftMap norm_liftMap)
open ColdStartV13.VisitFreshChartControls (initial_control)
open ColdStartV13.VisitHardPolynomialInputs (C1Poly)
open ColdStartV13.VisitStackPriceCalculus (Priced)
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.ScheduledComparisonLaw
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X
local notation "Op" => X→L[ℝ]X

def multiplier (D : X→X≃X) (s : ℝ) (w : X) (x : X) : Op :=
  s • (fderiv ℝ (fun y : S=>(D y.1).symm y.2) (x,w)).comp (inr ℝ X X)

theorem linear_read (D : X→X≃X) (hI : ContDiff ℝ 3 (fun y : S=>(D y.1).symm y.2))
    (s : ℝ) (x w v : X) :
    multiplier D s w x v=s • fderiv ℝ (D x).symm w v := by
  let G : S→X := fun y=>(D y.1).symm y.2
  have hG : DifferentiableAt ℝ G (x,w) := hI.differentiable (by norm_num) _
  have h := (hG.hasFDerivAt.comp w (hasFDerivAt_prodMk_right (𝕜:=ℝ) x w)).fderiv
  change fderiv ℝ (D x).symm w=(fderiv ℝ G (x,w)).comp (inr ℝ X X) at h
  exact congrArg (fun K : Op=>s • K v) h.symm

theorem smooth_growth (D : X→X≃X) {s : ℝ} (_hs : 0≤s) (w : X)
    (hI : ContDiff ℝ 3 (fun y : S=>(D y.1).symm y.2))
    (hP : Priced (fun y : S=>(D y.1).symm y.2))
    (hN : ∀x,‖multiplier D s w x‖≤1) :
    ContDiff ℝ 2 (multiplier D s w) ∧ C1Poly (multiplier D s w) := by
  let G : S→X := fun y=>(D y.1).symm y.2
  let Q : (S→L[ℝ]X)→L[ℝ]Op := s • (compL ℝ X S X).flip (inr ℝ X X)
  let A : X→S := fun x=>(x,w)
  have hA : ContDiff ℝ 2 A := contDiff_id.prodMk contDiff_const
  have hG : ContDiff ℝ 2 (fderiv ℝ G) := hI.fderiv_right (m:=2) (by norm_num)
  have hC : ContDiff ℝ 2 (multiplier D s w) := Q.contDiff.comp (hG.comp hA)
  obtain ⟨M,hM⟩ := hP.bound (hI.of_le (by norm_num))
  refine ⟨hC,hC.of_le (by norm_num),⟨1,zero_le_one,0,?_⟩,⟨‖Q‖*(M:ℝ),by positivity,0,?_⟩⟩
  · intro x
    simpa only [pow_zero,mul_one] using hN x
  · intro x
    have hd : fderiv ℝ (multiplier D s w) x=
        Q.comp ((fderiv ℝ (fderiv ℝ G) (x,w)).comp (inl ℝ X X)) :=
      (Q.hasFDerivAt.comp x
        ((hG.differentiable (by norm_num) (x,w)).hasFDerivAt.comp x
          (hasFDerivAt_prodMk_left (𝕜:=ℝ) x w))).fderiv
    have hL : ‖inl ℝ X X‖≤1 := norm_inl_le_one ℝ X X
    rw [hd,pow_zero,mul_one]
    exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      ((opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_right (hM (x,w)) (norm_nonneg _)).trans
        (mul_le_of_le_one_right M.coe_nonneg hL))) (norm_nonneg Q))

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) :
    ∃ D : X→X≃X, (∀x z,D x z=B C.frame t x z) ∧
      ContDiff ℝ 3 (fun y : S=>D y.1 y.2) ∧
      ContDiff ℝ 3 (fun y : S=>(D y.1).symm y.2) ∧
      ∀ s∈Icc (0:ℝ) (1/16),∀ w : X,
        ContDiff ℝ 2 (multiplier D s w) ∧ C1Poly (multiplier D s w) ∧
        (∀x,‖multiplier D s w x‖≤1) ∧
        ∀ x v : X,multiplier D s w x v=
          s • (liftMap (fun y : S=>D y.1 y.2) (x,(D x).symm w) (0,v)).2 := by
  have hA : 90≤C.A := by have := C.hA; omega
  have hv : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  obtain ⟨D,hD,_,hS,hI,_,hP⟩ := actual_initial_momentum_diffeomorphism_three_price
    (depth:=0) hA C.k16 (show C.k=2^C.s from rfl) C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode (2*t) hv
  have hB (x z : X) : D x z=B C.frame t x z :=
    (hD x z).trans (initial_is_b C.frame C.p1 t x z)
  let θ (x : X) : X≃ᵐX :=
    ⟨D x,((hS.continuous.comp (continuous_const.prodMk continuous_id)).measurable),
      ((hI.continuous.comp (continuous_const.prodMk continuous_id)).measurable)⟩
  obtain ⟨_,hChart⟩ := initial_control hA C.k16 (show C.k=2^C.s from rfl) C.cut C.hk C.hsc C.hU
    C.hlip C.x₀ C.hmode (2*t) hv θ hD
  refine ⟨D,hB,hS,hI,?_⟩
  intro s hs w
  let ψ : S→X := fun y=>D y.1 y.2
  have hRead (x v : X) : multiplier D s w x v=
      s • (liftMap ψ (x,(D x).symm w) (0,v)).2 := by
    have h := lift_vertical D (hS.differentiable (by norm_num)) (hI.differentiable (by norm_num))
      x ((D x).symm w) v
    rw [Equiv.apply_symm_apply] at h
    rw [linear_read D hI s x w v,h]
  have hn (x : X) : ‖multiplier D s w x‖≤1 := by
    apply opNorm_le_bound _ zero_le_one
    intro v
    have h := hChart (x,(D x).symm w)
    have hL := norm_liftMap ψ (x,(D x).symm w) h.2.2 h.2.1
    rw [hRead x v,norm_smul,Real.norm_of_nonneg hs.1]
    calc
      _ ≤ s * ‖liftMap ψ (x,(D x).symm w) (0,v)‖ :=
        mul_le_mul_of_nonneg_left (norm_snd_le _) hs.1
      _ ≤ s * (8 * ‖v‖) := by
        apply mul_le_mul_of_nonneg_left _ hs.1
        have h' := ((liftMap ψ (x,(D x).symm w)).le_opNorm (0,v)).trans
          (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
        simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg v)] using h'
      _ = (s*8) * ‖v‖ := by ring
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (by linarith only [hs.2]) (norm_nonneg v)
  exact ⟨(smooth_growth D hs.1 w hI hP hn).1,(smooth_growth D hs.1 w hI hP hn).2,hn,hRead⟩

#print axioms linear_read
#print axioms smooth_growth
#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialSideMultiplier
