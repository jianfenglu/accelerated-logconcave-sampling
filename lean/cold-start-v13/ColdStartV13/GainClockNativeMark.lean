import ColdStartV13.GainClockSecondIntegrated
import ColdStartV13.GainClockSecond

/-! Identification of the finite Gaussian Sobolev energy with the
genuine second derivative of an autonomous physical clock observable. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Finset
namespace ColdStartV13.GainClockNativeMark
open ColdStartV13.GaussianSobolev ColdStartV13.GainClockJets ColdStartV13.GainClockSecond
open ColdStartV13.GainClockSecondEnergy ColdStartV13.GainClockGaussianQuadratic

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem basisDir_sum (v : V ι) : (∑ j, v j • basisDir j) = v := by
  apply PiLp.ext
  intro j
  change (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) j) (∑ i, v i • basisDir i) = v j
  rw [map_sum,sum_eq_single j]
  · simp [basisDir,EuclideanSpace.single]
  · intro i _ hi
    simp [basisDir,EuclideanSpace.single,Ne.symm hi]
  · simp

def mCoord (M : V ι→V ι→L[ℝ]V ι) (i j : ι) (w : V ι) : ℝ :=
  (M w (basisDir j)) i

def kCoord (M : V ι→V ι→L[ℝ]V ι) (Q : V ι→ℝ) (j : ι) (w : V ι) : ℝ :=
  fderiv ℝ Q w (M w (basisDir j))

set_option maxHeartbeats 1100000 in
theorem clockJet_two_native_mark (δ : ℝ) (M : V ι→V ι→L[ℝ]V ι) (S : V ι→V ι) (Q : V ι→ℝ)
    (hM : ∀ j, ContDiff ℝ 1 (fun w => M w (basisDir j))) (hQ : ContDiff ℝ 2 Q)
    (hS : ∀ w j, S w j = skewColDivergence (mCoord M) j w)
    (p : V ι×V ι) :
    clockJet (skewVelocity δ M (fun w => -S w)) (fun q => Q q.1) 2 p =
      δ^2 * mark (mCoord M) (kCoord M Q) p.1 p.2 := by
  let Vel := skewVelocity δ M (fun w => -S w)
  let k := kCoord M Q
  let m := mCoord M
  let π₁ := ContinuousLinearMap.fst ℝ (V ι) (V ι)
  let π₂ := ContinuousLinearMap.snd ℝ (V ι) (V ι)
  have hMQ (w g : V ι) (J : V ι→L[ℝ]ℝ) :
      J (M w g) = ∑ i, g i*J (M w (basisDir i)) := by
    nth_rw 1 [← basisDir_sum g]
    simp only [map_sum,map_smul,smul_eq_mul]
  have hfirst : clockJet Vel (fun q : V ι×V ι => Q q.1) 1 =
      fun p => δ * ∑ j, p.2 j*k j p.1 := by
    funext q
    have h := ((hQ.differentiable (by norm_num) q.1).hasFDerivAt.comp q π₁.hasFDerivAt).fderiv
    change fderiv ℝ (Q ∘ Prod.fst) q (δ • (M q.1 q.2,-S q.1)) = _
    rw [h,ContinuousLinearMap.comp_apply,map_smul,map_smul,smul_eq_mul]
    change δ * fderiv ℝ Q q.1 (M q.1 q.2) = _
    rw [hMQ]
    rfl
  have hk (j : ι) : ContDiff ℝ 1 (k j) :=
    (hQ.fderiv_right (m:=1) (by norm_num)).clm_apply (hM j)
  have hF (j : ι) : HasFDerivAt (fun q : V ι×V ι => q.2 j*k j q.1)
      (p.2 j • (fderiv ℝ (k j) p.1).comp π₁ +
        k j p.1 • (EuclideanSpace.proj j).comp π₂) p := by
    have h₁ := ((EuclideanSpace.proj j).hasFDerivAt.comp p π₂.hasFDerivAt)
    have h₂ := ((hk j).differentiable one_ne_zero p.1).hasFDerivAt.comp p π₁.hasFDerivAt
    exact h₁.mul h₂
  have hFD := HasFDerivAt.fun_sum (u:=univ) (fun j _ => hF j)
  change fderiv ℝ (clockJet Vel (fun q => Q q.1) 1) p (Vel p) = _
  rw [hfirst, (hFD.const_mul δ).fderiv]
  have hmixed (i j : ι) : fderiv ℝ (k j) p.1 (M p.1 (basisDir i)) =
      mixedCoeff m k p.1 i j := by
    unfold mixedCoeff
    nth_rw 1 [← basisDir_sum (M p.1 (basisDir i))]
    simp only [m,mCoord,map_sum,map_smul,smul_eq_mul,partialD]
  simp only [smul_apply,_root_.sum_apply,add_apply,ContinuousLinearMap.comp_apply,Vel,skewVelocity,
    map_smul,smul_eq_mul,π₁,π₂,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',
    map_neg,EuclideanSpace.coe_proj]
  have hMQ' (j : ι) : fderiv ℝ (k j) p.1 (M p.1 p.2) =
      ∑ i, p.2 i*mixedCoeff m k p.1 i j := by
    simpa only [hmixed] using hMQ p.1 p.2 (fderiv ℝ (k j) p.1)
  simp_rw [hMQ',hS]
  unfold mark drift
  simp only [row_eq]
  have hswap : (∑ j, p.2 j * ∑ i, p.2 i * mixedCoeff m k p.1 i j) =
      ∑ i, p.2 i * ∑ j, mixedCoeff m k p.1 i j * p.2 j := by
    simp_rw [mul_sum]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun i j => p.2 i*(mixedCoeff m k p.1 i j*p.2 j))]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    ring
  simp only [sum_add_distrib,mul_neg,sum_neg_distrib,pow_two]
  rw [hswap]
  unfold m k
  ring

end
end ColdStartV13.GainClockNativeMark
