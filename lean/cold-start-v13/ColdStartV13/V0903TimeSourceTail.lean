import ColdStartV13.SourceGaussianTails
import ColdStartV13.V0903TimeReadTail
import ColdStartV13.V0903UnitTimeLaw
import ColdStartV13.VisitLiteralColumnVelocity
import ColdStartV13.VisitFiniteGaussianProjection

namespace ColdStartV13.V0903TimeSourceTail
open Real MeasureTheory ProbabilityTheory Filter WithLp ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitMovingGainScore (readL)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos pairDensity)
open ColdStartV13.VisitChartContinuity (obs det_inverse)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open scoped Topology
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace n d
local notation "S" => State d n

private theorem read_jet (c : ℝ→Fin n→ℝ) {s : ℝ} (hc : ContDiffAt ℝ 1 c s) :
    ContDiffAt ℝ 1 (fun t=>readL (d:=d) (c t)) s := by
  let V := VisitLiteralColumnVelocity.liftColumnCLM n d
  let R : (X→L[ℝ]Y) ≃ₗᵢ[ℝ] (Y→L[ℝ]X) := ContinuousLinearMap.adjoint
  let P := prodₗᵢ (𝕜:=ℝ) (E:=S) (F:=X) (G:=X) ℝ
  have hV : ContDiffAt ℝ 1 (fun t=>lift (d:=d) (c t)) s := V.contDiff.contDiffAt.comp s hc
  have hR : ContDiffAt ℝ 1 (fun t=>(lift (d:=d) (c t)).adjoint) s :=
    R.toContinuousLinearEquiv.contDiff.contDiffAt.comp s hV
  have hS : ContDiffAt ℝ 1 (fun t=>((lift (d:=d) (c t)).adjoint).comp (snd ℝ X Y)) s :=
    hR.clm_comp contDiffAt_const
  have hP : ContDiffAt ℝ 1 (fun t=>(fst ℝ X Y).prod (((lift (d:=d) (c t)).adjoint).comp (snd ℝ X Y))) s :=
    P.toContinuousLinearEquiv.contDiff.contDiffAt.comp s (contDiffAt_const.prodMk hS)
  exact contDiffAt_const.clm_comp hP

/-- Uniform local two-sided Gaussian control of the *same* input likelihood
used by the physical time PDE. No time derivative of the frozen determinant
is taken; the old density's one-time envelope suffices. -/
theorem actual (C : S≃S) (hC : Differentiable ℝ C) (hi : Differentiable ℝ C.symm)
    {J : NNReal} (hJ : ∀z,‖fderiv ℝ C.symm z‖≤J)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hp : ∀x,0<k x)
    {K : ℝ} (hK : 0≤K) (hgrad : ∀x,‖fderiv ℝ (log ∘ k) x‖≤K*(1+‖x‖))
    (c : ℝ→Fin n→ℝ) {s : ℝ} (hc : ContDiffAt ℝ 1 c s)
    (hbase : TameRatio (obs C (raw k (c s))) 1) :
    let f := fun t=>obs C (raw k (c t))
    ∃ D>0,∃ a>0,∃ B>0,∃ b>0,∃ W≥0,∀ᶠ t in 𝓝 s,∀z,
      D*exp (-a*‖z‖^2)≤f t z ∧ f t z≤B*exp (-b*‖z‖^2) ∧
      |deriv (fun u=>f u z) t|≤W*(1+‖z‖)^2*(B*exp (-b*‖z‖^2)) := by
  intro f
  let A := fun z:S=>|(fderiv ℝ C.symm z).det| * pairDensity stdDensity (C.symm z)
  have hA (z) : 0<A z := mul_pos (abs_pos.mpr ((det_inverse hi hC z).1))
    (mul_pos (stdDensity_pos _) (stdDensity_pos _))
  have hLip : LipschitzWith J C.symm := lipschitzWith_of_nnnorm_fderiv_le hi (fun z=>hJ z)
  obtain ⟨_,U,L,b,a,_,hU,hL,hb,ha,_,up,lo,_⟩ := hbase
  let F := fun t z=>A z*k (readL (c t) (C.symm z))
  have hF : f=F := by funext t z;dsimp only [f,F,obs,A,raw];rw [mul_assoc]
  have eq (t) (z) : f t z=F t z := congrFun (congrFun hF t) z
  have up' : ∀z,F s z≤U*exp (-b*‖z‖^2) := fun z=>(eq s z) ▸ (up z)
  have lo' : ∀z,L*exp (-a*‖z‖^2)≤F s z := fun z=>(eq s z) ▸ (lo z)
  rw [hF]
  obtain ⟨B,hB,W,hW,D,hD,g,hg,h⟩ := V0903TimeReadTail.local_read k
    (hk.differentiable (by norm_num)) hp hK hgrad A hA C.symm hLip _ (read_jet c hc)
    hU hb hL ha up' lo'
  exact ⟨D,hD,g,hg,B,hB,b/2,by positivity,W,hW,h⟩


/-- Same two-sided Gaussian bounds in the strong form consumed by the
literal attached-window theorem. Continuous signed derivative in the old
coordinates follows from the explicit fixed chart likelihood, not from a
pointwise choice of versions. -/
theorem strong_jet (C : S≃S) (hC : ContDiff ℝ 2 C) (hi : ContDiff ℝ 2 C.symm)
    {J : NNReal} (hJ : ∀z,‖fderiv ℝ C.symm z‖≤J)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hp : ∀x,0<k x)
    {K : ℝ} (hK : 0≤K) (hgrad : ∀x,‖fderiv ℝ (log ∘ k) x‖≤K*(1+‖x‖))
    (c : ℝ→Fin n→ℝ) {s : ℝ} (hc : ContDiffAt ℝ 1 c s)
    (hbase : TameRatio (obs C (raw k (c s))) 1) :
    let f := fun t=>obs C (raw k (c t))
    let j := fun t z=>deriv (fun v=>f v z) t
    ∃L>0,∃U>0,∃H≥0,∃a>0,∃b>0,∀ᶠ t in 𝓝 s,Continuous (f t) ∧ Continuous (j t) ∧
      ∀z,HasDerivAt (fun v=>f v z) (j t z) t ∧ L*exp (-b*‖z‖^2)≤f t z ∧
        f t z≤U*exp (-a*‖z‖^2) ∧ ‖j t z‖≤H*exp (-a*‖z‖^2) := by
  intro f j
  obtain ⟨L,hL,b,hb,U,hU,a,ha,W,hW,env⟩ := actual C (hC.differentiable (by norm_num)) (hi.differentiable (by norm_num))
    hJ k hk hp hK hgrad c hc hbase
  obtain ⟨M,hM,poly⟩ := SourceGaussianTails.polynomial_absorbed_in_gaussian ha 2
  let weight := fun z:S=>|(fderiv ℝ C.symm z).det| * pairDensity stdDensity (C.symm z)
  have cy : Continuous weight := ((VisitFullArrayChart.determinant_C1.continuous.comp (hi.continuous_fderiv (by norm_num))).abs).mul
    ((VisitComplementDensity.pairDensity_contDiff _ VisitComplementDensity.stdDensity_contDiff).continuous.comp hi.continuous)
  let R := fun t=> readL (d:=d) (c t)
  have jetR := read_jet (d:=d) c hc
  have CF (t) : Continuous (f t) := by
    have cf := (R t).continuous.comp hi.continuous
    exact (cy.mul (hk.continuous.comp cf)).congr (fun z=>by simp only [f,weight,obs,raw,R,Pi.mul_apply,Function.comp_apply,mul_assoc])
  refine ⟨L,hL,U,hU,W*U*M,by positivity,a/2,half_pos ha,b,hb,?_⟩
  filter_upwards [env,jetR.eventually (by simp)] with t ht hrt
  let A := R t
  let B := deriv R t
  let Jt := fun z=>weight z*(fderiv ℝ k (A (C.symm z)) (B (C.symm z)))
  have dj (z:S) : HasDerivAt (fun v=>f v z) (Jt z) t := by
    have dR : HasDerivAt (fun v=>R v (C.symm z)) (B (C.symm z)) t := (apply ℝ (Joint X) (C.symm z)).hasFDerivAt.comp_hasDerivAt t
      (hrt.differentiableAt one_ne_zero).hasDerivAt
    have der := (((hk.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t dR).const_mul (weight z))
    exact der.congr_of_eventuallyEq (Eventually.of_forall (fun v=>by simp only [f,weight,obs,raw,R,Function.comp_apply,mul_assoc]))
  have cJt : Continuous Jt := cy.mul (((hk.continuous_fderiv (by norm_num)).comp (A.continuous.comp hi.continuous)).clm_apply
    (B.continuous.comp hi.continuous))
  refine ⟨CF t,cJt.congr (fun z=>(dj z).deriv.symm),?_⟩
  intro z
  obtain ⟨lo,up,dz⟩ := ht z
  have ez := exp_le_exp.mpr (by nlinarith only [mul_nonneg ha.le (sq_nonneg ‖z‖)] : -a*‖z‖^2≤-(a/2)*‖z‖^2)
  refine ⟨(dj z).differentiableAt.hasDerivAt,lo,up.trans (mul_le_mul_of_nonneg_left ez hU.le),?_⟩
  rw [Real.norm_eq_abs]
  refine dz.trans ?_
  calc
    _ = (W*U)*((1+‖z‖)^2*exp (-a*‖z‖^2)) := by ring
    _ ≤ (W*U)*(M*exp (-(a/2)*‖z‖^2)) := mul_le_mul_of_nonneg_left (poly ‖z‖ (norm_nonneg _)) (mul_nonneg hW hU.le)
    _ = _ := by ring

end
end ColdStartV13.V0903TimeSourceTail
#print axioms ColdStartV13.V0903TimeSourceTail.actual
