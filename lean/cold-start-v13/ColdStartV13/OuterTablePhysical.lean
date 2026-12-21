import ColdStartV13.OuterTableColumnBridges
import ColdStartV13.WarmClockCurvatureEnergy

/-! Source row consumers. The positive-time OU estimate is an explicit
input to the assembly, with the stored source score and column variables.
Neither residual-table estimates nor entropy aggregation are assumed. -/
namespace ColdStartV13.OuterTablePhysical
open Set MeasureTheory ProbabilityTheory Finset Filter InnerProductSpace
open ColdStartV13.OuterTableColumns
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GainHeatCurvatureMixing ColdStartV13.GainHeatObservationTails
open ColdStartV13.GainHeatTiltLaw ColdStartV13.GainHeatTilt ColdStartV13.GaussianObservation
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.GaussianConvolution
open ColdStartV13.GainActualForwardClock
open ColdStartV13.WarmFreshFactor ColdStartV13.WarmClockFibre ColdStartV13.WarmFibreTail
open ColdStartV13.WarmClockCurvatureEnergy ColdStartV13.RetainedWarmLikelihood
open scoped ENNReal NNReal InnerProduct ContDiff
noncomputable section

section Scalar
variable {I : Type*} [Fintype I]
local notation "X" => V I

/-- The momentum component of the source clock velocity, with whatever
scalar multiple of the actual clock coefficient is being priced. In
particular δ may include the g² from the weighted local pairing. -/
def sourceMomentum (U : X→ℝ) (a r k s δ : ℝ) (x : X) (A : X→X) (w : X) : X :=
  let F := scaledPotential U a
  let μ := gibbs F
  δ • (meanForce μ F r x - meanForce μ F (r*s) (shiftedCenter x r k (A w)))

set_option maxHeartbeats 950000 in
theorem physical_axis_source_price {U : X→ℝ} {κ a r k s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hs : 0<s) (hvar : s^2+k^2=1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀ x,U x₀≤U x) (x v : X) (δ : ℝ)
    (A : X→X) (hmA : Measurable A)
    (hA : (stdGaussian X).map A = (linearObservationJoint (gibbs (scaledPotential U a)) x r k s).fst) :
    (∫⁻ w, ENNReal.ofReal ((inner ℝ v (sourceMomentum U a r k s δ x A w))^2) ∂stdGaussian X) ≤
      ENNReal.ofReal (δ^2*(a*r^2)*smoothHessian (gibbs (scaledPotential U a)) r x v v) := by
  let Γ := stdGaussian X
  let F := scaledPotential U a
  let μ := gibbs F
  let Q := fun z => meanForce μ F (r*s) (shiftedCenter x r k z)
  have hμZ := scaled_integrable ha (gibbs_integrable_of_mode
    (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hμZ
  have hs1 : s≤1 := by nlinarith only [hvar,sq_nonneg k,hs]
  let a₀ : NNReal := ⟨a,ha.le⟩
  have hLipF : LipschitzWith a₀ (meanForce μ F (r*s)) :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode (r*s) (mul_pos hr hs)
      ((mul_le_of_le_one_right hr.le hs1).trans hr1)
  let c₀ : NNReal := ⟨|r*k|,abs_nonneg _⟩
  have hY : LipschitzWith c₀ (shiftedCenter x r k) := by
    refine LipschitzWith.of_dist_le_mul fun u w => ?_
    rw [dist_eq_norm,dist_eq_norm]
    change ‖x+(r*k) • u-(x+(r*k) • w)‖ ≤ |r*k| *‖u-w‖
    rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs]
  have hQ : MemLp Q 2 (Γ.map A) := by
    rw [hA,(gain_tilted_observation_eq_gibbs μ x hr hs hvar).1]
    exact gain_tilted_observation_lipschitz_memLp μ x hr hs hvar (hLipF.comp hY)
  have hD : MemLp (sourceMomentum U a r k s δ x A) 2 Γ :=
    ((memLp_const (meanForce μ F r x)).sub (hQ.comp_of_map hmA.aemeasurable)).const_smul δ
  have hV : MemLp (fun w => inner ℝ v (sourceMomentum U a r k s δ x A w)) 2 Γ :=
    MemLp.const_inner v hD
  have hSq := (memLp_two_iff_integrable_sq hV.aestronglyMeasurable).mp hV
  rw [← ofReal_integral_eq_lintegral_ofReal hSq (ae_of_all _ fun _ => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hW := actual_warm_fst_standard Γ (β:=0) (c:=0) (by norm_num) (by norm_num) (0:X)
  change (warm (ell Γ 0) 0 0).map Prod.fst = Γ at hW
  have hR := actual_warm_axis_momentum_energy hk ha hr hr1 hs hvar hU hsc hLip x₀ hmode x v δ
    Γ (β:=0) (c:=0) (by norm_num) (by norm_num) (0:X) A hmA hA
  have hSM : AEStronglyMeasurable
      (fun w : X => (inner ℝ v (sourceMomentum U a r k s δ x A w))^2)
      ((warm (ell Γ 0) 0 0).map Prod.fst) := by rw [hW]; exact hSq.aestronglyMeasurable
  have hEq := integral_map measurable_fst.aemeasurable hSM
  rw [hW] at hEq
  exact hEq.trans_le hR
end Scalar

section Rows
variable {C J I : Type*} [MeasurableSpace C] [Fintype J] [Fintype I]
local notation "X" => V I
local notation "Ctx" => (ℝ×ℝ)×C

def rowScore (μ : Measure Ctx) (H : Ctx→X→ℝ≥0∞) (z : Ctx→X) : ℝ≥0∞ :=
  ∫⁻ x,H x (z x) ∂μ

/-- The source row quadratic form summed over all momentum-derivative
columns. When H(v)=‖B v‖², this is the squared HS price of BQ. The
proof below uses Q†=Q, not an orientation change under the norm. -/
def rowColumns (μ : Measure Ctx) (H : Ctx→X→ℝ≥0∞) (Q : Ctx→X→L[ℝ]X) : ℝ≥0∞ :=
  ∫⁻ x,∑ i,H x (Q x (EuclideanSpace.basisFun I ℝ i)) ∂μ

theorem source_local_omega_ou_consumer (d n : ℕ) (L : ℝ)
    (K : J→Kernel (ℝ×ℝ) C) (hK : ∀ j,IsMarkovKernel (K j))
    (H : J→Ctx→X→ℝ≥0∞) (z : J→Ctx→X) (Q : J→Ctx→X→L[ℝ]X)
    (M : J→Ctx×X→X) (c C_OU : ℝ≥0∞) (e : J→ℝ≥0∞)
    (hM : ∀ j,Measurable (M j)) (hQ : ∀ j,Measurable (Q j))
    (hH : ∀ j,Measurable (Function.uncurry (H j)))
    (hSym : ∀ j x,((Q j x)†)=Q j x)
    (hMomentum : ∀ j x v,
      (∫⁻ w,ENNReal.ofReal ((inner ℝ v (M j (x,w)))^2) ∂stdGaussian X) ≤ c*H j x v)
    (hOU : ∀ j, rowColumns (rowContext d n L (K j)) (H j) (Q j) ≤
      C_OU*rowScore (rowContext d n L (K j)) (H j) (z j)+e j) :
    (∑ j, ∫⁻ p : Ctx×X, ENNReal.ofReal (‖Q j p.1 (M j p)‖^2)
      ∂(rowContext d n L (K j)).prod (stdGaussian X)) ≤
      c*(C_OU*(∑ j,rowScore (rowContext d n L (K j)) (H j) (z j))+(∑ j,e j)) := by
  have hp (j : J) :
      (∫⁻ p : Ctx×X, ENNReal.ofReal (‖Q j p.1 (M j p)‖^2)
        ∂(rowContext d n L (K j)).prod (stdGaussian X)) ≤
      c*(C_OU*rowScore (rowContext d n L (K j)) (H j) (z j)+e j) := by
    let : IsMarkovKernel (K j) := hK j
    let μ := rowContext d n L (K j)
    let _ : SFinite μ := by unfold μ rowContext; infer_instance
    have h := local_momentum_column_lift μ (M j) (hM j) (Q j) (hQ j) (H j) (hH j) c (hMomentum j)
    simp_rw [hSym j] at h
    exact h.trans (mul_le_mul' le_rfl (hOU j))
  calc
    _ ≤ ∑ j,c*(C_OU*rowScore (rowContext d n L (K j)) (H j) (z j)+e j) :=
      Finset.sum_le_sum fun j _ => hp j
    _ = c*(∑ j,(C_OU*rowScore (rowContext d n L (K j)) (H j) (z j)+e j)) := by
      rw [Finset.mul_sum]
    _ = _ := by rw [Finset.sum_add_distrib,Finset.mul_sum]

end Rows

end
end ColdStartV13.OuterTablePhysical
