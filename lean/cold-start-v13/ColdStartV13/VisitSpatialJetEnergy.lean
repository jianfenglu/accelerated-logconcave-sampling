import ColdStartV13.RegSpaceOperatorNorm
import ColdStartV13.VisitInitialFirstJetPrice
namespace ColdStartV13.VisitSpatialJetEnergy
open MeasureTheory ProbabilityTheory Finset Set InnerProductSpace
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant ColdStartV13.ImplicitRowStars
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTaylor ColdStartV13.RegSpaceForceIdentity ColdStartV13.RegSpaceForceCaps
open ColdStartV13.CurvatureBridge ColdStartV13.GibbsCurvature ColdStartV13.GainActualForwardClock
open ColdStartV13.ForceMixing
open private ColdStartV13.ImplicitRowTensorSlots.splitBound_instanceEq from ColdStartV13.ImplicitRowTensorSlots
open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open private ColdStartV13.V13PosteriorForce.scaled_strongConvexOn from ColdStartV13.V13PosteriorForce
open scoped ContDiff NNReal ENNReal
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι

set_option maxHeartbeats 1500000 in
/-- All spatial entries of one tested output, summed in square without
per-slot dimension charges. Applies at every order, unlike the
ordinary multilinear operator-norm consequence. -/
theorem tested_all_entries {n:ℕ} (C:E [×n]→L[ℝ]E) (hn:0<n)
    {c:ℝ} (hc:0≤c) (h:allSplits (coeffTensor C) c) (e:E) :
    (∑ z:Fin n→ι,(inner ℝ e (C (fun j=>basisDir (z j))))^2) ≤ c^2*‖e‖^2 := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let M := fun (z:Fin n→ι) (i:ι)=> C (fun j=>basisDir (z j)) i
  have hMat : splitBound M c := by
    have h' := allSplits_rename (Equiv.sumComm PUnit.{1} (Fin n)) h
    have hE := edgeOp_bound h'
    exact (ColdStartV13.ImplicitRowTensorSlots.splitBound_instanceEq _ inferInstance _ inferInstance _ _).mp hE
  have hh := energyBound_of_splitBound hc hMat (fun i=>e i)
  have he : energy (fun i=>e i)=‖e‖^2 := (EuclideanSpace.real_norm_sq_eq e).symm
  rw [he] at hh
  have hM (z:Fin n→ι) : action M (fun i=>e i) z=inner ℝ e (C (fun j=>basisDir (z j))) := by
    simp [action,M,EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  simpa only [energy,hM] using hh

/-- Dimension-free Hilbert--Schmidt square for the full tested spatial
m-jet, at every positive smoothing width of the actual scaled prior. -/
theorem actual_spatial_row_energy {U:E→ℝ} {κ:ℝ} {a:ℝ≥0}
    (hk:1≤κ) (ha:0<a) (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) {s:ℝ} (hs:0<s) (y e:E) {n:ℕ} (hn:0<n) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F s
    (∑ z:Fin n→ι,(inner ℝ e ((iteratedFDeriv ℝ n f y) (fun j=>basisDir (z j))))^2)
      ≤ ((n.factorial:ℝ)*(a:ℝ)*2^n*s/s^n)^2*‖e‖^2 := by
  intro F f
  have hd := hU.differentiable one_ne_zero
  have hC : ContDiff ℝ 1 F := hU.comp (show ContDiff ℝ 1 (fun z:E=>Real.sqrt (a:ℝ) • z) by fun_prop)
  have hZ := scaled_integrable (show 0<(a:ℝ) from ha)
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  have hcv : ConvexOn ℝ univ F := strongConvexOn_zero.mp
    ((ColdStartV13.V13PosteriorForce.scaled_strongConvexOn (show (0:ℝ)≤a from a.coe_nonneg) hsc).mono (by positivity))
  have hL := ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz hd a hLip
  have hG := GainFieldLipschitz.lipschitz_scaled_gradient hd hLip a
  let : IsProbabilityMeasure (gibbs F) := gibbs_probability hZ
  have hF : f=posteriorForce F s := funext fun z=>meanForce_eq_gradient_smoothed hC hG hZ hs z
  rw [hF]
  have h := tested_all_entries (jet (posteriorForce F s) y n) hn
    (c:=(a:ℝ)*2^n*s/s^n) (by positivity) (posteriorForce_allSplits F ha hC hcv hL hZ hs y n) e
  have hfac : 0<(n.factorial:ℝ) := by positivity
  simp only [jet,smul_apply,real_inner_smul_right,mul_pow,←Finset.mul_sum] at h
  have hnz := mul_le_mul_of_nonneg_left h (sq_nonneg (n.factorial:ℝ))
  rw [←mul_assoc,←mul_pow,mul_inv_cancel₀ hfac.ne',one_pow,one_mul] at hnz
  exact hnz.trans_eq (by ring)

end
end ColdStartV13.VisitSpatialJetEnergy
