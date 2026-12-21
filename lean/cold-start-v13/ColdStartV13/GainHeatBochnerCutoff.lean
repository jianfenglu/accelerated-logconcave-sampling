import ColdStartV13.GainHeatTiltLaw
import ColdStartV13.GainHeatTilt
import ColdStartV13.WeightedRowBochner

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace Finset
open scoped Topology ENNReal
open ColdStartV13.GaussianSobolev (V basisDir partialD)
open ColdStartV13.GainHeatHessian ColdStartV13.GainHeatTilt ColdStartV13.GainHeatTiltLaw
open ColdStartV13.GaussianConvolution ColdStartV13.GaussianObservation
open ColdStartV13.GibbsCurvature ColdStartV13.HeatMomentJoint
open ColdStartV13.RelativeDeBruijn ColdStartV13.FisherSpatialCalculus
open ColdStartV13.WeightedRowBochner
open private potential_contDiff from ColdStartV13.GaussianSobolev

namespace ColdStartV13.GainHeatBochnerCutoff

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1000000 in
/-- Weighted Bochner for the compactly truncated Hessian heat-adjoint
field, in the exact law of the physical Gaussian observation. The
cutoff derivatives remain in the energy; this does not remove the cutoff. -/
theorem gain_heat_cutoff_bochner
    (μ : Measure (V ι)) [IsProbabilityMeasure μ] (x u v : V ι)
    {r g s : ℝ} (hr : 0 < r) (hs : 0 < s) (hvar : s^2+g^2=1)
    (χ : V ι→ℝ) (hχ : ContDiff ℝ 2 χ) (hχs : HasCompactSupport χ) :
    let P := smoothedPotential μ (r*s)
    let H := hessEntry P u v
    let W := tiltPotential P x (r*g)
    let U := fun i z => χ z * tiltGrad H x (r*g) i z
    let ν := (linearObservationJoint μ x r g s).fst
    (∫ z, (divergence W U z)^2 ∂ν) ≤
      (∑ i, ∑ j, ∫ z, U i z*(partialD i (partialD j W) z*U j z) ∂ν) +
      ∑ i, ∑ j, ∫ z, (partialD j (U i) z)^2 ∂ν := by
  intro P H W U ν
  have hρ := mul_pos hr hs
  have hP : ContDiff ℝ 5 P := by
    have hF := smoothed_potential_joint_contDiffOn μ 5
    have hC : ContDiff ℝ 5 (fun z : V ι => (r*s,z)) := contDiff_const.prodMk contDiff_id
    have hMap : MapsTo (fun z : V ι => (r*s,z)) univ (positiveVariance (V ι)) := fun _ _ => hρ
    exact contDiffOn_univ.mp (hF.comp hC.contDiffOn hMap)
  have hH : ContDiff ℝ 3 H := by
    unfold H hessEntry
    have h₁ : ContDiff ℝ 4 (directional P u) :=
      directional_contDiff (n:=4) (by convert hP using 1; norm_num) u
    exact directional_contDiff (n:=3) (by convert h₁ using 1; norm_num) v
  have hAff : ContDiff ℝ 3 (fun z : V ι => x+(r*g) • z) := by fun_prop
  have hW : ContDiff ℝ 2 W := by
    unfold W tiltPotential
    exact potential_contDiff.add ((hP.of_le (by norm_num)).comp (hAff.of_le (by norm_num)))
  have hComp : ContDiff ℝ 3 (fun z : V ι => H (x+(r*g) • z)) := hH.comp hAff
  have hGrad (i : ι) : ContDiff ℝ 2 (tiltGrad H x (r*g) i) :=
    directional_contDiff (n:=2) (by convert hComp using 1; norm_num) (basisDir i)
  have hU (i : ι) : ContDiff ℝ 2 (U i) := hχ.mul (hGrad i)
  have hUc (i : ι) : HasCompactSupport (U i) := hχs.mul_right
  obtain ⟨hν,hInt⟩ := gain_tilted_observation_eq_gibbs μ x hr hs hvar
  change ν = gibbs W at hν
  rw [hν]
  exact weighted_row_bochner_le W hW hInt U hU hUc

end
end ColdStartV13.GainHeatBochnerCutoff
