import ColdStartV13.V13SignedAngularCalibration
import ColdStartV13.V13SignedAngularIntegralSkew
import ColdStartV13.V13SignedAngularSkewReinsert
open Set Filter Finset MeasureTheory
open scoped Topology
open ColdStartV13.GaussianSobolev ColdStartV13.SignedAngularCalibration
open ColdStartV13.SignedAngularSkewRule ColdStartV13.SignedAngularSkewReinsert
open ColdStartV13.SignedAngularIntegralSkew
namespace ColdStartV13.SignedAngularCalibratedIntegral
noncomputable section

section Algebra
variable {E W:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- When the source angular equation is split into material plus
spatial change, the calibrated correction removes its entire spatial
change, reducing the angular order before any Sobolev pricing. -/
theorem material_correction {I:Set ℝ} {u r:ℝ}
    (J:ℝ→W→L[ℝ]W) (A:ℝ→W) (h:ℝ→E→L[ℝ]W) (Q:ℝ→E)
    (B:W→L[ℝ]E) (G H:E→L[ℝ]W) (q p:E)
    (hJ:HasDerivWithinAt J (r • ((J u).comp (G.comp B)).comp (J u)) I u)
    (hA:HasDerivWithinAt A
      (-r • (H (Q u) + G (p+B (correction r J A h Q u)))) I u)
    (hh:HasDerivWithinAt h H I u) (hQ:HasDerivWithinAt Q q I u) :
    HasDerivWithinAt (correction r J A h Q) (r • J u (h u q-G p)) I u := by
  have hd:=correction_hasDerivWithinAt J A h Q B G H q
    (p+B (correction r J A h Q u)) hJ hA hh hQ
  simpa only [add_sub_cancel_right] using hd
end Algebra

section Noise
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "W" => V ι
local notation "R" => W→L[ℝ]W

def skewD (K:W→R) (w:W):W :=
  vectorDiv univ (fun i p=>K p (basisDir i)) w

def pushedSkewD (P:W→W) (K:W→R) (w:W):W :=
  vectorDiv univ (fun i p=>fderiv ℝ P p (K p (basisDir i))) w

/-- Exact midpoint-joining calibration: integrate each true skew field
against its own path interval, on the same initial Gaussian seed. -/
theorem calibrated_integral {l m b r:ℝ} (hlm:l≤m) (hmb:m≤b)
    (P:ℝ→W→W) (J:ℝ→R) (K₀ K₁:ℝ→W→R) (w:W) (V:ℝ→W)
    (h₀:V l=0)
    (hP:∀u∈Set.Icc l b,ContDiffAt ℝ 2 (P u) w)
    (hJ:∀u∈Set.Icc l b,(J u).comp (fderiv ℝ (P u) w)=ContinuousLinearMap.id ℝ W)
    (hK₀:∀u∈Set.Icc l m,DifferentiableAt ℝ (K₀ u) w ∧ (K₀ u w).adjoint= -K₀ u w)
    (hK₁:∀u∈Set.Icc m b,DifferentiableAt ℝ (K₁ u) w ∧ (K₁ u w).adjoint= -K₁ u w)
    (hV₀:∀u∈Set.Icc l m,HasDerivWithinAt V (r^2 • J u (pushedSkewD (P u) (K₀ u) w)) (Set.Icc l m) u)
    (hV₁:∀u∈Set.Icc m b,HasDerivWithinAt V (r^2 • J u (pushedSkewD (P u) (K₁ u) w)) (Set.Icc m b) u)
    (hI₀:IntervalIntegrable (fun u=>skewD (K₀ u) w) volume l m)
    (hI₁:IntervalIntegrable (fun u=>skewD (K₁ u) w) volume m b) :
    V b=r^2 • ((∫u in l..m,skewD (K₀ u) w)+(∫u in m..b,skewD (K₁ u) w)):=by
  have hEq (K:W→R)(u:ℝ)(hu:u∈Set.Icc l b) (hK:DifferentiableAt ℝ K w ∧ (K w).adjoint= -K w) :
      J u (pushedSkewD (P u) K w)=skewD K w :=
    inverse_skew_reinsert (P u) (fun _=>J u) K w (hP u hu) hK.1 hK.2 (hJ u hu)
  have hd₀(u:ℝ)(hu:u∈Set.Icc l m):HasDerivWithinAt V (r^2 • skewD (K₀ u) w) (Set.Icc l m) u:=
    (hV₀ u hu).congr_deriv (congrArg (fun q:W=>r^2 • q) (hEq (K₀ u) u ⟨hu.1,hu.2.trans hmb⟩ (hK₀ u hu)))
  have hd₁(u:ℝ)(hu:u∈Set.Icc m b):HasDerivWithinAt V (r^2 • skewD (K₁ u) w) (Set.Icc m b) u:=
    (hV₁ u hu).congr_deriv (congrArg (fun q:W=>r^2 • q) (hEq (K₁ u) u ⟨hlm.trans hu.1,hu.2⟩ (hK₁ u hu)))
  have he:=two_leg_ftc hlm hmb V (fun u=>r^2 • skewD (K₀ u) w) (fun u=>r^2 • skewD (K₁ u) w)
    h₀ hd₀ hd₁ (hI₀.smul (r^2)) (hI₁.smul (r^2))
  simpa only [intervalIntegral.integral_smul,smul_add] using he
end Noise
end
end ColdStartV13.SignedAngularCalibratedIntegral
#print axioms ColdStartV13.SignedAngularCalibratedIntegral.material_correction
#print axioms ColdStartV13.SignedAngularCalibratedIntegral.calibrated_integral

