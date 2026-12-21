import ColdStartV13.VisitGainTimeNativeRawSpatialOrder
import ColdStartV13.VisitGainTimeKnownObservedDensityOrder
import ColdStartV13.VisitGainTimeInitialAnySpatialChart
import ColdStartV13.VisitGainTimeSideLogSpatialOrder
import ColdStartV13.VisitMeanForcePressureGeometry

/-! Every finite spatial order for the same selected finite-p
conditional likelihood on the original continuously fitted root.
The raw Haar density and its pushforward are not alternate laws. -/
namespace ColdStartV13.VisitGainTimeInitialObservedSpatialOrder
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped ContDiff
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitController (Edge)
open ColdStartV13.VisitSparePhysical (basis basis_unit)
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitLiteralTimeVelocity (chartT)
open ColdStartV13.VisitActualNativeSideHaarConditional (sideTotal sideTotal_pos)
open ColdStartV13.VisitNativeSideLogScore (conditionalLog)
open ColdStartV13.VisitMeanForcePressureGeometry (prior)
open ColdStartV13.RelativeDeBruijn (densityLaw)
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size

theorem actual (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin (Wn C.p h)→List (Edge C.p)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows C.p (h+1) (Wn C.p h) g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1)
    {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) {p : ℝ} (hp : 10≤p) :
    let n := (paddedRows C.p (h+1) (Wn C.p h) g₁ g₂).length
    let S := State d (n+1)
    let R := lift (d:=d) (basis (0:Fin (n+1)))
    let j := Fin.last n
    let μ := rawLaw C.frame depth ξ history jstep (h+1) (Wn C.p h) time g₁ g₂ paths ζ p
    ∀ (e : S≃S), (∀z,e z=chartT C.frame C.p1 R (t,z)) →
      ∀ fβ : S→ℝ, μ.map e=densityLaw (vol d (n+1)) fβ → TameRatio fβ 1 →
        ∀ m : ℕ, ContDiff ℝ (m:WithTop ℕ∞) fβ ∧
          ∀ a : ArraySpace (n+1) d, ContDiff ℝ (m:WithTop ℕ∞)
            (conditionalLog (prior C) (1-t^2) (t • R.adjoint) j a fβ (sideTotal j a fβ)) := by
  intro n S R j μ e he fβ hfβ hT m
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X :=
    lift_isometry _ (basis_unit (0:Fin (n+1)))
  obtain ⟨hE,hI⟩ := VisitGainTimeInitialAnySpatialChart.full C ht (m:=3) (by norm_num) R hR e he
  obtain ⟨_,hI'⟩ := VisitGainTimeInitialAnySpatialChart.full C ht (m:=m+1) (Nat.succ_pos m) R hR e he
  obtain ⟨f,hf,hFm,hP⟩ := VisitGainTimeNativeRawSpatialOrder.actual C.frame depth hξ history jstep
    (h+1) (Wn C.p h) time C.p1 g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp (m+2)
  have hF : ContDiff ℝ 2 f := hFm.of_le (by exact_mod_cast (show 2≤m+2 by omega))
  have hF' : ContDiff ℝ (m:WithTop ℕ∞) f := hFm.of_le (by exact_mod_cast (show m≤m+2 by omega))
  obtain ⟨hS,C',B,b,_,_,hC,hB,hb,_,_,hUp,hLo,_⟩ := hT
  have hPβ (z : S) : 0<fβ z := (mul_pos hB (Real.exp_pos _)).trans_le (hLo z)
  let : (vol d (n+1)).IsAddHaarMeasure := by unfold vol; infer_instance
  have hCβ : ContDiff ℝ (m:WithTop ℕ∞) fβ :=
    VisitGainTimeKnownObservedDensityOrder.actual m (vol d (n+1)) μ e hE hI hI' f fβ
      hf hfβ hF hF' hS.continuous hP (fun z=>(hPβ z).le)
  refine ⟨hCβ,?_⟩
  intro a
  have ht₀ : 0<1-t^2 := by nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hM : 0<sideTotal j a fβ := sideTotal_pos j a fβ hS.continuous hPβ hC hb hUp
  exact VisitGainTimeSideLogSpatialOrder.actual m (prior C) ht₀ (t • R.adjoint) j a fβ hCβ hPβ hM

#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialObservedSpatialOrder
