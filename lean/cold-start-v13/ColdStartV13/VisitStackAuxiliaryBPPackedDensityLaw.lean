import ColdStartV13.VisitStackAuxiliaryBPPackMarks
import ColdStartV13.VisitGainNativeSpare
import ColdStartV13.VisitRawFullDensity
import ColdStartV13.VisitActualNativeMomentumEnergy

namespace ColdStartV13.VisitStackAuxiliaryBPPackedDensityLaw
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitTerminalActualUpperLaw ColdStartV13.VisitTerminalNativeUpperScores
open ColdStartV13.VisitTerminalCalibratedDirect ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitStackAuxiliaryBPPackMarks
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitActualNativeMomentumEnergy
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitChartContinuity ColdStartV13.RelativeDeBruijn ColdStartV13.VisitRawFullDensity
noncomputable section
set_option maxHeartbeats 1050000
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (n+1) d
local notation "S" => State d (n+1)
local notation "B" => Block d n
local notation "γ" => stdGaussian X

/-- The positive finite-p Haar density is the explicit native k density
through the same original physical ambient chart, not an independently
selected smooth comparison. -/
theorem upper (Γ : Measure S) (b : Fin (n+1)→ℝ)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀w,0<k w)
    (hΓ : Γ=densityLaw ((stdGaussian X).prod (stdGaussian A)) (fun x=>k (WithLp.toLp 2 (rawRead b x))))
    (C : S≃S) (hC : ContDiff ℝ 3 C) (hI : ContDiff ℝ 3 C.symm) :
    Γ.map C=densityLaw (vol d (n+1)) (obs C (raw k b)) ∧
      ContDiff ℝ 2 (obs C (raw k b)) ∧ (∀x,0<obs C (raw k b) x) := by
  let W := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  let R := (ContinuousLinearMap.fst ℝ X A).prod
    ((lift (d:=d) b).adjoint.comp (ContinuousLinearMap.snd ℝ X A))
  let f := fun x : S=>k (WithLp.toLp 2 (rawRead b x))
  have hf : ContDiff ℝ 2 f := (hk.comp W.contDiff).comp R.contDiff
  have hfP : ∀x,0<f x := fun x=>hkP _
  have hG := (fixed_ambient_density f hf hfP).1
  have hΓ' : Γ=densityLaw (vol d (n+1)) (raw k b) := hΓ.trans hG
  let m := vol d (n+1)
  let : m.IsAddHaarMeasure := by dsimp [m,vol]; infer_instance
  rw [hΓ']
  have hs := raw_jets k hk hkP b
  exact VisitFullArrayChart.positive_C2_density_of_chart m C hC hI _ hs.1 hs.2

/-- Both β=1 and finite-p densities on the same packed Haar base. The
law premise is the original matched hi equality already obtained from
the exact raw input realization, not a conditioned density assertion. -/
theorem packed (μ ν : Measure S) [IsProbabilityMeasure μ]
    (f g : S→ℝ) (hf : Measurable f) (hg : Measurable g)
    (hμ : μ=densityLaw (vol d (n+1)) f) (hν : ν=densityLaw (vol d (n+1)) g)
    (η : Fin n→ℝ) (p : ℝ) :
    let σ := spareGain (spareCompletion η) (Fin.last n) (precisionGain p)
    let τ := Real.sqrt (1-σ^2)
    let O := hi (fun x : S=>x.1) (fun x i=>peek i.castSucc x) (peek (Fin.last n)) η p
    let T : (B×X)→L[ℝ]B := VisitTerminalNativeUpperScores.read σ τ
    (μ.prod γ).map O=ν.map pack →
    ((densityLaw (haar d n) (f ∘ unpack)).prod γ).map T=
      densityLaw (haar d n) (g ∘ unpack) := by
  intro σ τ O T h
  have mP : Measurable (pack (d:=d) (m:=n)) := (equiv d n).continuous.measurable
  have mT : Measurable T := T.continuous.measurable
  have hA := Measure.map_prod_map μ γ mP (measurable_id : Measurable (id : X→X))
  rw [Measure.map_id] at hA
  have hO : O=T ∘ Prod.map (pack (d:=d) (m:=n)) (id : X→X) := rfl
  rw [hO,←Measure.map_map mT (mP.prodMap measurable_id),←hA,hμ,hν,
    VisitStackAuxiliaryBPPackMarks.density f hf,VisitStackAuxiliaryBPPackMarks.density g hg] at h
  exact h
end
end ColdStartV13.VisitStackAuxiliaryBPPackedDensityLaw
#print axioms ColdStartV13.VisitStackAuxiliaryBPPackedDensityLaw.upper
#print axioms ColdStartV13.VisitStackAuxiliaryBPPackedDensityLaw.packed
