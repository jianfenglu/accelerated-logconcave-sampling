import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808ZeroClockPosition
import ColdStartV13.VisitGaussianArrayLikelihood

/-! Same-law projection of the raw native Haar likelihood to the
compact old (X,Vβ) law. The Gaussian complement is discarded only
after the exact physical normalized column and its density are kept. -/
namespace ColdStartV13.V0808ZeroClockLaw
open Set MeasureTheory ProbabilityTheory WithLp ContinuousLinearMap
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitNativeAncestralDensity (vol)
open ColdStartV13.V0808ZeroClockPosition (positionRead compact)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitMovingGainScore (readL)
open ColdStartV13.VisitFullArrayChart (coordinates)
open ColdStartV13.VisitGaussianArrayLikelihood (gaussian_native_chart_law gaussian_pair_to_L2)
open ColdStartV13.VisitRawFullDensity (fixed_ambient_density)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitJointPhaseDensityPullback (map_density_pullback)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "S" => X×ArraySpace n d

theorem actual (b : Fin n→ℝ)
    (hQ : (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀z,0<k z)
    (μ : Measure S) (hμ : μ=densityLaw (vol d n) (raw k b))
    (ν : Measure (X×X)) (hν : ν.map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k) :
    μ.map (positionRead b)=ν ∧
      ν=densityLaw ((volume : Measure X).prod (volume : Measure X)) (compact k) := by
  let Q := lift (d:=d) b
  let B := coordinates Q hQ
  let G := (stdGaussian X).prod (stdGaussian (ArraySpace n d))
  let G₀ := (stdGaussian X).prod (stdGaussian X)
  let γ := stdGaussian (Joint X)
  let T : X×X→Joint X := WithLp.toLp 2
  let U : Joint X→X×X := WithLp.ofLp
  let L := readL (d:=d) b
  let g := fun y=>ENNReal.ofReal (k y)
  have hg : Measurable g := hk.continuous.measurable.ennreal_ofReal
  have hT : Measurable T := WithLp.measurable_toLp 2 _
  have hU : Measurable U := WithLp.measurable_ofLp 2 _
  have hLP : G.map L=γ := by
    have hFn : (L : S→Joint X)=Prod.fst ∘ B := by
      funext z
      exact (congrArg Prod.fst (VisitFullArrayChart.coordinates_apply Q hQ z.1 z.2)).symm
    rw [hFn,←Measure.map_map measurable_fst B.continuous.measurable,gaussian_native_chart_law Q hQ,
      Measure.map_fst_prod,measure_univ,one_smul]
  have hμG : μ=densityLaw G (k ∘ L) :=
    hμ.trans (fixed_ambient_density (k ∘ L) (hk.comp L.contDiff) (fun y=>hkP _)).1.symm
  have hLift : μ.map L=densityLaw γ k := by
    rw [hμG]
    have h := map_density_pullback G L.continuous.measurable hg
    rw [hLP] at h
    exact h
  have hMap : μ.map (positionRead b)=ν := by
    have h := congrArg (fun m : Measure (Joint X)=>m.map U) (hLift.trans hν.symm)
    rw [Measure.map_map hU L.continuous.measurable,Measure.map_map hU hT,
      show U ∘ T=id from rfl,Measure.map_id] at h
    exact h
  have hG : G₀.map T=γ := gaussian_pair_to_L2
  have hGk : (densityLaw G₀ (k ∘ T)).map T=densityLaw γ k := by
    have h := map_density_pullback G₀ hT hg
    rw [hG] at h
    exact h
  have hνG : ν=densityLaw G₀ (k ∘ T) := by
    have h := congrArg (fun m : Measure (Joint X)=>m.map U) (hν.trans hGk.symm)
    rw [Measure.map_map hU hT,Measure.map_map hU hT,
      show U ∘ T=id from rfl,Measure.map_id,Measure.map_id] at h
    exact h
  have hTc : ContDiff ℝ 2 T := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.contDiff
  exact ⟨hMap,hνG.trans (fixed_ambient_density (k ∘ T) (hk.comp hTc) (fun y=>hkP _)).1⟩

end
end ColdStartV13.V0808ZeroClockLaw

#assert_standard_axioms ColdStartV13.V0808ZeroClockLaw.actual
#print axioms ColdStartV13.V0808ZeroClockLaw.actual
