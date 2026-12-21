import ColdStartV13.VisitTerminalFullRows
namespace ColdStartV13.VisitTerminalZero
open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Set Filter
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientMaterialAdjoint ColdStartV13.VisitCoefficientSplitArray
open ColdStartV13.VisitCoefficientNativeSpareLaw ColdStartV13.VisitTerminalResidual
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitActualSpareFibreEntropy ColdStartV13.VisitSourceSpareScoreProjection
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitMomentumRegression
open ColdStartV13.VisitMomentumSemigroup ColdStartV13.VisitTerminalWindowEndpoint
open ColdStartV13.VisitTerminalFullRows ColdStartV13.VisitCoefficientMaterialLaw
open private block from ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitSparePrecisionSpeed
open scoped ENNReal
noncomputable section
variable {m d : ℕ} {M : Type*} [Fintype M]
local notation "X" => Space d
local notation "Y" => ArraySpace m d

def zeroEnergy (μ : Measure X) (v : Fin m→ℝ) (b : ℝ) (B : M→Y→ℝ) (N : M→Y→Y) :=
  ∫⁻ x,∑ i,ENNReal.ofReal (‖base (B i) (N i) x‖^2) ∂(sourceRetainedJoint μ (lift v) b).fst

/-- When the inserted coordinates carry zero coefficient, at every precision
the full residual energy is exactly the same base-row energy. -/
theorem zero_eq (μ : Measure X) [IsProbabilityMeasure μ] (v : Fin m→ℝ)
    (hv : (∑i,v i^2)=1) {b p : ℝ} (hb : b^2≤1/128) (hp : 10≤p)
    (B : M→Y→ℝ) (N : M→Y→Y) (hB : ∀i,Measurable (B i)) (hN : ∀i,ContDiff ℝ 2 (N i))
    (hZero : b=0 ∨ ∀i x j,v j=0 ∨ block (N i x) j=0) :
    fullEnergy μ v b B N p=zeroEnergy μ v b B N := by
  classical
  let J := lift (d:=d) v
  let K := standardizedBayes μ J b
  let : IsMarkovKernel K := standardizedBayes_markov μ J (by linarith)
  have hdir (i : M) (x : Y) : direction v b (N i) x=0 := by
    unfold direction
    rcases hZero with hz | hZero
    · rw [hz,zero_smul]
    rw [read_sum]
    have h := Finset.sum_eq_zero (s:=Finset.univ) (fun j _=>show v j • block (N i x) j=0 from by
      rcases hZero i x j with h | h <;> simp [h])
    rw [h,smul_zero]
  rw [full_eq μ v hv hb hp B N hB hN]
  apply lintegral_congr
  intro x
  apply Finset.sum_congr rfl
  intro i _
  have hprob : IsProbabilityMeasure (physicalMomentumLaw (K x) (b^2) p) := by
    rw [physical_law_is_absolute_observation]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  change (∫⁻ y,ENNReal.ofReal (‖base (B i) (N i) x +spareCovector (K x) (b^2) p y (direction v b (N i) x)‖^2)
    ∂physicalMomentumLaw (K x) (b^2) p)=_
  simp only [hdir,spareCovector,map_zero,zero_div,add_zero,lintegral_const,measure_univ,mul_one]
end
end ColdStartV13.VisitTerminalZero
#print axioms ColdStartV13.VisitTerminalZero.zero_eq
