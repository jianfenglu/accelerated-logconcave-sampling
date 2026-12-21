import ColdStartV13.VisitTerminalResidual
import ColdStartV13.VisitTerminalWindowEndpoint
import ColdStartV13.VisitCoefficientNativeSpareLaw

/-! Native precision monotonicity for all retained rows of an actual adjoint
residual on the full array. The theorem prices its literal full-array law and
does not take a projected-fibre identity or a lower-moment bound as a premise. -/
namespace ColdStartV13.VisitTerminalFullRows
open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Set Filter
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientMaterialAdjoint ColdStartV13.VisitCoefficientSplitArray
open ColdStartV13.VisitCoefficientNativeSpareLaw ColdStartV13.VisitTerminalResidual
open ColdStartV13.VisitCoefficientLieDivergence ColdStartV13.ClockWeightedDivergence
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitActualSpareFibreEntropy ColdStartV13.VisitSourceSpareScoreProjection
open ColdStartV13.VisitSparePrecisionSpeed
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitMomentumRegression
open ColdStartV13.VisitMomentumSemigroup ColdStartV13.VisitTerminalWindowEndpoint
open scoped ENNReal
noncomputable section
variable {m d : ℕ} {M : Type*} [Fintype M]
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "Z" => ArraySpace (m+1) d
local notation "γ" => stdGaussian X

def fullEnergy (μ : Measure X) (v : Fin m→ℝ) (b : ℝ)
    (B : M→Y→ℝ) (N : M→Y→Y) (p : ℝ) : ℝ≥0∞ :=
  let β := precisionGain p
  let e := coeff v b (√(spareVariance (b^2) p))
  ∫⁻ z,∑ i, ENNReal.ofReal (‖residual μ β e (fun y=>B i (keep y)) (row (N i)) z‖^2)
    ∂(sourceRetainedJoint μ (axis β e) β).fst

theorem full_eq (μ : Measure X) [IsProbabilityMeasure μ] (v : Fin m→ℝ)
    (hv : (∑i,v i^2)=1) {b p : ℝ} (hb : b^2≤1/128) (hp : 10≤p)
    (B : M→Y→ℝ) (N : M→Y→Y) (hB : ∀i,Measurable (B i)) (hN : ∀i,ContDiff ℝ 2 (N i)) :
    let J := lift (d:=d) v
    fullEnergy μ v b B N p = energy (standardizedBayes μ J b) (sourceRetainedJoint μ J b).fst
      (fun i=>base (B i) (N i)) (fun i=>direction v b (N i)) (b^2) p := by
  classical
  intro J
  let K := standardizedBayes μ J b
  let ρ := (sourceRetainedJoint μ J b).fst
  let β := precisionGain p
  let e := coeff v b (√(spareVariance (b^2) p))
  let E := fun (i : M) (q : Y×X)=> ENNReal.ofReal (‖base (B i) (N i) q.1+
    spareCovector (K q.1) (b^2) p q.2 (direction v b (N i) q.1)‖^2)
  have hb1 : b^2<1 := by linarith
  let : IsMarkovKernel K := standardizedBayes_markov μ J hb1
  have hM (i : M) : Measurable (E i) := by
    have hd : ContDiff ℝ 2 (row (N i)) := ins.contDiff.comp ((hN i).comp keep.contDiff)
    have hDiv : ContDiff ℝ 1 (divergence (row (N i))) := (traceOp (E:=Z)).contDiff.comp (hd.fderiv_right (m:=1) (by norm_num))
    have hC : Measurable (base (B i) (N i)) := ((hB i).sub ((continuous_id.inner (hN i).continuous).measurable)).add
      (hDiv.continuous.measurable.comp ins.continuous.measurable)
    have hD : Measurable (direction v b (N i)) :=
      ((lift (d:=d) v).adjoint.measurable.comp (hN i).continuous.measurable).fun_const_smul b
    exact (((hC.comp measurable_fst).add (spareCovector_measurable K measurable_const measurable_const
      (fun _=>sq_nonneg b) (fun _=>hb) (fun _=>hp) hD)).norm.pow_const 2).ennreal_ofReal
  have hβ0 : 0<β := Real.sqrt_pos.mpr (by have := hp; positivity)
  have hβ : β^2=p/(1+p) := Real.sq_sqrt (by have := hp; positivity)
  have hpr (x : Y) : K x = prior μ v b x := kernel_at μ J hb1 x
  have heq (i : M) (z : Z) : ENNReal.ofReal (‖residual μ β e (fun y=>B i (keep y)) (row (N i)) z‖^2)=E i (keep z,spare z) := by
    dsimp only [E,Prod.fst,Prod.snd]
    rw [hpr,actual_affine μ v hb hp (B i) (N i) ((hN i).differentiable (by norm_num))]
  calc
    _ = ∫⁻ z,∑ i,E i (keep z,spare z) ∂(sourceRetainedJoint μ (axis β e) β).fst :=
      lintegral_congr fun z=>Finset.sum_congr rfl (fun i _=>heq i z)
    _ = ∫⁻ x, (∫⁻ y,∑ i,E i (x,y) ∂physicalMomentumLaw (K x) (b^2) p) ∂ρ :=
      physical_test μ v hv hb hp hβ0 hβ (fun q=>∑ i,E i q) (Finset.measurable_sum _ (fun i _=>hM i))
    _ = _ := by
      apply lintegral_congr
      intro x
      exact lintegral_finsetSum _ (fun i _=>(hM i).comp (measurable_const.prodMk measurable_id))

theorem full_point_to_window (μ : Measure X) [IsProbabilityMeasure μ] (v : Fin m→ℝ)
    (hv : (∑i,v i^2)=1) {b a : ℝ} (hb : b^2≤1/128) (ha : 10≤a) (hKL : klDiv μ γ≠⊤)
    (B : M→Y→ℝ) (N : M→Y→Y) (hB : ∀i,Measurable (B i)) (hN : ∀i,ContDiff ℝ 2 (N i)) :
    fullEnergy μ v b B N a ≤ ∫⁻ p in Icc a (a+1),fullEnergy μ v b B N p := by
  let J := lift (d:=d) v
  let K := standardizedBayes μ J b
  let ρ := (sourceRetainedJoint μ J b).fst
  have hb1 : b^2<1 := by linarith
  let : IsMarkovKernel K := standardizedBayes_markov μ J hb1
  have hK := (actual_retained_conditional_entropy μ J (lift_isometry v hv) hb1).2 hKL
  rw [full_eq μ v hv hb ha B N hB hN]
  refine (point_to_window K ρ _ _ (sq_nonneg b) hb ha hK).trans_eq (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Icc (μ:=volume)] with p hp
  exact (full_eq μ v hv hb (ha.trans hp.1) B N hB hN).symm

end
end ColdStartV13.VisitTerminalFullRows
#print axioms ColdStartV13.VisitTerminalFullRows.full_point_to_window
