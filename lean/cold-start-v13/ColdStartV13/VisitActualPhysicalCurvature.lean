import ColdStartV13.VisitActualPathPriceExternal
import ColdStartV13.VisitSpareEndpointScore
import ColdStartV13.VisitPathCurvatureMaximum

namespace ColdStartV13.VisitActualPhysicalCurvature
open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Set
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualPriceFrame ColdStartV13.VisitActualPathHessianPrice
open ColdStartV13.VisitActualSpareHistoryInterval ColdStartV13.VisitActualSpareFibreEntropy
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitPrecisionAverage
open ColdStartV13.VisitSpareEndpointScore ColdStartV13.VisitPathCurvatureMaximum
open ColdStartV13.KineticPhaseEntropyBudget ColdStartV13.TauCetiPort
open scoped ENNReal ProbabilityTheory ContDiff
noncomputable section
variable {I Y T : Type*} [Fintype I] [Fintype T]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "X" => V I
local notation "γ" => (stdGaussian X)

def actualPathMarkEnergy (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (J : X→L[ℝ]Y) (r : ℝ) {U : X→ℝ} {a : ℝ} {d : T→ℝ}
    (hW : ContDiff ℝ 2 (pathPotential U a d)) (A' : X→Y→T→X) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, let μ := Λ.condKernel x
      let ρ := (sourceRetainedJoint μ J r).fst
      let K := standardizedBayes μ J r
      let B := pathFrame U a d hW x (A' x)
      ∫⁻ A₀, ∑ i, directionalMarkPrice K (r^2) (adjointFrame B i) p A₀ ∂ρ ∂Λ.fst

set_option maxHeartbeats 380000 in
/-- At one source precision the squared H_j mark under the actual
native reference observation law is bounded by 5 a p times the
incoming conditional momentum entropy. The initial position entropy
is removed by its exact chain-rule identity. -/
theorem actual_path_mark_energy (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (νX : Measure X) [IsProbabilityMeasure νX] (hPhase : klDiv Λ (νX.prod γ)≠⊤)
    (J : X→L[ℝ]Y) (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X)
    {r κ a : ℝ} (hr : r^2≤1/128) (hκ : 1≤κ) (ha : 0<a)
    {U : X→ℝ} (hU : ContDiff ℝ 1 U) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hMode : ∀ x,U x₀≤U x)
    (d : T→ℝ) (hd : (∑ i,(d i)^2)<1)
    (A' : X→Y→T→X) (hA' : ∀ x i,Measurable (fun y => A' x y i))
    {p : ℝ} (hp : 10≤p) :
    let W := (path_potential_regular hκ ha hd hU hSC hLip x₀ hMode).1
    actualPathMarkEnergy Λ J r W A' p ≤ ENNReal.ofReal (5*a*p) *
      ENNReal.ofReal ((klDiv Λ (νX.prod γ)).toReal-(klDiv Λ.fst νX).toReal) := by
  let : MeasurableSpace (X→L[ℝ]X) := borel _
  let : BorelSpace (X→L[ℝ]X) := ⟨rfl⟩
  intro W
  let Kx := fun x : X => klDiv (Λ.condKernel x) γ
  let D := klDiv Λ (Λ.fst.prod γ)
  have hPhaseD := phase_conditional_entropy_eq Λ νX γ hPhase
  have hDfin : D≠⊤ := hPhaseD.2.1
  have hDconv : D=ENNReal.ofReal ((klDiv Λ (νX.prod γ)).toReal-(klDiv Λ.fst νX).toReal) := by
    rw [←hPhaseD.2.2,ENNReal.ofReal_toReal hDfin]
  have hInt : (∫⁻ x, Kx x ∂Λ.fst)=D := by
    have h := klDiv_compProd_right (μ:=Λ.fst) (κ:=Λ.condKernel)
      (η:=Kernel.const X γ)
    rw [Λ.disintegrate Λ.condKernel,Measure.compProd_const] at h
    simpa only [Kx,D,Kernel.const_apply] using h.symm
  have hMK : Measurable Kx := by
    simpa only [Kx,Kernel.const_apply] using
      (Kernel.measurable_klDiv Λ.condKernel (Kernel.const X γ))
  rw [←hDconv,←hInt,←lintegral_const_mul _ hMK]
  apply lintegral_mono_ae
  filter_upwards [ae_lt_top hMK (hInt.symm ▸ hDfin)] with x hx
  let μ := Λ.condKernel x
  let ρ := (sourceRetainedJoint μ J r).fst
  let K := standardizedBayes μ J r
  let B := pathFrame U a d W x (A' x)
  have hr1 : r^2<1 := by linarith
  let : IsMarkovKernel K := standardizedBayes_markov μ J hr1
  have hB := path_frame_actual_facts hκ ha hd hU hSC hLip x₀ hMode x (A' x) (hA' x)
  have hK := (actual_retained_conditional_entropy μ J hJ hr1).1
  exact spare_history_mark_endpoint K ρ (Kx x) hx.ne hK (sq_nonneg r) hr hp ha.le
    (fun i=>adjointFrame B i) (by
      intro y F
      rw [adjoint_frame_parseval B y F]
      let z := (toDual ℝ X).symm F
      have hZ : ‖z‖=‖F‖ := (toDual ℝ X).symm.norm_map F
      have hN := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
        ((B y).le_opNorm z)
      rw [mul_pow,hZ] at hN
      exact hN.trans (mul_le_mul_of_nonneg_right (hB.2.1 y) (sq_nonneg _)))

set_option maxHeartbeats 420000 in
/-- The path family can be arbitrary (all actual rows, including the
continuously indexed initial paths). The true conditional physical
curvature is averaged against the manuscript precision and length
survival, without paying the maximum precision. -/
theorem actual_sampled_path_maximum {Paths : Type*} [Nonempty Paths]
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (νX : Measure X) [IsProbabilityMeasure νX] (hPhase : klDiv Λ (νX.prod γ)≠⊤)
    {κ a L S : ℝ} (hκ : 1≤κ) (ha : 0<a) (hL : 1≤L) (hS : 0≤S) (hS₁ : S≤1)
    {U : X→ℝ} (hU : ContDiff ℝ 1 U) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hMode : ∀ x,U x₀≤U x)
    (J : Paths→ℝ→X→L[ℝ]Y) (hJ : ∀ j s,(J j s).adjoint.comp (J j s)=ContinuousLinearMap.id ℝ X)
    (r : Paths→ℝ→ℝ) (hr : ∀ j s,(r j s)^2≤1/128)
    (d : Paths→ℝ→T→ℝ) (hd : ∀ j s,(∑ i,(d j s i)^2)<1)
    (A' : Paths→ℝ→X→Y→T→X) (hA' : ∀ j s x i,Measurable (fun y => A' j s x y i))
    (survival : ℝ→ℝ) (hSurv : ∀ s,0≤survival s ∧ survival s≤1)
    (t : Paths→ℝ) (ht : ∀ j,(t j)^2≤1)
    (hMP : ∀ j s, Measurable (fun p =>
      actualPathMarkEnergy Λ (J j s) (r j s)
        (path_potential_regular hκ ha (hd j s) hU hSC hLip x₀ hMode).1 (A' j s) p))
    (hMS : ∀ j,
      Measurable (fun s => survival s * VisitPrecisionAverage.average L (fun p =>
        (actualPathMarkEnergy Λ (J j s) (r j s)
          (path_potential_regular hκ ha (hd j s) hU hSC hLip x₀ hMode).1 (A' j s) p).toReal))) :
    let k := fun (j : Paths) (s p : ℝ) =>
      (actualPathMarkEnergy Λ (J j s) (r j s)
        (path_potential_regular hκ ha (hd j s) hU hSC hLip x₀ hMode).1 (A' j s) p).toReal
    sSup (Set.range (fun j => (t j)^2*(∫ s in (0:ℝ)..S,
        survival s * VisitPrecisionAverage.average L (k j s)))) ≤
      (55*Real.exp 1)*a*((klDiv Λ (νX.prod γ)).toReal-(klDiv Λ.fst νX).toReal) := by
  intro k
  let K := ((klDiv Λ (νX.prod γ)).toReal-(klDiv Λ.fst νX).toReal)
  have hK : 0≤K := by
    dsimp [K]
    rw [← (phase_conditional_entropy_eq Λ νX γ hPhase).2.2]
    exact ENNReal.toReal_nonneg
  have hpos : ∀ j s p, 0≤k j s p := fun _ _ _ => ENNReal.toReal_nonneg
  have hP : (10:ℝ) ≤ endPoint L := by unfold endPoint; linarith
  have hpoint (j : Paths) (s p : ℝ) (hp : p∈Icc (10:ℝ) (endPoint L)) : k j s p≤(a*5*K)*p := by
    have h := actual_path_mark_energy Λ νX hPhase (J j s) (hJ j s) (hr j s) hκ ha hU hSC hLip
      x₀ hMode (d j s) (hd j s) (A' j s) (hA' j s) hp.1
    have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by have h := hp.1; positivity),
      ENNReal.toReal_ofReal hK] at he
    exact he.trans_eq (by ring)
  have hInt (j : Paths) (s : ℝ) :
      IntervalIntegrable (fun p => Real.exp (-p)*k j s p) volume 10 (endPoint L) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hP]
    let _ : IsFiniteMeasure (volume.restrict (Ioc (10:ℝ) (endPoint L))) :=
      ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc]
          exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound (((by fun_prop : Measurable (fun p : ℝ => Real.exp (-p))).mul
      ((hMP j s).ennreal_toReal)).aestronglyMeasurable)
      (Real.exp (-10)*((a*5*K)*endPoint L)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hpos j s p))]
    refine mul_le_mul (Real.exp_le_exp.mpr (by linarith [hp.1])) ?_ (hpos j s p) (Real.exp_nonneg _)
    exact (hpoint j s p ⟨hp.1.le,hp.2⟩).trans (mul_le_mul_of_nonneg_left hp.2 (by positivity))
  have hTime (j : Paths) :
      IntervalIntegrable (fun s => survival s * VisitPrecisionAverage.average L (k j s)) volume 0 S := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hS]
    let _ : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) S)) :=
      ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc]
          exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound (hMS j).aestronglyMeasurable (11*Real.exp 1*(a*5*K)) (ae_of_all _ (fun s=>?_))
    have hAvg₀ : 0≤VisitPrecisionAverage.average L (k j s) := by
      unfold VisitPrecisionAverage.average
      apply div_nonneg _ (normalization_pos hL).le
      exact intervalIntegral.integral_nonneg hP (fun p _=>mul_nonneg (Real.exp_nonneg _) (hpos j s p))
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hSurv s).1 hAvg₀)]
    exact (mul_le_of_le_one_left hAvg₀ (hSurv s).2).trans
      (average_of_linear_price hL (show 0≤a*5*K by positivity) (hInt j s) (hpoint j s))
  exact (maximum_curvature hL hS hS₁ ha.le hK (show 0≤(5:ℝ) by norm_num)
    survival hSurv t ht k hInt hTime hpos hpoint).trans_eq (by dsimp [K]; ring)

#print axioms actual_path_mark_energy
#print axioms actual_sampled_path_maximum
end
end ColdStartV13.VisitActualPhysicalCurvature
