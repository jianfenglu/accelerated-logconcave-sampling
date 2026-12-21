import ColdStartV13.VisitRankOneGainVelocity
/-! Source specialization of the fixed-norm velocity to the literal
scalar column lifted into its finite Gaussian array. -/
namespace ColdStartV13.VisitLiteralColumnVelocity
open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGainVelocity
open scoped Topology
noncomputable section

def liftColumnCLM (m d : ℕ) : (Fin m→ℝ) →L[ℝ] (Space d→L[ℝ] ArraySpace m d) :=
  (show (Fin m→ℝ) →ₗ[ℝ] (Space d→L[ℝ] ArraySpace m d) from
    { toFun := fun e => lift e
      map_add' := by
        intro e f
        ext x i
        simp only [lift_apply,Pi.add_apply,add_apply,PiLp.add_apply,add_mul]
      map_smul' := by
        intro t e
        ext x i
        simp only [lift_apply,Pi.smul_apply,smul_eq_mul,smul_apply,PiLp.smul_apply,RingHom.id_apply,mul_assoc] }).toContinuousLinearMap

theorem lift_column_tangent {m d : ℕ} (e v : Fin m→ℝ) (h : ∑ i,v i*e i=0) :
    (lift (d:=d) v).adjoint.comp (lift e)=0 := by
  ext p i
  rw [comp_apply,adjoint_apply_coord,zero_apply]
  simp only [lift_apply]
  simp_rw [←mul_assoc]
  rw [←Finset.sum_mul,h,zero_mul]
  rfl

theorem exact_literal_column_velocity {m d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (e : ℝ→Fin m→ℝ) {t b : ℝ} (hb0 : 0<b) (hb : b^2<1)
    {v : Fin m→ℝ} (hE : HasDerivAt e v t)
    (hUnit : ∀ᶠ s in 𝓝 t, ∑ i,(e s i)^2=1)
    (A : ArraySpace m d) :
    HasDerivAt (fun s => gainArrayDensity μ (lift (e s)) b A)
      (-classicalDiv (fun y => gainArrayDensity μ (lift (e t)) b y •
        actualGainVelocity μ (lift (e t)) (lift v) b y) A) t := by
  let L := liftColumnCLM m d
  have hL : HasDerivAt (fun s => lift (e s)) (lift v) t := L.hasFDerivAt.comp_hasDerivAt t hE
  have hDv (i : Fin m) : HasDerivAt (fun s => e s i) (v i) t :=
    (ContinuousLinearMap.proj i : (Fin m→ℝ)→L[ℝ]ℝ).hasFDerivAt.comp_hasDerivAt t hE
  have hSum : HasDerivAt (fun s => ∑ i,(e s i)^2) (∑ i,2*e t i*v i) t := by
    have he (i : Fin m) :
        HasDerivAt (fun s => (e s i)^2) (2*e t i*v i) t := by
      rw [show (fun s => e s i ^ 2) = (fun s : ℝ => e s i)^2 from rfl]
      simpa only [Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one] using (hDv i).pow 2
    exact HasDerivAt.fun_sum (fun i _ => he i)
  have h0 : HasDerivAt (fun s => ∑ i,(e s i)^2) 0 t :=
    (hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq hUnit
  have hSum0 := hSum.unique h0
  have hT : ∑ i,v i*e t i=0 := by
    have he : (∑ i,2*e t i*v i) = 2*(∑ i,v i*e t i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [he] at hSum0
    linarith only [hSum0]
  exact actual_gain_velocity_continuity μ (fun s => lift (e s)) hb0 hb (lift v) hL
    (lift_isometry _ hUnit.self_of_nhds)
    (lift_column_tangent (e t) v hT) A

end
end ColdStartV13.VisitLiteralColumnVelocity
open ColdStartV13.VisitLiteralColumnVelocity
