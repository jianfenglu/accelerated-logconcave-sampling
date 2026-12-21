import ColdStartV13.VisitCoefficientMaterialLaw
import ColdStartV13.ComparisonPhysicalDraws

/-! Joint C¹ of the native velocity by the literal finite sum of
fixed physical block CLMs. Avoid a second packed function-space
instance for the same Euclidean coordinate map. -/
namespace ColdStartV13.VisitMeanForceNativeSmoothPath
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.ComparisonPhysicalDraws (readBlock readBlock_apply)
open private block from ColdStartV13.VisitCoefficientMaterialLaw
noncomputable section
variable {m d:ℕ}
local notation "X"=>Space d
local notation "Y"=>ArraySpace m d

theorem nativeBlock_lift (i:Fin m) (e:Fin m→ℝ) (x:X):
    readBlock i (lift e x)=e i • x:=by
  ext j
  rfl

theorem native_lift_sum (e:Fin m→ℝ) (x:X):
    lift e x=∑ i,e i • lift (fun j=>if j=i then 1 else 0) x:=by
  classical
  have hRow (j:Fin m):readBlock j (lift e x)=readBlock j (∑ i,e i • lift (fun j=>if j=i then 1 else 0) x):=by
    simp only [map_sum,map_smul,nativeBlock_lift]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  ext j
  exact congrArg (fun v:X=>v j.2) (hRow j.1)

theorem regression_read_C1 (β:ℝ) (e:ℝ→Fin m→ℝ) (he:∀i,ContDiff ℝ 1 (fun s=>e s i)):
    ContDiff ℝ 1 (fun q:ℝ×Y=>normalizedRead β (e q.1) q.2):=by
  change ContDiff ℝ 1 (fun q:ℝ×Y=>β⁻¹ • (lift (e q.1)).adjoint q.2)
  have hb (j:Fin m) (y:Y):block y j=readBlock j y:=rfl
  simp_rw [read_sum,hb]
  exact (ContDiff.sum fun i _=>((he i).comp contDiff_fst).smul
    ((readBlock (d:=d) i).contDiff.comp contDiff_snd)).const_smul _

theorem lift_joint_C1 (h:ℝ→Fin m→ℝ) (hh:∀i,ContDiff ℝ 1 (fun s=>h s i))
    (Z:ℝ×Y→X) (hZ:ContDiff ℝ 1 Z):
    ContDiff ℝ 1 (fun q:ℝ×Y=>lift (h q.1) (Z q)):=by
  classical
  rw [show (fun q:ℝ×Y=>lift (h q.1) (Z q)) =
      (fun q:ℝ×Y=>∑ i,h q.1 i • lift (fun j=>if j=i then 1 else 0) (Z q)) from
    funext fun q=>native_lift_sum (h q.1) (Z q)]
  exact ContDiff.sum fun i _=>((hh i).comp contDiff_fst).smul
    ((lift (fun j=>if j=i then 1 else 0)).contDiff.comp hZ)

theorem mark_joint_C1 (μ:Measure (Space d)) [IsProbabilityMeasure μ] {β:ℝ} (hβ:β^2<1) (e:ℝ→Fin m→ℝ)
    (he:∀i,ContDiff ℝ 1 (fun s=>e s i)):
    ContDiff ℝ 1 (fun q:ℝ×ArraySpace m d=>z μ β (normalizedRead β (e q.1) q.2)):=
  (z_C1 μ hβ).comp (regression_read_C1 (d:=d) β e he)

theorem velocity_C1 (μ:Measure (Space d)) [IsProbabilityMeasure μ] {β:ℝ} (hβ:β^2<1) (e h:ℝ→Fin m→ℝ)
    (he:∀i,ContDiff ℝ 1 (fun s=>e s i)) (hh:∀i,ContDiff ℝ 1 (fun s=>h s i)):
    ContDiff ℝ 1 (fun q:ℝ×ArraySpace m d=>velocity μ β (e q.1) (h q.1) q.2):=by
  unfold velocity
  exact lift_joint_C1 (d:=d) h hh _ (mark_joint_C1 μ hβ e he)

end
end ColdStartV13.VisitMeanForceNativeSmoothPath
#print axioms ColdStartV13.VisitCoefficientReadJets.z_C1
#print axioms ColdStartV13.VisitCoefficientMaterialLaw.read_sum
#print axioms ColdStartV13.VisitMeanForceNativeSmoothPath.nativeBlock_lift
#print axioms ColdStartV13.VisitMeanForceNativeSmoothPath.native_lift_sum
#print axioms ColdStartV13.VisitMeanForceNativeSmoothPath.regression_read_C1
#print axioms ColdStartV13.VisitMeanForceNativeSmoothPath.lift_joint_C1
#print axioms ColdStartV13.VisitCoefficientMaterialLaw.velocity
#print axioms ColdStartV13.VisitMeanForceNativeSmoothPath.mark_joint_C1
#print axioms ColdStartV13.VisitMeanForceNativeSmoothPath.velocity_C1
set_option pp.sorrySource true in
set_option pp.proofs true in
#print ColdStartV13.VisitMeanForceNativeSmoothPath.velocity_C1
