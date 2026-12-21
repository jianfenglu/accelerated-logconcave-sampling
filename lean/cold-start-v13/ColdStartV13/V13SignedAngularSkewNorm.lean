import ColdStartV13.GaussianHilbertSchmidt
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology
namespace ColdStartV13.SignedAngularSkewNorm
noncomputable section
variable {W E:Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def skewBank (J:W→L[ℝ]W) (H:E→L[ℝ]E) (h d:E→L[ℝ]W):W→L[ℝ]W :=
  J.comp (((h.comp H).comp d.adjoint - (d.comp H).comp h.adjoint).comp J.adjoint)

/-- Copy the actual differentiated gain cross term exactly. The
ordinary operator price contains both tangents and no trace. -/
theorem skewBank_norm (J:W→L[ℝ]W) (H:E→L[ℝ]E) (h d:E→L[ℝ]W):
    ‖skewBank J H h d‖≤2*‖J‖^2*‖H‖*‖h‖*‖d‖:=by
  let K:W→L[ℝ]W:=(h.comp H).comp d.adjoint - (d.comp H).comp h.adjoint
  have hK:‖K‖≤2*‖H‖*‖h‖*‖d‖:=by
    have h₁:=((h.comp H).opNorm_comp_le d.adjoint).trans
      (mul_le_mul_of_nonneg_right (h.opNorm_comp_le H) (norm_nonneg _))
    have h₂:=((d.comp H).opNorm_comp_le h.adjoint).trans
      (mul_le_mul_of_nonneg_right (d.opNorm_comp_le H) (norm_nonneg _))
    simp only [ContinuousLinearMap.adjoint.norm_map] at h₁ h₂
    refine (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
    ring
  have h:‖J.comp (K.comp J.adjoint)‖≤‖J‖*((2*‖H‖*‖h‖*‖d‖)*‖J‖):=
    (J.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
      ((K.opNorm_comp_le _).trans (mul_le_mul hK (by rw [ContinuousLinearMap.adjoint.norm_map])
        (norm_nonneg _) (by positivity))) (norm_nonneg _))
  exact h.trans_eq (by ring)

theorem skewBank_skew (J:W→L[ℝ]W) {H:E→L[ℝ]E} (hH:H.adjoint=H) (h d:E→L[ℝ]W) :
    (skewBank J H h d).adjoint = -skewBank J H h d :=by
  simp only [skewBank,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
    map_sub,hH,ContinuousLinearMap.comp_assoc]
  ext w
  simp only [ContinuousLinearMap.comp_apply,sub_apply,map_sub,neg_apply,neg_sub]
end
end ColdStartV13.SignedAngularSkewNorm
#print axioms ColdStartV13.SignedAngularSkewNorm.skewBank_norm
#print axioms ColdStartV13.SignedAngularSkewNorm.skewBank_skew

