import ColdStartV13.ImplicitInverseHessian
import Mathlib.Analysis.Calculus.MeanValue
import ColdStartV13.ComparisonTableTree

/-! Lipschitz first derivatives along the genuine row fixed point, with
bounds under finite sums, product rows, and composition. -/
namespace ColdStartV13.ClockC11
open ColdStartV13.ImplicitRowMap ColdStartV13.ImplicitInverseHessian ColdStartV13.ComparisonTableTree
open scoped ContDiff NNReal
noncomputable section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Cap (f : E→F) : Prop where
  diff : Differentiable ℝ f
  lip : ∃ L : NNReal, LipschitzWith L f
  dlip : ∃ M : NNReal, LipschitzWith M (fderiv ℝ f)

theorem of_linear (A : E→L[ℝ] F) : Cap A := by
  refine ⟨A.differentiable,⟨‖A‖₊,A.lipschitzWith⟩,⟨0,?_⟩⟩
  have he : (fderiv ℝ (⇑A)) = fun _ => A := funext fun _ => A.hasFDerivAt.fderiv
  rw [he]
  exact LipschitzWith.const _

theorem of_affine (A : E→L[ℝ] F) (b : F) : Cap (fun x => b+A x) := by
  refine ⟨(differentiable_const (c:=b)).add A.differentiable,⟨0+‖A‖₊,(LipschitzWith.const b).add A.lipschitzWith⟩,⟨0,?_⟩⟩
  have h : (fderiv ℝ (fun x => b+A x)) = fun _ => A := funext fun z =>
    ((A.hasFDerivAt (x:=z)).const_add b).fderiv
  rw [h]
  exact LipschitzWith.const _

theorem of_hessian {f : E→F} {L K : NNReal} (h : ContDiff ℝ 2 f) (hL : LipschitzWith L f)
    (hK : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖≤(K:ℝ)) : Cap f := by
  refine ⟨h.differentiable (by norm_num),⟨L,hL⟩,⟨K,?_⟩⟩
  apply lipschitzWith_of_nnnorm_fderiv_le ((h.fderiv_right (m:=1) (by norm_num)).differentiable one_ne_zero)
  exact fun x => NNReal.coe_le_coe.mp (hK x)

theorem Cap.comp {f : F→G} {g : E→F} (hf : Cap f) (hg : Cap g) : Cap (f∘g) := by
  obtain ⟨hdf,⟨L,hL⟩,⟨M,hM⟩⟩ := hf
  obtain ⟨hdg,⟨l,hl⟩,⟨m,hm⟩⟩ := hg
  refine ⟨hdf.comp hdg,⟨L*l,hL.comp hl⟩,⟨L*m+M*l^2,?_⟩⟩
  let D := fun x : E => fderiv ℝ f (g x)
  let P := fun x : E => fderiv ℝ g x
  have hval (x : E) : fderiv ℝ (f∘g) x = (D x).comp (P x) :=
    ((hdf (g x)).hasFDerivAt.comp x (hdg x).hasFDerivAt).fderiv
  have hD (x y : E) : (D x).comp (P x)-(D y).comp (P y) =
      (D x).comp (P x-P y)+(D x-D y).comp (P y) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [sub_apply,add_apply,ContinuousLinearMap.comp_apply,map_sub]
    abel
  have hDf (x : E) : ‖D x‖≤L := (hdf (g x)).hasFDerivAt.le_of_lipschitz hL
  have hDg (x : E) : ‖P x‖≤l := (hdg x).hasFDerivAt.le_of_lipschitz hl
  refine LipschitzWith.of_dist_le_mul fun x y=> ?_
  rw [dist_eq_norm,dist_eq_norm,hval,hval,hD]
  refine (norm_add_le _ _).trans ?_
  calc
    _ ≤ ‖D x‖*‖P x-P y‖+‖D x-D y‖*‖P y‖ :=
      add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ (L:ℝ)*((m:ℝ)*‖x-y‖)+(M:ℝ)*((l:ℝ)*‖x-y‖)*(l:ℝ) := by
      gcongr
      · exact hDf _
      · exact hm.norm_sub_le x y
      · exact (hM.norm_sub_le (g x) (g y)).trans
          (mul_le_mul_of_nonneg_left (hl.norm_sub_le x y) M.coe_nonneg)
      · exact hDg _
    _ = _ := by push_cast; ring

theorem Cap.add {f g : E→F} (hf : Cap f) (hg : Cap g) : Cap (f+g) := by
  obtain ⟨hdf,⟨L,hL⟩,⟨M,hM⟩⟩ := hf
  obtain ⟨hdg,⟨l,hl⟩,⟨m,hm⟩⟩ := hg
  refine ⟨hdf.add hdg,⟨L+l,hL.add hl⟩,⟨M+m,?_⟩⟩
  have h : fderiv ℝ (f+g) = fderiv ℝ f+fderiv ℝ g := funext fun x =>
    ((hdf x).hasFDerivAt.add (hdg x).hasFDerivAt).fderiv
  rw [h]
  exact hM.add hm

theorem Cap.sub {f g : E→F} (hf : Cap f) (hg : Cap g) : Cap (f-g) := by
  obtain ⟨hdf,⟨L,hL⟩,⟨M,hM⟩⟩ := hf
  obtain ⟨hdg,⟨l,hl⟩,⟨m,hm⟩⟩ := hg
  refine ⟨hdf.sub hdg,⟨L+l,hL.sub hl⟩,⟨M+m,?_⟩⟩
  have h : fderiv ℝ (f-g) = fderiv ℝ f-fderiv ℝ g := funext fun x =>
    ((hdf x).hasFDerivAt.sub (hdg x).hasFDerivAt).fderiv
  rw [h]
  exact hM.sub hm

theorem cap_pi {ι : Type*} [Fintype ι] (f : ι→E→F) (hf : ∀ i,Cap (f i)) :
    Cap (fun x => fun i => f i x) := by
  classical
  choose L hL using fun i => (hf i).lip
  choose K hK using fun i => (hf i).dlip
  have hdiff (i : ι) := (hf i).diff
  refine ⟨differentiable_pi.mpr hdiff,⟨∑ i,L i,?_⟩,⟨∑ i,K i,?_⟩⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm,dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    exact ((hL i).norm_sub_le x y).trans (mul_le_mul_of_nonneg_right
      (NNReal.coe_le_coe.mpr (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ i))) (norm_nonneg _))
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm,dist_eq_norm,fderiv_pi (fun i => hdiff i x),fderiv_pi (fun i => hdiff i y)]
    have he : (ContinuousLinearMap.pi (fun i => fderiv ℝ (f i) x)) -
        (ContinuousLinearMap.pi (fun i => fderiv ℝ (f i) y)) =
        ContinuousLinearMap.pi (fun i => fderiv ℝ (f i) x-fderiv ℝ (f i) y) := by
      ext z i
      rfl
    rw [he]
    refine ContinuousLinearMap.norm_pi_le_of_le ?_ (by positivity)
    intro i
    exact ((hK i).norm_sub_le x y).trans (mul_le_mul_of_nonneg_right
      (NNReal.coe_le_coe.mpr (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ i))) (norm_nonneg _))

theorem cap_inverse {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {R S : B→B} (hR : Cap R) (hS : Differentiable ℝ S)
    (hRS : ∀ x,R (S x)=x) (hSR : ∀ x,S (R x)=x) {K : NNReal} (hLip : LipschitzWith K S) :
    Cap S := by
  obtain ⟨L,hDL⟩ := hR.dlip
  exact ⟨hS,⟨K,hLip⟩,⟨K^3*L,inverse_derivative_lipschitz hRS hSR hR.diff hS hLip hDL⟩⟩

end
end ColdStartV13.ClockC11
