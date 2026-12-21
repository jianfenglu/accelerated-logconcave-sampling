import ColdStartV13.VisitMovingPairMaterial
import ColdStartV13.VisitRelativePairAdjoint
namespace ColdStartV13.VisitPathMaterialPair
open Set Filter
open scoped Topology
open ColdStartV13.VisitMovingColumnPair ColdStartV13.VisitMovingPairMaterial ColdStartV13.VisitEulerianDensityPair
open ColdStartV13.VisitCovectorPairTransport (spaceRead)
open ColdStartV13.VisitNativePairAdjoints ColdStartV13.VisitJointPairAdjoint ColdStartV13.VisitRelativePairAdjoint
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxHeartbeats 850000
theorem moving (L : ℝ×E→ℝ) (t : ℝ) (y : ℝ→E) (w : E) (hy : HasDerivAt y w t)
    (u : ℝ→E) (du : E) (hL : ContDiffAt ℝ 2 L (t,y t)) (hu : HasDerivAt u du t) (m : ℝ)
    (hm : HasDerivAt (fun s=>spaceRead L (u t) (s,y s)) m t) :
    HasDerivAt (fun s=>spaceRead L (u s) (s,y s)) (m+spaceRead L du (t,y t)) t := by
  have hd := ((hL.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  let D := fderiv ℝ (fderiv ℝ L) (t,y t) (1,w)
  have ha : HasDerivAt (fun s=>fderiv ℝ L (s,y s)) D t := hd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hy)
  have hfix : D (0,u t) = m := by simpa using (ha.clm_apply (hasDerivAt_const t ((0:ℝ),u t))).unique hm
  have h := ha.clm_apply ((hasDerivAt_const t (0:ℝ)).prodMk hu)
  apply h.congr_deriv
  change D (0,u t)+_=_
  rw [hfix]; rfl
theorem product (L : ℝ×E→ℝ) (t : ℝ) (y : ℝ→E) (w : E) (hy : HasDerivAt y w t)
    (u v : ℝ→E) (du dv : E) (hL : ContDiffAt ℝ 2 L (t,y t)) (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t)
    (M : E→ℝ) (hm : ∀a,HasDerivAt (fun s=>spaceRead L a (s,y s)) (M a) t) :
    let D := fun a=>dir (slice L t) a (y t)
    HasDerivAt (fun s=>test L u v (s,y s))
      (D du*D (v t) + D (u t)*D dv + D (v t)*M (u t) + D (u t)*M (v t)) t := by
  intro D
  have h₁ := moving L t y w hy u du hL hu (M _) (hm _)
  have h₂ := moving L t y w hy v dv hL hv (M _) (hm _)
  have he := (as_full_germ L u v (t,y t) hL).comp_tendsto ((hasDerivAt_id t).prodMk hy).continuousAt.tendsto
  apply ((h₁.mul h₂).congr_of_eventuallyEq he).congr_deriv
  have hread (a : E) : spaceRead L a (t,y t)=D a := (one_slice L a _ (hL.differentiableAt (by norm_num))).symm
  simp only [hread]
  ring
end
end ColdStartV13.VisitPathMaterialPair
#print axioms ColdStartV13.VisitPathMaterialPair.product
