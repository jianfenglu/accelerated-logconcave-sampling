import ColdStartV13.VisitCovectorPairTransport
namespace ColdStartV13.VisitTwoDensityMaterial
open Set
open ColdStartV13.VisitChartDivergence ColdStartV13.VisitCovectorPairTransport
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
set_option maxHeartbeats 500000

theorem div_diff (B : E→E) (hB : ContDiff ℝ 2 B) : Differentiable ℝ (div B) := by
  let A : (E→L[ℝ]E) →ₗ[ℝ] (E→ₗ[ℝ]E) :=
    { toFun := fun M => M.toLinearMap, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let Q := LinearMap.toContinuousLinearMap ((LinearMap.trace ℝ E).comp A)
  have h := Q.differentiable.comp ((hB.fderiv_right (m:=1) (by norm_num)).differentiable_one)
  exact h

theorem relative_material (P S : ℝ×E→ℝ) (t : ℝ)
    (hP : ∀ x,ContDiffAt ℝ 2 P (t,x)) (hS : ∀ x,ContDiffAt ℝ 2 S (t,x))
    (W B : E→E) (hW : ContDiff ℝ 2 W) (hB : ContDiff ℝ 2 B)
    (pPDE : ∀ x,HasDerivAt (fun s=>P (s,x))
      (-div W x - fderiv ℝ (fun z=>P (t,z)) x (W x)) t)
    (sPDE : ∀ x,HasDerivAt (fun s=>S (s,x))
      (-div B x - fderiv ℝ (fun z=>S (t,z)) x (B x)) t)
    (Y : ℝ→E) (hY : HasDerivAt Y (W (Y t)) t) (u : E) :
    let L := fun z => P z-S z
    let J := fun z => -S (t,z)
    let V := fun x => W x-B x
    let x := Y t
    HasDerivAt (fun s => spaceRead L u (s,Y s))
      (fderiv ℝ (fderiv ℝ J) x u (V x) - dir (fun y=>L (t,y)) (fderiv ℝ B x u) x
        - dir (div V) u x - dir (fun y=>P (t,y)) (fderiv ℝ V x u) x) t := by
  intro L J V x
  have hj (z : E) : ContDiffAt ℝ 2 (fun y => S (t,y)) z := (hS z).comp z (contDiffAt_const.prodMk contDiffAt_id)
  have hp (z : E) : ContDiffAt ℝ 2 (fun y => P (t,y)) z := (hP z).comp z (contDiffAt_const.prodMk contDiffAt_id)
  have hJ : ContDiff ℝ 2 J := contDiff_iff_contDiffAt.mpr fun z => (hj z).neg
  have hw := hW.differentiable (by norm_num)
  have hb := hB.differentiable (by norm_num)
  have hV : ContDiff ℝ 2 V := hW.sub hB
  have hsum (z : E) : B z+V z = W z := by simp [V]
  have hL : ∀ z,ContDiffAt ℝ 2 L (t,z) := fun z => (hP z).sub (hS z)
  have hdL (z : E) : fderiv ℝ (fun y=>L (t,y)) z =
      fderiv ℝ (fun y=>P (t,y)) z - fderiv ℝ (fun y=>S (t,y)) z :=
    (((hp z).differentiableAt (by norm_num)).hasFDerivAt.sub ((hj z).differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hdJ (z : E) : fderiv ℝ J z = -fderiv ℝ (fun y=>S (t,y)) z :=
    ((hj z).differentiableAt (by norm_num)).hasFDerivAt.neg.fderiv
  have hdiv (z : E) : div V z = div W z-div B z := by
    unfold div
    rw [show fderiv ℝ V z = fderiv ℝ W z - fderiv ℝ B z from ((hw z).hasFDerivAt.sub (hb z).hasFDerivAt).fderiv]
    exact map_sub (LinearMap.trace ℝ E) _ _
  have hRate (z : E) : timeRate L t z = -div V z -
      fderiv ℝ (fun y=>L (t,y)) z (B z+V z)+fderiv ℝ J z (V z) := by
    have hh := ((hL z).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
    have e : timeRate L t z =
        (-div W z - fderiv ℝ (fun y=>P (t,y)) z (W z)) -
        (-div B z - fderiv ℝ (fun y=>S (t,y)) z (B z)) := hh.unique ((pPDE z).sub (sPDE z))
    rw [e,hdiv,hsum,hdL,hdJ]
    simp only [V,neg_apply,sub_apply,map_sub]; ring
  have h := material_reaction L t J B V (div V) Y u hL hJ hb (hV.differentiable (by norm_num))
    (div_diff V hV) hRate ((hsum _).symm ▸ hY)
  apply h.congr_deriv
  change _ - _ - _ + (fderiv ℝ J x - fderiv ℝ (fun y=>L (t,y)) x) (fderiv ℝ V x u) = _
  rw [hdJ,hdL]
  simp only [neg_apply,sub_apply,dir,hdL]
  ring
end
end ColdStartV13.VisitTwoDensityMaterial
#print axioms ColdStartV13.VisitTwoDensityMaterial.relative_material
