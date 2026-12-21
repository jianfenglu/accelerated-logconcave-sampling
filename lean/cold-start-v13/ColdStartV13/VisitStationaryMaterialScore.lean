import ColdStartV13.VisitGainDivergenceCancellation
import ColdStartV13.VisitMovingRelativeNativeScore
namespace ColdStartV13.VisitStationaryMaterialScore
open ColdStartV13.VisitChartDivergence ColdStartV13.VisitCovectorPairTransport
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxHeartbeats 450000
theorem stationary_material (P : ℝ×E→ℝ) (J : E→ℝ) (t : ℝ)
    (hP : ∀ x,ContDiffAt ℝ 2 P (t,x)) (hJ : ContDiff ℝ 2 J)
    (W : E→E) (hW : Differentiable ℝ W) (hdiv : Differentiable ℝ (div W))
    (hPDE : ∀ x,HasDerivAt (fun s=>P (s,x))
      (-div W x - fderiv ℝ (fun z=>P (t,z)) x (W x)) t)
    (Y : ℝ→E) (hY : HasDerivAt Y (W (Y t)) t) (u : E) :
    let L := fun z : ℝ×E => P z + J z.2
    let x := Y t
    HasDerivAt (fun s=> spaceRead L u (s,Y s))
      (fderiv ℝ (fderiv ℝ J) x u (W x) - dir (div W) u x -
       dir (fun y=>P (t,y)) (fderiv ℝ W x u) x) t := by
  intro L x
  let B := fun _ : E => (0:E)
  have hJs := hJ.comp (contDiff_snd : ContDiff ℝ 2 (Prod.snd : ℝ×E→E))
  have hL (z : E) : ContDiffAt ℝ 2 L (t,z) := (hP z).add hJs.contDiffAt
  have hp (z : E) : ContDiffAt ℝ 2 (fun y => P (t,y)) z := (hP z).comp z (contDiffAt_const.prodMk contDiffAt_id)
  have hdL (z : E) : fderiv ℝ (fun y=>L (t,y)) z = fderiv ℝ (fun y=>P (t,y)) z + fderiv ℝ J z :=
    (((hp z).differentiableAt (by norm_num)).hasFDerivAt.add (hJ.differentiable (by norm_num) z).hasFDerivAt).fderiv
  have hQ (z : E) : timeRate L t z = -div W z -
      fderiv ℝ (fun y=>L (t,y)) z (B z+W z)+fderiv ℝ J z (W z) := by
    have hh := ((hL z).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
    have he : timeRate L t z = -div W z - fderiv ℝ (fun y=>P (t,y)) z (W z) :=
      hh.unique ((hPDE z).add_const (J z))
    rw [he,hdL]; simp only [B,zero_add,add_apply]; ring
  have h := material_reaction L t J B W (div W) Y u hL hJ (differentiable_const _) hW hdiv hQ
    (by simpa only [B,zero_add] using hY)
  apply h.congr_deriv
  change _ - _ - _ + (fderiv ℝ J x-fderiv ℝ (fun y=>L (t,y)) x) (fderiv ℝ W x u) = _
  rw [hdL]
  have hb (y : E) : fderiv ℝ B y = 0 := (hasFDerivAt_const (0:E) y).fderiv
  simp only [hb,zero_apply,map_zero,sub_zero,sub_apply,add_apply,dir]
  dsimp only [x]
  ring
end
end ColdStartV13.VisitStationaryMaterialScore
#print axioms ColdStartV13.VisitStationaryMaterialScore.stationary_material
