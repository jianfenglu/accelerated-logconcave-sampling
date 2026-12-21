import ColdStartV13.VisitCreatorRMS
import ColdStartV13.VisitGaussianBlocks

/-! Exact seam from the previously checked Gaussian reference block to
the standardized shift in the actual creator-discrepancy theorem. -/
namespace ColdStartV13.VisitShiftReplayMatch

open ColdStartV13.VisitCreatorRMS ColdStartV13.VisitCoupledDiscrepancy
open ColdStartV13.VisitGaussianBlocks ColdStartV13.VisitShiftVariance
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController
open ColdStartV13.VisitStorageBridge ColdStartV13.VisitScales ColdStartV13.VisitShift
open Real

noncomputable section

variable {p d : ℕ}

private theorem correction_sum_local (r : Stored p d) (Q : Addr p→Vec d) :
    correction r Q = ∑ j : Fin r.refs.length, (r.refs.get j).2 • Q (r.refs.get j).1 := by
  unfold correction
  let f := fun aw : Addr p×ℝ => aw.2 • Q aw.1
  have he : List.ofFn (fun i : Fin r.refs.length => f (r.refs.get i)) = r.refs.map f := by
    change List.ofFn (f ∘ r.refs.get) = List.map f r.refs
    rw [← List.map_ofFn,List.ofFn_get]
  change (r.refs.map f).sum = _
  rw [← he,List.sum_ofFn]

def centeredReference (cfg : Config p d) (σ : ℝ) (Q : Addr p→Vec d)
    (Z : Addr p→Space d) (a : Addr p) : Vec d :=
  match cfg.scope.getRow a with
  | some row => Q a + (√σ/row.speed) • WithLp.ofLp (Z a)
  | none => Q a

theorem replay_matches_standardized_shift (q : ℝ) (k : ℕ) (cfg : Config p d)
    (noise : Noise p d) (Q : Addr p→Vec d) (Z : Addr p→Space d)
    (hr : cfg.row.radius≠0) (hw : endpoint (R q (cfg.row.radius*cfg.row.speed))≠0) :
    let σ := ForceTree.noiseVariance (outputWeight p) k
    let N := WithLp.toLp 2 (noise cfg.path .shift)
    let C' := centeredReference cfg σ Q Z
    WithLp.toLp 2 (shiftStandardization q noise k cfg C' Q) =
      referenceProjection q k cfg (packingWithFirst (N,fun j => Z (cfg.row.refs.get j).1)) := by
  intro σ N C'
  let r := cfg.row.radius
  let ω := endpoint (R q (cfg.row.radius*cfg.row.speed))
  let shiftCoeff := √(ω^2-σ*shiftNorm cfg.scope cfg.row^2)
  have hRaw : shiftWith q noise k cfg C'-correction cfg.row Q =
      correction cfg.row (fun a => C' a-Q a)+shiftNoise q noise k cfg := by
    calc
      _ = (shiftWith q noise k cfg C'-shiftWith q noise k cfg Q)+shiftNoise q noise k cfg := by
        unfold shiftWith
        abel
      _ = _ := by rw [coupled_shift_sub]
  ext i
  rw [projection_coord,pack_first_coord]
  simp_rw [pack_tail_coord]
  change (r*ω)⁻¹ * ((shiftWith q noise k cfg C'-correction cfg.row Q) i) =
    (shiftCoeff*N i+∑ j : Fin cfg.row.refs.length,
      √σ*normalizedReference cfg j * (Z (cfg.row.refs.get j).1) i)/ω
  rw [hRaw]
  have hSum : (∑ j : Fin cfg.row.refs.length,
      (cfg.row.refs.get j).2 * (C' (cfg.row.refs.get j).1 i-Q (cfg.row.refs.get j).1 i)) =
      r*(∑ j : Fin cfg.row.refs.length,
        √σ*normalizedReference cfg j * (Z (cfg.row.refs.get j).1) i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    let ad := (cfg.row.refs.get j).1
    let w := (cfg.row.refs.get j).2
    change w*(C' ad i-Q ad i) = r*(√σ*normalizedReference cfg j*(Z ad) i)
    have hRep : normalizedReference cfg j =
        (match cfg.scope.getRow ad with | some a => w/a.speed | none => 0)/r := rfl
    rw [hRep]
    unfold C' centeredReference
    cases cfg.scope.getRow ad with
    | none => simp only [sub_self,mul_zero,zero_div,zero_mul]
    | some a =>
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_sub_cancel_left]
      change w*(√σ/a.speed*((Z ad) i)) = r*(√σ*(w/a.speed/r)*(Z ad) i)
      rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
      field_simp [show r≠0 from hr]
  have he : (correction cfg.row (fun a => C' a-Q a)+shiftNoise q noise k cfg) i =
      r*(∑ j : Fin cfg.row.refs.length,
        √σ*normalizedReference cfg j * (Z (cfg.row.refs.get j).1) i)+r*shiftCoeff*N i := by
    rw [correction_sum_local]
    change ((∑ j : Fin cfg.row.refs.length,
          (cfg.row.refs.get j).2 • (C' (cfg.row.refs.get j).1-Q (cfg.row.refs.get j).1)) i +
        r*shiftCoeff*N i) = _
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    rw [hSum]
  rw [he]
  field_simp [show r≠0 from hr,show ω≠0 from hw]
  ring

end
end ColdStartV13.VisitShiftReplayMatch
