import ColdStartV13.VisitTwoDensityMaterial
import ColdStartV13.VisitInitialReferencePDE
import ColdStartV13.VisitActualInitialTimePDE
namespace ColdStartV13.VisitMovingRelativeNativeScore
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology
open ColdStartV13.VisitChartDivergence ColdStartV13.VisitChartContinuity ColdStartV13.VisitTimeChartJacobi
open ColdStartV13.VisitTimeChartContinuity ColdStartV13.VisitMovingDensityScore
open ColdStartV13.VisitTwoDensityMaterial ColdStartV13.VisitCovectorPairTransport
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitInitialReferencePDE ColdStartV13.VisitHeatJointLogTransport
open ColdStartV13.VisitComplementDensity ColdStartV13.HeatEquation
open ColdStartV13.FisherHeatPointwise ColdStartV13.VisitLiteralTimeVelocity
open ColdStartV13.RelativeDeBruijn
noncomputable section
set_option maxHeartbeats 600000

theorem ref_log_smooth {d n : ℕ} (P : Measure (Space d)) [IsProbabilityMeasure P]
    (R : Space d→L[ℝ]ArraySpace n d) (t : ℝ) (ht : 0<1-t^2) (y : State d n) :
    ContDiffAt ℝ 2 (fun z : ℝ×State d n => Real.log (rdens P R z.1 z.2)) (t,y) := by
  let U := fun z : ℝ×State d n => 1-z.1^2
  let C := fun z : ℝ×State d n => z.2.1 +z.1 • R.adjoint z.2.2
  have hU : ContDiff ℝ 2 U := contDiff_const.sub (contDiff_fst.pow 2)
  have hC : ContDiff ℝ 2 C := (contDiff_fst.comp contDiff_snd).add
    (contDiff_fst.smul (R.adjoint.contDiff.comp (contDiff_snd.comp contDiff_snd)))
  have hH := (log_joint P 2 (U (t,y),C (t,y)) ht).comp (t,y) (hU.prodMk hC).contDiffAt
  have hG := ((stdDensity_contDiff (E:=ArraySpace n d)).log (fun z => (stdDensity_pos z).ne')).comp
    (contDiff_snd.comp contDiff_snd : ContDiff ℝ 2 (fun z : ℝ×State d n => z.2.2))
  apply (hH.add hG.contDiffAt).congr_of_eventuallyEq
  filter_upwards [hU.continuous.continuousAt (Ioi_mem_nhds ht)] with z hz
  exact Real.log_mul ((gaussian_density_contDiff_pos P hz).2 _).ne' (stdDensity_pos _).ne'

theorem ref_field_C2 {d n : ℕ} (P : Measure (Space d)) [IsProbabilityMeasure P]
    (R : Space d→L[ℝ]ArraySpace n d) (t : ℝ) (ht : 0<1-t^2) :
    ContDiff ℝ 2 (initVel (logDensity P (1-t^2)) R t) := by
  have hh := logDensity_contDiff P ht 3
  have hg : ContDiff ℝ 2 (gradient (logDensity P (1-t^2))) :=
    (toDual ℝ (Space d)).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      (hh.fderiv_right (m:=2) (by norm_num))
  have hc : ContDiff ℝ 2 (center R t) := contDiff_fst.add
    ((R.adjoint.contDiff.comp contDiff_snd).const_smul t)
  exact contDiff_const.prodMk (R.contDiff.comp (hg.comp hc))

theorem velocity_C2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ×E→E) (hF : ContDiff ℝ 3 F) (t : ℝ) (e : E≃E) (hi : ContDiff ℝ 3 e.symm) :
    ContDiff ℝ 2 (adv F e t) := by
  have hf := hF.fderiv_right (m:=2) (by norm_num)
  have he := (ContinuousLinearMap.apply ℝ E ((1:ℝ),(0:E))).contDiff.comp hf
  exact he.comp (contDiff_const.prodMk (hi.of_le (by norm_num)))

/-- A fixed-source moving chart gives the traced material score without
postulating its derivative, the reference PDE, or any conditional IBP. -/
theorem time_score {d n : ℕ} (F : ℝ×State d n→State d n) (hF : ContDiff ℝ 3 F) (e : ℝ→State d n≃State d n)
    (D : Set ℝ) (hD : IsOpen D) (he : ∀ t∈D, ∀ z,e t z=F (t,z))
    (hf : ∀ t∈D,ContDiff ℝ 3 (e t)) (hi : ∀ t∈D,ContDiff ℝ 3 (e t).symm)
    (p : State d n→ℝ) (hp : ContDiff ℝ 2 p) (hpos : ∀ z,0<p z)
    (P : Measure (Space d)) [IsProbabilityMeasure P] (R : Space d→L[ℝ]ArraySpace n d)
    (hR : R.adjoint.comp R = ContinuousLinearMap.id ℝ (Space d))
    (t : ℝ) (ht : t∈D) (hu : 0<1-t^2) (z u : State d n) :
    let ρ := fun w : ℝ×State d n => Real.log (obs (e w.1) p w.2)
    let Rf := fun w : ℝ×State d n => Real.log (rdens P R w.1 w.2)
    let L := fun w => ρ w-Rf w
    let J := fun y => -Rf (t,y)
    let W := adv F (e t) t
    let B := initVel (logDensity P (1-t^2)) R t
    let V := fun x => W x-B x
    let y := F (t,z)
    HasDerivAt (fun s => spaceRead L u (s,F (s,z)))
      (fderiv ℝ (fderiv ℝ J) y u (V y) - dir (fun w=>L (t,w)) (fderiv ℝ B y u) y
        - dir (div V) u y - dir (fun w=>ρ (t,w)) (fderiv ℝ V y u) y) t := by
  intro ρ Rf L J W B V y
  let μ := vol d n
  let : μ.IsAddHaarMeasure := by dsimp [μ,vol]; infer_instance
  obtain ⟨_,hG,_⟩ := moving_density_score μ F hF e D hD he hf hi p hp hpos
  have hρ (x : State d n) : ContDiffAt ℝ 2 ρ (t,x) := ((hG t ht x).1).log (hG t ht x).2.1.ne'
  obtain ⟨_,hW⟩ := moving_density_continuity μ F hF e D hD he hf hi p hp hpos
  have hY : HasDerivAt (fun s => F (s,z)) (W y) t := by
    have h := ((hF.differentiable (by norm_num) (t,z)).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
    change HasDerivAt _ (vel F t ((e t).symm (F (t,z)))) t
    rw [← he t ht z, Equiv.symm_apply_apply]
    exact h
  exact relative_material ρ Rf t hρ (ref_log_smooth P R t hu) W B (velocity_C2 F hF t _ (hi t ht))
    (ref_field_C2 P R t hu) (hW t ht) (initial_reference_continuity P R hR t hu)
    (fun s=>F (s,z)) hY u
end
end ColdStartV13.VisitMovingRelativeNativeScore
#print axioms ColdStartV13.VisitMovingRelativeNativeScore.time_score
