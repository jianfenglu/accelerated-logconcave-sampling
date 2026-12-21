import ColdStartV13.VisitMovingColumnPair
import ColdStartV13.VisitStationaryMaterialScore
import ColdStartV13.VisitJointPairAdjoint
namespace ColdStartV13.VisitMovingPairMaterial
open Filter Set
open scoped Topology
open ColdStartV13.VisitCovectorPairTransport (spaceRead)
open ColdStartV13.VisitEulerianDensityPair ColdStartV13.VisitStationaryMaterialScore
open ColdStartV13.VisitNativePairAdjoints ColdStartV13.VisitMovingColumnPair ColdStartV13.VisitChartDivergence
open ColdStartV13.VisitJointPairAdjoint
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxHeartbeats 750000
def test (L : ℝ×E→ℝ) (u v : ℝ→E) (w : ℝ×E) :=
  dir (slice L w.1) (u w.1) w.2 * dir (slice L w.1) (v w.1) w.2
theorem one_slice (L : ℝ×E→ℝ) (r : E) (w : ℝ×E) (hL : DifferentiableAt ℝ L w) :
    dir (slice L w.1) r w.2 = spaceRead L r w := by
  exact congrArg (fun a : E→L[ℝ]ℝ=>a r)
    ((hL.hasFDerivAt.comp w.2 (hasFDerivAt_prodMk_right w.1 w.2)).fderiv)
theorem as_full_germ (L : ℝ×E→ℝ) (u v : ℝ→E) (w : ℝ×E) (hL : ContDiffAt ℝ 2 L w) :
    test L u v =ᶠ[𝓝 w] fun z=>spaceRead L (u z.1) z*spaceRead L (v z.1) z := by
  filter_upwards [hL.eventually (by simp)] with z hz
  exact congrArg₂ (·*·) (one_slice L _ z (hz.differentiableAt (by norm_num))) (one_slice L _ z (hz.differentiableAt (by norm_num)))
theorem test_diff (L : ℝ×E→ℝ) (u v : ℝ→E) (t : ℝ) (x : E) (hL : ContDiffAt ℝ 2 L (t,x))
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    DifferentiableAt ℝ (test L u v) (t,x) := by
  have hD := (hL.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have hR (u : ℝ→E) (hu : DifferentiableAt ℝ u t) :
      DifferentiableAt ℝ (fun z : ℝ×E=>spaceRead L (u z.1) z) (t,x) :=
    hD.clm_apply ((differentiableAt_const (0:ℝ)).prodMk (hu.comp (t,x) (g:=u) (f:=Prod.fst) differentiableAt_fst))
  exact ((hR u hu).mul (hR v hv)).congr_of_eventuallyEq (as_full_germ L u v _ hL)
theorem test_material (L : ℝ×E→ℝ) (u v : ℝ→E) (t : ℝ) (x w : E) (du dv : E)
    (hL : ContDiffAt ℝ 2 L (t,x)) (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t)
    (R : E→ℝ) (hR : ∀ a, HasDerivAt (fun s=>spaceRead L a (s,tangent t x w s)) (R a) t) :
    let D := fun a=>dir (slice L t) a x
    HasDerivAt (fun s=>test L u v (s,tangent t x w s))
      (D du*D (v t) + D (u t)*D dv + D (v t)*R (u t) + D (u t)*R (v t)) t := by
  intro D
  have h1 := moving_dir L t x w u du hL hu (R (u t)) (hR _)
  have h2 := moving_dir L t x w v dv hL hv (R (v t)) (hR _)
  have hext := as_full_germ L u v (t,x) hL
  let γ := fun s=>(s,tangent t x w s)
  have hγ : Tendsto γ (𝓝 t) (𝓝 (t,x)) := by
    have hc : Continuous γ := by dsimp [γ,tangent]; fun_prop
    simpa only [ContinuousAt,γ,tangent,sub_self,zero_smul,add_zero] using hc.continuousAt (x:=t)
  have H := (h1.mul h2).congr_of_eventuallyEq (hext.comp_tendsto hγ)
  apply H.congr_deriv
  have hd (a : E) : spaceRead L a (t,x)=D a := (one_slice L a _ (hL.differentiableAt (by norm_num))).symm
  simp only [VisitMovingColumnPair.read,tangent,sub_self,zero_smul,add_zero,hd]
  ring
end
end ColdStartV13.VisitMovingPairMaterial
#print axioms ColdStartV13.VisitMovingPairMaterial.test_material
#print axioms ColdStartV13.VisitMovingPairMaterial.test_diff
