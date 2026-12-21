import ColdStartV13.VisitInitialMaterialHeat
import ColdStartV13.VisitInitialLieForce
/-! Centered closed formula for the literal first Lie field, pointwise everywhere. -/
namespace ColdStartV13.VisitInitialStaticFirstJet
open Set Filter MeasureTheory InnerProductSpace
open ColdStartV13.VisitInitialMaterialHeat ColdStartV13.VisitInitialLieForce
open ColdStartV13.GibbsCurvature ColdStartV13.CurvatureBridge ColdStartV13.ForceMixing
open ColdStartV13.GainActualForwardClock
open scoped Topology Laplacian
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
set_option maxHeartbeats 1000000 in
theorem actual_first_lie_field {U : E→ℝ} {κ a : ℝ}
    (hk : 1 ≤ κ) (ha : 0<a)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x - fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (X w : E) {v : ℝ} (hv : (v/2)^2<1) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F
    let g := v/2
    let s := Real.sqrt (1-g^2)
    let y := X+g • w
    jet f X 1 (v,w) = (1/2:ℝ) • (fderiv ℝ (f s) y (w+g • f s y) - g • Δ (f s) y) := by
  classical
  intro F f g s y
  let η := (-1/2:ℝ) • f s y
  let A := fun t : ℝ => w+(t-v) • η
  have hAv : A v=w := by simp [A]
  have hA : HasDerivAt A η v := by
    simpa [A] using (((hasDerivAt_id v).sub_const v).smul_const η).const_add w
  let hfs := actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 2
  have hp : (s,y) ∈ Ioi (0:ℝ) ×ˢ (univ : Set E) := ⟨Real.sqrt_pos.mpr (sub_pos.mpr hv),trivial⟩
  have hF := hfs.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hp)
  have hsp : ContDiffAt ℝ 2 (f s) y := hF.comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hgD : DifferentiableAt ℝ (fun p : ℝ×E => Real.sqrt (1-(p.1/2)^2)) (v,w) :=
    ((differentiableAt_const (1:ℝ)).sub (((show DifferentiableAt ℝ (fun p : ℝ×E => p.1/2) (v,w) by fun_prop)).pow 2)).sqrt (sub_pos.mpr hv).ne'
  have hyD : DifferentiableAt ℝ (fun p : ℝ×E => X+(p.1/2) • p.2) (v,w) := by fun_prop
  have hfst : DifferentiableAt ℝ (Function.uncurry f) (s,y) := hF.differentiableAt (by norm_num)
  let G := fun p : ℝ×E => (Real.sqrt (1-(p.1/2)^2), X+(p.1/2) • p.2)
  have hGD : DifferentiableAt ℝ G (v,w) := hgD.prodMk hyD
  have hfst' : DifferentiableAt ℝ (Function.uncurry f) (G (v,w)) := hfst
  have hraw : DifferentiableAt ℝ (raw f X) (v,w) := hfst'.comp (v,w) hGD
  have hrA : HasFDerivAt (raw f X) (fderiv ℝ (raw f X) (v,w)) (v,A v) := by rw [hAv]; exact hraw.hasFDerivAt
  have hj := hrA.comp_hasDerivAt v ((hasDerivAt_id v).prodMk hA)
  change HasDerivAt (fun t => raw f X (t,A t)) (jet f X 1 (v,w)) v at hj
  let b := stdOrthonormalBasis ℝ E
  apply ext_inner_left_basis b.toBasis
  intro i
  let T := innerSL ℝ (b i)
  let P := forceCoord F (1-g^2) (b i)
  have hP : P = T ∘ f s := funext fun p => real_inner_comm _ _
  have hdP : fderiv ℝ P y = T.comp (fderiv ℝ (f s) y) := by
    rw [hP]
    exact (T.hasFDerivAt.comp y (hsp.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hΔ : Δ P y = T (Δ (f s) y) := by rw [hP]; exact hsp.laplacian_CLM_comp_left
  have hAc : HasDerivAt A ((-1/2:ℝ) • f s (X+g • A v)) v := by rwa [hAv]
  have hcoord := actual_root_material_derivative hk ha hU hsc hLip x₀ hmode b i X A hv hAc
  have hreal := T.hasFDerivAt.comp_hasDerivAt v hj
  have he : (fun t => forceCoord F (1-(t/2)^2) (b i) (X+(t/2) • A t)) =
      T ∘ (fun t => raw f X (t,A t)) := funext fun t => real_inner_comm _ _
  rw [he,hAv] at hcoord
  have hEq := hreal.unique hcoord
  change T (jet f X 1 (v,w)) =
    ((fderiv ℝ P y) (w+g • f s y)-g*(Δ P y))/2 at hEq
  rw [hdP,hΔ] at hEq
  change T _ = T _
  rw [hEq,map_smul,map_sub,map_smul]
  let h := T (fderiv ℝ (f s) y (w+g • f s y))-g*T (Δ (f s) y)
  change h/2=(1/2:ℝ)*h
  ring
end
end ColdStartV13.VisitInitialStaticFirstJet
