import ColdStartV13.RegSpacePathForces
import ColdStartV13.ImplicitRowVolterraJet

/-!
# Actual positive-width posterior Volterra solution and its jets
-/

namespace ColdStartV13.RegSpaceVolterraAnalytic

open Filter Set MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowTaylor
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowVolterraJet
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.RegSpacePathForces
open scoped ContDiff

noncomputable section

variable {ι X : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

set_option maxHeartbeats 1000000 in
/-- An actual analytic solution to the positive-width scalar
continuum feedback equation, with its true Volterra integral
formula on every prefix. The coefficients are not discretized. -/
theorem actual_posterior_volterra_solution (F : V ι→ℝ) {a : NNReal} (ha : 0<a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ univ F)
    (hL : LipschitzWith a (fderiv ℝ F)) (hZ : Integrable (fun z=>Real.exp (-F z)) volume)
    (r : C(UnitInterval,ℝ)) (hr : ∀ t,0<r t) {R : NNReal} (hR : 0<R)
    (hRr : ∀ t,2*(R:ℝ)≤r t)
    (A : ℝ→ℝ) (hA : IntegrableOn A (Icc 0 1) volume) {L : NNReal}
    (hMass : (∫ t in Icc (0:ℝ) 1, |A t|)≤(L:ℝ)) (hsmall : (a:ℝ)*(L:ℝ)≤1/8)
    (d : X→C(UnitInterval,V ι)) (hd : ContDiff ℝ ω d) :
    ∃ Y : X→C(UnitInterval,V ι), ContDiff ℝ ω Y ∧
      (∀ x t, Y x t-d x t = ∫ s in Icc 0 (t:ℝ),
        A s • extend (pathForce F hZ r hr (Y x)) s) ∧
      (∀ x (n : ℕ) (v : Fin n→X) t,
        jet (fun y=>Y y t-d y t) x n v =
          ∫ s in Icc 0 (t:ℝ), A s •
            extend (jet (fun y=>pathForce F hZ r hr (Y y)) x n v) s) := by
  let Pfx := prefixCLM (E:=V ι) A hA
  have hV : ‖Pfx‖₊≤L := by exact_mod_cast (prefixCLM_norm (E:=V ι) A hA).trans hMass
  have hb : L*(2*a)<1 := by
    have h : (L:ℝ)*(2*(a:ℝ))<1 := by nlinarith
    exact_mod_cast h
  obtain ⟨Y,hY,hEq⟩ := actual_path_solution F ha hF hcv hL hZ r hr hR hRr Pfx hV hb d hd
  let Q : X→C(UnitInterval,V ι) := pathForce F hZ r hr ∘ Y
  have hQc : ContDiff ℝ ω Q := by
    apply ContDiff.comp _ hY
    apply contDiff_iff_contDiffAt.mpr
    intro P
    exact (pathForce_analytic F ha hF hcv hL hZ r hr hR hRr P).contDiffAt
  have hQEq (y : X) : Y y-d y=prefixCLM A hA (Q y) :=
    (sub_eq_iff_eq_add').mpr (hEq y)
  refine ⟨Y,hY,fun x t=>?_,fun x n v t=>?_⟩
  · exact (congrArg (fun u : C(UnitInterval,V ι)=>u t) (hQEq x)).trans
      (prefixCLM_apply A hA _ t)
  · exact actual_volterra_row_jet A hA Q Y d hQc hQEq x n v t

end
end ColdStartV13.RegSpaceVolterraAnalytic
