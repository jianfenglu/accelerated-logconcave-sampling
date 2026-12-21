import ColdStartV13.VisitGaussianOffTreeSolve
import ColdStartV13.VisitGaussianOffTreeClockRenderer
import ColdStartV13.VisitImpulseLocalOriginSlice

open private ColdStartV13.VisitCoefficients.prim from ColdStartV13.VisitCoefficients
namespace ColdStartV13.VisitGaussianOffTreeInitialSlice
open Finset
open ColdStartV13.GaussianSobolev ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.VisitCoefficients ColdStartV13.QuadratureTail ColdStartV13.Quadrature
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitImpulseLocalOriginSlice
open ColdStartV13.VisitGaussianOffTreeSolve ColdStartV13.VisitGaussianOffTreeClockRenderer
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)

theorem theta_start (p:ℕ) (r R L δ v:ℝ):
    thetaW p r δ R L 0 v (1/2)= -r • dRow p R 0 v (1/2):=by
  have hz:zdRow p R 0=0:=by
    funext j
    simp [zdRow,tensor,ColdStartV13.VisitCoefficients.prim,integ,readRow,datumWeight,moments]
  rw [thetaW,hz,smul_zero,sub_zero,sub_self,zero_sub,smul_neg,neg_smul]

theorem coords {p:ℕ} (hp:1≤p) {R:ℝ} (hR:0≤R) (L:ℝ) (j:Cube p) (hj:j∈startSlice p):
    node ((2^p)^2) j.1=0 ∧ node (2^p) j.2.2=1/2 ∧ θAt p R L j=0:=by
  have H:=slice_coords hp (Real.sqrt R) L j hj
  simpa only [Real.sq_sqrt hR] using H

theorem matrix_support {p:ℕ} (hp:1≤p) (r R L δ:ℝ) (hR:0≤R)
    (i:Cube p) (hi:i∈startSlice p) (j:Cube p) (hj:j∉startSlice p):
    coefficient p r δ R L i j=0:=by
  obtain ⟨hu,hz,hθ⟩:=coords hp hR L i hi
  change (r*tAt p R i)*thetaW p r δ R L
      (node ((2^p)^2) i.1) (node (2^p) i.2.1) (node (2^p) i.2.2) j+
    (r*θAt p R L i)*thetaG p r δ R L
      (node ((2^p)^2) i.1) (node (2^p) i.2.2) j=0
  rw [hu,hz,hθ,theta_start]
  have h:=dRow_support hp R (node (2^p) i.2.1) j hj
  change (r*tAt p R i)*((-r)*dRow p R 0 (node (2^p) i.2.1) (1/2) j)+
    (r*0)*thetaG p r δ R L 0 (1/2) j=0
  rw [h]
  ring

theorem table_initial (C:Data d) {r R δ:ℝ} (h:Valid C r R δ)
    (x w g g':E) (j:Cube C.p) (hj:j∈startSlice C.p):
    fit C h x (w,g) j=fit C h x (w,g') j:=by
  have hR:0≤R:=(ratio_pos C h).le
  apply same_slice (startSlice C.p) (coefficient C.p r δ R C.L) (nodeForce C r R)
    (force_lip C h) (budget C h).1 (contracts C h)
    (matrix_support C.p1 r R C.L δ hR) (d:=rhs C r R x (w,g)) (e:=rhs C r R x (w,g'))
  · exact fit_eq C h x (w,g)
  · exact fit_eq C h x (w,g')
  · intro k hk
    simp [rhs,(coords C.p1 hR C.L k hk).2.2]
  · exact hj

theorem fitted_initial (C:Data d) {r R δ:ℝ} (h:Valid C r R δ) (x w g g':E):
    clock C.p r R C.L δ 0 false true (w,g) (forceFit C h x (w,g))=
      clock C.p r R C.L δ 0 false true (w,g') (forceFit C h x (w,g')):=by
  simp only [clock,Bool.false_eq_true,ite_false,side,ite_true]
  apply congrArg (w+·)
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj:j∈startSlice C.p
  · unfold forceFit
    rw [table_initial C h x w g g' j hj]
  · rw [theta_start]
    have hd:=dRow_support C.p1 R 1 j hj
    change ((-r)*dRow C.p R 0 1 (1/2) j) • forceFit C h x (w,g) j=
      ((-r)*dRow C.p R 0 1 (1/2) j) • forceFit C h x (w,g') j
    rw [hd,mul_zero,zero_smul,zero_smul]
end
end ColdStartV13.VisitGaussianOffTreeInitialSlice

#print axioms ColdStartV13.VisitGaussianOffTreeInitialSlice.fitted_initial
