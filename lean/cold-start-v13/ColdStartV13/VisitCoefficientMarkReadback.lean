import ColdStartV13.VisitCoefficientScheduledOrbit
import ColdStartV13.VisitCoefficientJointFramePrice
import ColdStartV13.ClockScheduledHstarPrice
/-! Contracting the sliced clock references on the active physical slot
recovers exactly the Gaussian Hessians on z and Q's columns, without
padding or dimension factors. -/
namespace ColdStartV13.VisitCoefficientMarkReadback
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitCoefficientPhysicalMatrixPrice ColdStartV13.VisitCoefficientMarkScaling
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.GibbsCurvature
open ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature ColdStartV13.V13PosteriorForce
open scoped Classical
noncomputable section
open ColdStartV13.VisitArrayConditioning
variable {d : ℕ}
variable {T I : Type} [Fintype T] [DecidableEq T] [Fintype I]
local notation "X" => V I

omit [Fintype I] in
theorem vanishes (D : (I→ℝ)→ℝ) (hD : homogeneous D) : D 0=0 := by
  have h := hD 0 0
  change D (fun _=>0)=0
  simpa using h

theorem block (D : (I→ℝ)→ℝ) (hD : homogeneous D) (b : T) (w : X) :
    blockReference D (includeBlock b w)=D w := by
  unfold blockReference
  apply (sum_eq_single b ?_ ?_).trans
  · simp
  · intro c _ hc
    have hx : (fun k=>includeBlock b w (c,k))=0 := by funext k;simp [hc]
    rw [hx,vanishes D hD]
  · simp

theorem plain (D : (I→ℝ)→ℝ) (hD : homogeneous D) (h₀ : ∀ w,0≤D w) (b : T) (w : X) :
    (Real.sqrt (blockReference D (includeBlock b w)))^2=D w := by
  rw [block D hD,Real.sq_sqrt (h₀ _)]

theorem skew (D J : (I→ℝ)→ℝ) (hD : homogeneous D) (hJ : homogeneous J)
    (h₀ : ∀ w,0≤D w) (h₁ : ∀ w,0≤J w) (w : X) :
    let A := includeBlock (ι:=I) (some true)
    (Real.sqrt (blockReference D (A w)+
      (J (fun k=>A w (some false,k))+J (fun k=>A w (some true,k)))))^2=D w+J w := by
  intro A
  have h1 : (fun k=>A w (some false,k))=0 := by funext k;simp [A]
  have h2 : (fun k=>A w (some true,k))=WithLp.ofLp w := by funext k;simp [A]
  rw [h1,h2,vanishes J hJ,zero_add,block D hD,Real.sq_sqrt (add_nonneg (h₀ _) (h₁ _))]

theorem hessian (C : Data d) {r : ℝ} (hr : 0<r) (hr1 : r≤1) (x v : Space d) :
    0≤smoothHessian (gibbs (scaledPotential C.U C.a)) r x v v := by
  have h := ((v13_normalized_posterior_curvature C.hk C.pars.1 hr hr1 C.hsc
    (C.hU.differentiable one_ne_zero) C.hlip C.x₀ C.hmode).2.1 x v).1
  have hk : 0≤C.κ := by linarith [C.hk]
  exact (mul_nonneg (div_nonneg C.pars.1.le (add_nonneg hk C.pars.1.le)) (sq_nonneg _)).trans h
end
end ColdStartV13.VisitCoefficientMarkReadback
#print axioms ColdStartV13.VisitCoefficientMarkReadback.skew
#print axioms ColdStartV13.VisitCoefficientMarkReadback.hessian
