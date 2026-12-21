import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808ClosedNativeMotion
import ColdStartV13.V0808ClosedNativeReference
import ColdStartV13.V0808ClosedClockCovector

/-! The literal signed initial score product, pulled to the original
fixed raw array. Joint continuity holds on the closed clock before any
integration step, using the genuine endpoint reference and tape. -/
namespace ColdStartV13.V0808ClosedNativeProduct
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0808ClosedNativeChart (slice)
open ColdStartV13.V0808ClosedNativeReference (logRef)
open ColdStartV13.V0808ClosedClockCovector (covector)
open ColdStartV13.VisitSparePhysical (basis)
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.VisitNativePairAdjoints (dir)
open ColdStartV13.VisitTimeChartJacobi (jac jac_slice)
open ColdStartV13.VisitChartDivergence (pointwise_inverse)
open ColdStartV13.VisitChartContinuity (obs det_inverse)
open scoped BigOperators
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "S" => X×ArraySpace (n+1) d

def joint (C : Data d) (z : ℝ×S) : S := slice C z.1 z.2

def positionDir (i : Fin d) : S := (basisDir i,0)
def spareDir (α : ℝ) (i : Fin d) : S := α • (0,lift (basis (Fin.last n)) (basisDir i))

def product (C : Data d) (P : Measure X) (f : S→ℝ) (α : ℝ) (z : ℝ×S) : ℝ :=
  ∑ i : Fin d, covector (joint C) f (logRef P) (positionDir i) z *
    covector (joint C) f (logRef P) (spareDir α i) z

def output (P : Measure X) (f : S→ℝ) (α t : ℝ) (e : S≃S) (y : S) : ℝ :=
  let L := fun w=>Real.log (obs e f w)-logRef P (t,w)
  ∑ i : Fin d, dir L (positionDir i) y*dir L (spareDir α i) y

theorem exact_product (C : Data d) (P : Measure X) [IsProbabilityMeasure P]
    (f : S→ℝ) (hf : ContDiff ℝ 2 f) (hP : ∀y,0<f y) (α : ℝ) {t : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) (e : S≃S) (he : ∀y,e y=slice C t y)
    (hS : ContDiff ℝ 3 e) (hI : ContDiff ℝ 3 e.symm) (y : S) :
    output P f α t e (slice C t y)=product C P f α (t,y) := by
  have hT : ContDiff ℝ 3 (joint (d:=d) (n:=n) C) := V0808ClosedNativeMotion.actual C
  have hD (u : S) :
      dir (fun w=>Real.log (obs e f w)-logRef P (t,w)) u (slice C t y) =
      covector (joint C) f (logRef P) u (t,y) :=
    V0808ClosedClockCovector.direction (joint C) hT f hf hP (logRef P) t e he hS hI
      (V0808ClosedNativeReference.actual P t ht) u y
  unfold output product
  apply Finset.sum_congr rfl
  intro i _
  rw [hD,hD]

theorem continuous (C : Data d) (P : Measure X) [IsProbabilityMeasure P]
    (f : S→ℝ) (hf : ContDiff ℝ 2 f) (hP : ∀y,0<f y) (α : ℝ) :
    ContinuousOn (product C P f α) (Icc (0:ℝ) (1/2) ×ˢ (univ : Set S)) := by
  let V := Icc (0:ℝ) (1/2) ×ˢ (univ : Set S)
  let T := joint (d:=d) (n:=n) C
  have hT : ContDiff ℝ 3 T := V0808ClosedNativeMotion.actual C
  obtain ⟨e,hE⟩ := V0808ClosedNativeChart.smooth (n:=n) C
  have hJn (z : ℝ×S) (hz : z∈V) :
      IsUnit (jac T z.1 z.2) ∧ (jac T z.1 z.2).det≠0 := by
    obtain ⟨he,hs,hi⟩ := hE z.1 hz.1
    have h₁ := hs.differentiable (by norm_num)
    have h₂ := hi.differentiable (by norm_num)
    have hEq : fderiv ℝ (e z.1) z.2=jac T z.1 z.2 := by
      have hFn : (e z.1 : S→S)=(fun y=>T (z.1,y)) := funext he
      rw [hFn]
      exact jac_slice (hT.differentiable (by norm_num)) z.1 z.2
    obtain ⟨hL,hR⟩ := pointwise_inverse (e z.1) h₁ h₂ z.2
    rw [hEq] at hL hR
    let U : (S→L[ℝ]S)ˣ := ⟨jac T z.1 z.2,fderiv ℝ (e z.1).symm (e z.1 z.2),hL,hR⟩
    have hDet := (det_inverse h₁ h₂ z.2).1
    rw [hEq] at hDet
    exact ⟨⟨U,rfl⟩,hDet⟩
  have hRef (z : ℝ×S) (hz : z∈V) : ContDiffAt ℝ 2 (logRef P) (z.1,T z) :=
    V0808ClosedNativeReference.actual P z.1 hz.1 (T z)
  have hC (u : S) : ContinuousOn (covector T f (logRef P) u) V :=
    V0808ClosedClockCovector.continuous_covector T hT f hf hP (logRef P) V
      (fun z hz=>(hJn z hz).1) (fun z hz=>(hJn z hz).2) hRef u
  unfold product
  exact continuousOn_finsetSum _ (fun i _=>(hC (positionDir i)).mul (hC (spareDir α i)))

end
end ColdStartV13.V0808ClosedNativeProduct

#assert_standard_axioms ColdStartV13.V0808ClosedNativeProduct.exact_product
#print axioms ColdStartV13.V0808ClosedNativeProduct.exact_product
#assert_standard_axioms ColdStartV13.V0808ClosedNativeProduct.continuous
#print axioms ColdStartV13.V0808ClosedNativeProduct.continuous
