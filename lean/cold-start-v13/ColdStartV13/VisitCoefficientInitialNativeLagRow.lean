import ColdStartV13.VisitCoefficientInitialPiola
import ColdStartV13.VisitCoefficientInitialPiolaLift
import ColdStartV13.VisitFreshInitialEndpoint
namespace ColdStartV13.VisitCoefficientInitialNativeLag
open Set Finset MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitFreshPhysicalSplit
open ColdStartV13.VisitCoefficientInitialPiola ColdStartV13.VisitCoefficientInitialPiolaLift
open ColdStartV13.VisitCoefficientZeroAdjoint ColdStartV13.VisitFreshPiola
open ColdStartV13.VisitScheduledPhysicalScore ColdStartV13.VisitInitialOutputMarkedEnergy
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitController ColdStartV13.Quadrature ColdStartV13.QuadratureError
open ColdStartV13.VisitRootMomentumInverse ColdStartV13.VisitInitialMarkedReadWeights
open ColdStartV13.VisitCoefficientInitialZeroFibre ColdStartV13.VisitCoefficientInitialNativePrice
open ColdStartV13.VisitInitialLagMarkedEnergy ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitFreshPullback ColdStartV13.GaussianObservation ColdStartV13.GaussianPosterior
open ColdStartV13.VisitFreshNativeLag ColdStartV13.VisitFreshOutputEnergy
open ColdStartV13.ComparisonTableBounds ColdStartV13.VisitCoefficientBlockExtraction
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "W" => V (Bool×Fin d)
local notation "Y" => X×X

def Matches (C : Data d) (t : ℝ) (θ : X→X≃ᵐX) :=
  ∀ x z, θ x z=z-∑ j,primitiveWeight C.p C.p1 (2*t) j • C.frame.force (rootRadius C.p j) (C.frame.rootSolve x z j)

theorem literal (C : Data d) (t : ℝ) {θ : X→X≃ᵐX} (hθ : Matches C t θ) (x z : X) :
    θ x z=B C.frame t x z := by
  have hw (j : Clock C.p) : initialWeight C.p (2*t) j = -primitiveWeight C.p C.p1 (2*t) j := by
    have h : j.val < Quadrature.order (gridN C.p)+1 := by rw [order_gridN C.p C.p1];exact j.isLt
    simp only [initialWeight,dite_eq_left h,primitiveWeight,neg_mul]
  rw [hθ]
  change _ = z+∑ j,initialWeight C.p (2*t) j • C.frame.force (rootRadius C.p j) (C.frame.rootSolve x z j)
  simp only [hw,neg_smul,sum_neg_distrib,sub_eq_add_neg]

theorem tape_eq (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) {θ : X→X≃ᵐX}
    (hθ : Matches C t θ) (k : Bool×Fin d) (x z : X) :
    let ψ := fun y : Y=>θ y.1 y.2
    let v := split (basisDir k)
    tape (VisitCoefficientConcreteInitial.matrix C t) k x z = (lift ψ (x,z) v).2-v.2 := by
  intro ψ v
  have hA : 90≤C.A := by have := C.hA;omega
  have hv : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨hψ,hj⟩ := VisitFreshChartControls.initial_control hA C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode (2*t) hv θ hθ
  let P := includeBlock true ∘ VisitInitialPhysicalMarks.read C.frame t false
  obtain ⟨e,he,hd,hd'⟩ := (scheduled_initial_physical_score hA C.k16 rfl C.cut C.hk C.hU C.hsc C.hlip C.x₀ C.hmode ht 0).1
  change ∀w,e w=w+P w at he
  have hP : Differentiable ℝ P := by
    have hh : P=⇑e-id := by funext w;change P w=e w-w;rw [he];abel
    rw [hh];exact (hd.differentiable (by simp)).sub differentiable_id
  have hchart (y : Y) : e (twoBlock y)=twoBlock (y.1,ψ y) := by
    rw [he]
    have hh : VisitInitialPhysicalMarks.read C.frame t false (twoBlock y)=ψ y-y.2 := by
      simp only [VisitInitialPhysicalMarks.read,twoBlock_fst,twoBlock_snd,ψ,literal C t hθ,B]
    change twoBlock y+includeBlock true (VisitInitialPhysicalMarks.read C.frame t false (twoBlock y))=_
    rw [hh,map_sub]
    change includeBlock false y.1+includeBlock true y.2+(_-_) = includeBlock false y.1+includeBlock true (ψ y)
    abel
  have hraw := inverse_effect P hP e he (hd.differentiable (by simp)) (hd'.differentiable (by simp)) ψ
    (hψ.differentiable (by norm_num)) (fun y=>(hj y).1.ne') hchart (x,z) (basisDir k)
  change projectBlock true (phi (physicalN false 1 P) k (twoBlock (x,z)))=_
  rw [phi_eq,hraw,map_sub,twoBlock_snd]
  rfl
def logChart (C : Data d) (t : ℝ) (θ : X→X≃ᵐX) (y : Y) :=
  let μ := gibbs (scaledPotential C.U C.a)
  chartLog gaussianPDF' (fun z=>gaussianPDF' z*forceWeight μ y.1 1 t (sqrt (1-t^2)) z)
    (θ y.1) (fun z=>fderiv ℝ (θ y.1) z) y.2

theorem row (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) {θ : X→X≃ᵐX}
    (hθ : Matches C t θ) (k : Bool×Fin d) (x z : X) :
    let ψ := fun y : Y=>θ y.1 y.2
    gaussianScore C t x z k=
      ((fderiv ℝ (logChart C t θ) (x,z)).comp (liftMap ψ (x,z))) (split (basisDir k)) := by
  intro ψ
  have hA : 90≤C.A := by have := C.hA;omega
  have hv : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  let μ := gibbs (scaledPotential C.U C.a)
  let U' := scaledPotential C.U C.a
  let Q := meanForce μ U' (sqrt (1-t^2)) (x+t • ψ (x,z))
  let Q₀ := meanForce μ U' 1 x
  let v := split (basisDir k)
  have hforce (s : ℝ) : C.frame.force s=meanForce μ U' s := by
    unfold Data.frame ScheduledComparisonLaw.posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hA C.k16 rfl C.cut = hD
    rcases hD with ⟨_,_,_,_,_,_,_⟩
    rfl
  have hB : B C.frame t x z = ψ (x,z) := (literal C t hθ x z).symm
  have hQ : Fout C.frame t x z=Q := by simp only [Fout,hforce,hB,Q]
  have h0 : C.frame.force 1 x=Q₀ := congrFun (hforce 1) x
  have hbare : mark C.frame t x z (which k.1) k.2=
      inner ℝ (Q-Q₀) v.1+inner ℝ (ψ (x,z)-z+t • Q) v.2 := by
    rcases k with ⟨b,k⟩
    cases b <;> simp only [v,split,projectBlock_basis] <;> simp [which,mark,hQ,h0,hB,basisDir,EuclideanSpace.inner_single_right]
  let F := VisitCoefficientConcreteInitial.matrix C t
  have hga := VisitCoefficientInitialPiola.compressed C F ((VisitCoefficientConcreteInitial.native C ht).1.of_le (by simp)) k x z
  have he : tape F k x=(fun a=>(lift ψ (x,a) v).2-v.2) := funext (tape_eq C ht hθ k x)
  have hh := VisitFreshScheduledLag.initial hA C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode (2*t) hv θ hθ (x,z) v
  dsimp only at hh
  rw [show 2*t/2=t from by ring] at hh
  change ((fderiv ℝ (logChart C t θ) (x,z)).comp (liftMap ψ (x,z))) v=inner ℝ (Q-Q₀) v.1+inner ℝ (ψ (x,z)-z+t • Q) v.2-
    (inner ℝ z ((lift ψ (x,z) v).2-v.2)-divCorrection ψ (x,z) v) at hh
  rw [hh,←hbare]
  change _-gauss F _ k (twoBlock (x,z)) (includeBlock true z)=_
  rw [hga,he]
  rfl


end
end ColdStartV13.VisitCoefficientInitialNativeLag
#print axioms ColdStartV13.VisitCoefficientInitialNativeLag.row
