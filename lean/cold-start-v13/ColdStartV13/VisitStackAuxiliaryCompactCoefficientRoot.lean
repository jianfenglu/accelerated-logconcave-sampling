import ColdStartV13.VisitStackAuxiliaryOriginalRootCoefficientResidual
import ColdStartV13.VisitStackAuxiliaryCoefficientWideCovector

namespace ColdStartV13.VisitStackAuxiliaryCompactCoefficientRoot
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.VisitCoefficientInitialNativeLag (Matches logChart)
open ColdStartV13.VisitCoefficientInitialNativePrice (bareScore)
open ColdStartV13.VisitCoefficientInitialEndpoint (scoreN)
open ColdStartV13.VisitCoefficientInitialBareRows (zslot)
open ColdStartV13.VisitCoefficientInitialPiolaLift (split)
open ColdStartV13.VisitCoefficientMaterialAdjoint (residual)
open ColdStartV13.VisitFreshOutputEnergy (liftMap)
open ColdStartV13.VisitCoefficientReadJets (normalizedRead z)
open ColdStartV13.VisitCoefficientFreshRefresh (port port_adj)
open ColdStartV13.VisitStackAuxiliaryOriginalRootCoefficientResidual (rootCov)
open ColdStartV13.VisitStackAuxiliaryCoefficientWideCovector (read_cast lift_cast)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select read_keep_root)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.VisitSubarrayCoordinates (keep)
open scoped BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

def rootScalar (C : Data d) (t : ℝ) (θ : X→X≃ᵐX) (a : X×X)
    (P : X→L[ℝ]ℝ) (k : Bool×Fin d) : ℝ :=
  let φ := fun y : X×X=>θ y.1 y.2
  let v := split (basisDir k)
  ((fderiv ℝ (logChart C t θ) a).comp (liftMap φ a)) v+P ((VisitFreshPiola.lift φ a v).2-v.2)

def rootVec (C : Data d) (t : ℝ) (θ : X→X≃ᵐX) (a : X×X)
    (P : X→L[ℝ]ℝ) : V (Bool×Fin d) := WithLp.toLp 2 (rootScalar C t θ a P)

private theorem cast_zero {n m : ℕ} (H : n+1=m+1) (y : ArraySpace (n+1) d) :
    readBlock (0:Fin (m+1)) (H ▸ y : ArraySpace (m+1) d)=readBlock 0 y := by
  have e : n=m := Nat.succ.inj H
  subst m
  rfl

/-- Exact original initial/root score on the same actual compact
finite-p raw point, with the native raw relative derivative K and
literal old root read. No synthetic initial pair or independent draw. -/
theorem actual (C : Data d) (H : C.H=h+1) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (θ : X→X≃ᵐX) (hθ : Matches C t θ)
    (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hβ : β^2<1)
    (e : Fin (Total C.p C.H+1)→ℝ) (x : X) (y : ArraySpace (Total C.p C.H+1) d)
    (K : ArraySpace (M C.p h) d→L[ℝ]ℝ) :
    let hA : Total C.p C.H+1=Total C.p (h+1)+1 := congrArg (fun q=>Total C.p q+1) H
    let y' : ArraySpace (Total C.p (h+1)+1) d := hA ▸ y
    let e' : Fin (Total C.p (h+1)+1)→ℝ := hA ▸ e
    let I := select (p:=C.p) (h:=h)
    let j := slot (p:=C.p) (h:=h) none
    let a := (x,readBlock j (keep I y'))
    (∀b,K b=inner ℝ (lift (e' ∘ I) (z μ β (normalizedRead β e' y'))) b) →
    ‖rootVec C t θ a (K.comp (port j))‖^2=
      ∑ k : Bool×Fin d,(residual μ β e (bareScore C t x k) (scoreN C t x k) y)^2 := by
  intro hA y' e' I j a hK
  let v := z μ β (normalizedRead β e y)
  have zv : z μ β (normalizedRead β e' y')=v := congrArg (z μ β) (read_cast hA e y β)
  have hRoot : (readBlock j (keep I y'))=zslot C y :=
    (read_keep_root (p:=C.p) (h:=h) y').trans (cast_zero hA y)
  have hP : K.comp (port j)=rootCov C μ β e y := by
    apply ContinuousLinearMap.ext
    intro q
    change K (port j q)=inner ℝ (lift e v) (port ((0 : Fin (Total C.p C.H)).castSucc) q)
    rw [hK,zv,VisitStackAuxiliaryCoefficientKeepCovector.root e' v q]
    simp only [←ContinuousLinearMap.adjoint_inner_left,port_adj]
    have HCast := cast_zero hA (lift (d:=d) e v)
    rw [lift_cast hA e v] at HCast
    exact congrArg (fun a : X=>inner ℝ a q) HCast
  rw [hP,show a=(x,zslot C y) from Prod.ext rfl hRoot,EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro k _
  change (rootScalar C t θ (x,zslot C y) (rootCov C μ β e y) k)^2=_
  exact congrArg (fun a : ℝ=>a^2)
    (VisitStackAuxiliaryOriginalRootCoefficientResidual.actual C ht θ hθ μ hβ e x y k).symm

end
end ColdStartV13.VisitStackAuxiliaryCompactCoefficientRoot
#print axioms ColdStartV13.VisitStackAuxiliaryCompactCoefficientRoot.actual
