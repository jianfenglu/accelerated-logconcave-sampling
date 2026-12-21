import ColdStartV13.VisitStackAuxiliaryOriginalCoefficientResidual
import ColdStartV13.VisitStackAuxiliaryCoefficientWideCovector
import ColdStartV13.VisitStackAuxiliaryCoefficientKeepCenter

namespace ColdStartV13.VisitStackAuxiliaryCompactCoefficientLag
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientLocalBarePoint ColdStartV13.VisitCoefficientLocalEndpoint
open ColdStartV13.VisitCoefficientLocalNativeLag ColdStartV13.VisitCoefficientMaterialAdjoint
open ColdStartV13.VisitStackAuxiliaryNonzeroAdjoint (pA)
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitCoefficientLocalPiolaLift (direction)
open ColdStartV13.VisitFreshOutputEnergy (liftMap)
open ColdStartV13.GibbsCurvature
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitTerminalFullArrayPack (pack)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select)
open ColdStartV13.VisitSubarrayCoordinates (keep)
open ColdStartV13.VisitCoefficientReadJets (normalizedRead z)
open ColdStartV13.VisitFiniteRayEnvelope (centerRay)
open ColdStartV13.VisitLocalActualRayEnvelope (rayPath actualW actualG)
open ColdStartV13.VisitCoefficientFreshRefresh (port)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch wide_ports)
open scoped BigOperators ENNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "B" => X×X

def rowScalar (C : Data d) (r : ℝ) (term : Bool) (θ : X→B≃ᵐB)
    (a : X×B) (Q : B→L[ℝ]ℝ) (k : Option Bool×Fin d) : ℝ :=
  let φ := fun z : X×B=>θ z.1 z.2
  let v := direction r (basisDir k)
  ((fderiv ℝ (logChart C r term θ) a).comp (liftMap φ a)) v+Q ((VisitFreshPiola.lift φ a v).2-v.2)

def rowVec (C : Data d) (r : ℝ) (term : Bool) (θ : X→B≃ᵐB)
    (a : X×B) (Q : B→L[ℝ]ℝ) : V (Option Bool×Fin d) :=
  WithLp.toLp 2 (rowScalar C r term θ a Q)

def insertPair {p h : ℕ} (w : N p h) : B→L[ℝ]ArraySpace (M p h) d :=
  (port (slot (some (.inl w)))).comp (ContinuousLinearMap.fst ℝ X X)+
  (port (slot (some (.inr w)))).comp (ContinuousLinearMap.snd ℝ X X)

/-- Same-chart compact local mark on the original bank at every point
where its actual raw rank-one derivative is known. All center and
momentum pullbacks are discharged from strict labelled Mark/Center
receipts; the remaining scalar equality is that used in the native
one-window q-bill, on the unreplaced actual full coefficient tape. -/
theorem actual (C : Data d) (H : C.H=h+1) (w : N C.p h) (u : C.ClockChoice)
    (term : Bool) (μ : Measure X) [IsProbabilityMeasure μ] (x : X)
    (ζ : Reduction C.p C.H) (s : ℝ) {p : ℝ} (hp : 10≤p)
    (g₁ g₂ : ℝ) (y : ArraySpace (Total C.p C.H+1) d) (θ : X→B≃ᵐB)
    (K : ArraySpace (M C.p h) d→L[ℝ]ℝ) :
    let hA : Total C.p C.H+1=Total C.p (h+1)+1 := congrArg (fun j=>Total C.p j+1) H
    let y' : ArraySpace (Total C.p (h+1)+1) d := hA ▸ y
    let i := root C w
    let a := branch C H w
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let β := gain p
    let e := full β (retained C.p C.H ζ s)
    let e' : Fin (Total C.p (h+1)+1)→ℝ := hA ▸ e
    let I := select (p:=C.p) (h:=h)
    let z₀ := draw g₁ g₂ (pack C.p h d (x,keep I y'))
    let t := (centerRay C.frame g₁ g₂ w.val z₀,actualW w.val z₀,actualG g₁ g₂ w.val z₀)
    Matches C hr.1 hr.2 term (u i a) θ →
    (∀ b,K b=inner ℝ (lift (e' ∘ I) (z μ β (normalizedRead β e' y'))) b) →
    ‖rowVec C r term θ t (K.comp (insertPair w))‖^2=
      ∑ k : Option Bool×Fin d,(residual μ β e (nativeBare C u i a term .lag x k)
        (localN C u x i a term .lag k) y)^2 := by
  intro hA y' i a l r hr β e e' I z₀ t hθ hK
  let j := nodeSlot C i a
  have ht₀ := VisitStackAuxiliaryCoefficientKeepCenter.actual C.frame g₁ g₂ x y' w
  change t=(_,_ ,_) at ht₀
  have hDir := VisitStackAuxiliaryCoefficientWideCovector.actual C H w μ β e y K hK
  have hPA : K.comp (insertPair w)=pA μ β e j y :=
    ContinuousLinearMap.ext (fun q=>hDir q)
  have hW := wide_ports C H w y
  have hL : l=rayPath w.val := rfl
  have hI : i.val=w.val.2.1 := rfl
  have hCenter :
      center C.frame x w.val.2.1 (rayPath w.val) y'=
        center C.frame x i.val l y := by
    rw [hL,hI]
    have gen (H₀ : ℕ) (e₀ : H₀=h+1) (v : ArraySpace (Total C.p H₀+1) d) :
        center C.frame x w.val.2.1 (rayPath w.val)
          ((congrArg (fun j=>Total C.p j+1) e₀) ▸ v : ArraySpace (Total C.p (h+1)+1) d)=
        center C.frame x w.val.2.1 (rayPath w.val) v := by
      subst H₀
      rfl
    exact gen C.H H y
  have ht : t=(center C.frame x i.val l y,readBlock (noise j).castSucc y,readBlock (active j).castSucc y) :=
    ht₀.trans (Prod.ext hCenter hW.symm)
  rw [ht,hPA]
  rw [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro k _
  change (rowScalar C r term θ
    (center C.frame x i.val l y,readBlock (noise j).castSucc y,readBlock (active j).castSucc y)
    (pA μ β e j y) k)^2=_
  exact congrArg (fun a : ℝ=>a^2)
    (VisitStackAuxiliaryOriginalCoefficientResidual.actual C μ x u i a term ζ hp θ y k hθ).symm

end
end ColdStartV13.VisitStackAuxiliaryCompactCoefficientLag
#print axioms ColdStartV13.VisitStackAuxiliaryCompactCoefficientLag.actual
