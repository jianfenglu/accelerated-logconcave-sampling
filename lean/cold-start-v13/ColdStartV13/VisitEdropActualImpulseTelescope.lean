import ColdStartV13.VisitEdropImpulseHeadRead
import ColdStartV13.VisitEdropImpulseLocalForceSum
import ColdStartV13.VisitEdropActualPhysicalColumn
import ColdStartV13.VisitEdropActualRootFrontier
import ColdStartV13.VisitEdropFrontierFiniteSum

namespace ColdStartV13.VisitEdropActualImpulseTelescope
open ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitTerminalRealizeInput
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitProjectionWeights
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitOuterArithmetic ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableRead
open ColdStartV13.VisitController
open ColdStartV13.VisitEdropImpulseLocalForceSum ColdStartV13.VisitEdropFrontierWeights
open ColdStartV13.VisitEdropFrontierFiniteSum ColdStartV13.VisitEdropFrontierTelescope
open ColdStartV13.VisitEdropFrontierNoDup ColdStartV13.InitialBlockCoordinates
open scoped BigOperators
noncomputable section
variable {p h d : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "E" => State d (M p h)

/-- The literal e-projection of the full entropy chart equals the
original comparison impulse. P is the actual input Q-adjoint, not
the artificial P coordinate of the deterministic internal renderer. -/
theorem actual (F : Frame p q L X) (hp : 1≤p) (g₁ g₂ : ℝ) (z : E) :
    let s := sampleLength (1/16) g₁ g₂
    let ζ := fun _j : Fin (paddedRows p (h+1) (size p h) g₁ g₂).length=>(1:ℝ)
    let eqn : (paddedRows p (h+1) (size p h) g₁ g₂).length+1=M p h :=
      congrArg (·+1) (paddedRows_length p (h+1) (size p h) g₁ g₂)
    let e := fun j : Fin (M p h)=>spareCompletion
      (reduced (paddedCoeff p (h+1) (size p h) g₁ g₂) ζ) (j.cast eqn.symm)
    let i := slot (p:=p) (h:=h) none
    let J := lift (d:=d) (basis i)
    let Q := lift (d:=d) e
    let v := pack p h d z
    let a := draw g₁ g₂ v
    let u := VisitImpulseNativeExactHead.formula F J (VisitImpulseNativeExactLocal.formula F g₁ g₂ z)
    Q.adjoint u.2=impulse F h (s/2) z.1 (Q.adjoint z.2) (J.adjoint z.2)
      (fun path=>comparisonW path a) (fun path=>comparisonG g₁ g₂ path a) := by
  intro s ζ eqn e i J Q v a u
  let f := packedForce F g₁ g₂ v
  let Fw : ComparisonTableTree.Frame.Node p→X := fun a=>f a.1 a.2
  have hE (w : N p h) : e (slot (some (.inr w))) =
      s*nodeWeight w.val.2.1 (rayPath w.val) := by
    obtain ⟨j,hName,hc⟩ := VisitEdropActualPhysicalColumn.actual g₁ g₂ w
    have hMem : (ComparisonTableTree.Frame.nodePath w.val.2.1 (rayPath w.val),((physicalWeights p (h+1)).get j).2)∈
        physicalWeights p (h+1) := by
      change (key w,((physicalWeights p (h+1)).get j).2)∈physicalWeights p (h+1)
      rw [←hName]
      exact List.get_mem _ j
    have hW := (listed_weight _ _ _ hMem).2.2
    exact hc.trans (congrArg (fun t=>s*t) hW)
  let j₀ : Fin (paddedRows p (h+1) (size p h) g₁ g₂).length := ⟨0,by simp [paddedRows]⟩
  have h0 : i.cast eqn.symm=j₀.castSucc := Fin.ext rfl
  have hRoot : e i=s := by
    change spareCompletion (reduced (paddedCoeff p (h+1) (size p h) g₁ g₂) ζ) (i.cast eqn.symm)=_
    rw [h0,show spareCompletion (reduced (paddedCoeff p (h+1) (size p h) g₁ g₂) ζ) j₀.castSucc =
      reduced (paddedCoeff p (h+1) (size p h) g₁ g₂) ζ j₀ from Fin.snoc_castSucc _ _ j₀]
    change 1*paddedCoeff p (h+1) (size p h) g₁ g₂ j₀=s
    rw [one_mul]
    exact paddedCoeff_initial p (h+1) (size p h) g₁ g₂
  have hShift : (∑w : N p h,e (slot (some (.inr w))) • ((1/2:ℝ) •
      (f w.val.2.1 (rayPath w.val)-
        ForceTree.mean (outputWeight p) (fun j=>f w.val.2.1 (j::rayPath w.val))))) =
      (s/2) • (weighted (frontier p 0) Fw-weighted (frontier p h) Fw) := by
    calc
      _ = ∑ w : N p h,(s/2) • increment Fw (physicalNode w) := by
        apply Finset.sum_congr rfl
        intro w _
        rw [hE w]
        change _=(s/2) • (nodeWeight w.val.2.1 (rayPath w.val) • _)
        rw [smul_smul,smul_smul]
        congr 1
        ring
      _ = (s/2) • ((allNodes p h).map (increment Fw)).sum := by
        rw [←Finset.smul_sum,sum_actual]
      _ = _ := by rw [VisitEdropFrontierTelescope.actual]
  have hz : comparisonZ g₁ g₂ a=J.adjoint z.2 := by
    have hz₀ := congrArg (fun x : B p h d=>x.1.2) (realized g₁ g₂ v)
    change comparisonZ g₁ g₂ a=peek i z at hz₀
    rw [hz₀]
    ext k
    change (readBlock i z.2) k=(lift (d:=d) (basis i)).adjoint z.2 k
    rw [basis_adjoint,readBlock_apply]
  have hx : a.1.1=z.1 := rfl
  have hR := VisitEdropActualRootFrontier.actual F hp z.1 (J.adjoint z.2)
    (fun path=>comparisonW path a) (fun path=>comparisonG g₁ g₂ path a)
  rw [←hx,←hz] at hR
  change initialBlock F (a.1.1,comparisonZ g₁ g₂ a)-comparisonZ g₁ g₂ a =
    -(1/2:ℝ) • weighted (frontier p 0) Fw at hR
  rw [hz,hx] at hR
  rw [VisitEdropImpulseHeadRead.root_contribution,VisitEdropImpulseLocalForceSum.actual F hp,
    hShift,hRoot,hR]
  unfold impulse readForce
  rw [←hz,←hx]
  change Q.adjoint z.2+(s/2) • (weighted (frontier p 0) Fw-weighted (frontier p h) Fw)+
    s • (-(1/2:ℝ) • weighted (frontier p 0) Fw)=Q.adjoint z.2-(s/2) • weighted (frontier p h) Fw
  rw [smul_sub,smul_smul,show s*(-(1/2:ℝ))=-(s/2) by ring,neg_smul]
  abel

end
end ColdStartV13.VisitEdropActualImpulseTelescope
#print axioms ColdStartV13.VisitEdropActualImpulseTelescope.actual
