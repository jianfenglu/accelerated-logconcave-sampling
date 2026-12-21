import ColdStartV13.VisitStackAuxiliaryBPOriginalMarkedGeometry
import ColdStartV13.VisitStackAuxiliaryBPPreshearView
import ColdStartV13.VisitStackAuxiliaryBPNativeShear
import ColdStartV13.VisitStackAuxiliaryBPPhysicalScoreIdentity
import ColdStartV13.VisitStackAuxiliaryBPActualCorrectedFields

namespace ColdStartV13.VisitStackAuxiliaryBPActualCorrectedGeometry
open ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitTerminalFullArrayPack (native M getRow)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitFiniteRayEnvelope (centerRay)
open ColdStartV13.VisitLocalActualRayEnvelope (rayPath)
open ColdStartV13.ComparisonTableTree (radius radius_bounds)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitCoefficientFreshRefresh (port)
open ColdStartV13.VisitStackAuxiliaryCompactCoefficientRoot (rootVec)
open ColdStartV13.VisitStackAuxiliaryCompactCoefficientLag (rowVec insertPair)
open ColdStartV13.VisitStackAuxiliaryBPNativeShear (shearPack shearAmbient factor)
open ColdStartV13.VisitStackAuxiliaryBPTrueRowPull (unobserved)
open ColdStartV13.VisitStackAuxiliaryBPActualMarkedTelescope (rowRead)
open ColdStartV13.VisitStackAuxiliaryBPPhysicalScoreIdentity (shearTest posTest arrayTest vec)
open ColdStartV13.VisitStackAuxiliaryBPActualCorrectedFields (old delta err)
open ColdStartV13.VisitStackAuxiliaryBPObservedMarks (U F0)
open ColdStartV13.VisitTerminalActualUpperLaw (Block unpack equiv)
open ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitTerminalPaddedFrame (rho)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open scoped ContDiff BigOperators
noncomputable section
set_option maxHeartbeats 800000
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X

/-- The original coarse fixed-p corrected score geometry, not the
stronger terminal precision window. Use the true scalar marked
telescope before the final shear, with the exact same physical
root/local vectors already priced after the final shear. -/
theorem actual (D : Data d) (g₁ g₂ : ℝ) :
    let h := D.H-1
    let n := ColdStartV13.VisitActualTraceSlots.physicalCount D.p h+VisitTerminalAllLabels.size D.p h
    let T := State d (M D.p h)
    ∀(E : VisitTerminalAllNodeTape.B D.p h d≃VisitTerminalAllNodeTape.B D.p h d)
      (θ₀ : X→X≃ᵐX) (θ : N D.p h→X→B≃ᵐB)
      (c : N D.p h→T→X)
      (_hc : ∀i x,c i x=centerRay D.frame g₁ g₂ i.val
        (draw g₁ g₂ (VisitTerminalFullArrayPack.pack D.p h d x)))
      (_hcD : ∀i,Differentiable ℝ (c i))
      (_hcR : ∀i x,‖fderiv ℝ (c i) x‖≤4*((D.k:ℝ)+1))
      (η : Fin n→ℝ) (_hη : ∑i,(η i)^2≤1/128)
      (p : ℝ) (_hp : 10≤p) (k : Joint X→ℝ) (_hk : ContDiff ℝ 2 k) (_hkP : ∀x,0<k x)
      (g : T→ℝ) (_hg : ContDiff ℝ 2 g) (_hgP : ∀x,0<g x)
      (J₀ J₁ : X→ℝ) (_hJ₀ : Differentiable ℝ J₀) (_hJ₁ : Differentiable ℝ J₁),
    let C₀ := native E
    let C₁ := native (E.trans (shearPack (1/2)))
    let r := fun i : N D.p h=>radius D.q i.val.2.1 (rayPath i.val)
    let R := rho η*spareGain (spareCompletion η) (Fin.last n) (precisionGain p)
    let b := observedColumn (spareCompletion η) (Fin.last n) (precisionGain p)
    let _w := lift (d:=d) (VisitStackAuxiliaryBPTransverseColumn.transverse η R)
    let ι₀ : Fin n := ⟨0,by
      dsimp [n]
      have hn : 0<VisitActualTraceSlots.physicalCount D.p h := Nat.zero_lt_succ _
      omega⟩
    let raw := VisitStackAuxiliaryBPNativeRawCovector.rel J₀ k b
    let new := VisitStackAuxiliaryBPAmbientScore.rel g J₁
    let obs := new ∘ shearAmbient (p:=D.p) (h:=h) (1/2)
    Differentiable ℝ C₀.symm →
    (∀y,‖fderiv ℝ C₀.symm y‖≤(1+9*((M D.p h:ℝ)+1))*(1+(1/2:ℝ))) →
    Differentiable ℝ raw →
    (∀y,
      let R₀ := getRow (d:=d) (p:=D.p) (h:=h) none
      let Q := (fderiv ℝ raw (C₀.symm y)).comp (ContinuousLinearMap.inr ℝ X (ArraySpace (M D.p h) d))
      let m₀ := rootVec D (1/2) θ₀ (unobserved C₀ Prod.fst R₀ y) (Q.comp (port (slot (p:=D.p) (h:=h) none)))
      let m := fun i=>rowVec D (r i) false (θ i) (unobserved C₀ (c i) (rowRead i) y) (Q.comp (insertPair i))
      let A₀ := fderiv ℝ (VisitStackAuxiliaryBPTrueRowPull.observed C₀ Prod.fst R₀) y
      let A := fun i=>fderiv ℝ (VisitStackAuxiliaryBPTrueRowPull.observed C₀ (c i) (rowRead i)) y
      ∀v,fderiv ℝ obs y v-fderiv ℝ raw (C₀.symm y) v=
        inner ℝ m₀ (VisitFreshPhysicalSplit.twoBlock (A₀ v))+
         ∑i,inner ℝ (m i) (VisitStackAuxiliaryBPRowVectorTest.paidInput (r i) (A i v))) →
    ∀z : Block d n,
      ‖delta C₁ b k g J₀ J₁ z‖^2 + ‖err g J₁ η R (1/2) ι₀ z‖^2≤
        (D.q⁻¹)^23*
          (‖VisitStackAuxiliaryBPActualRootView.rootView D (1/2) C₁ θ₀ raw z‖^2+
            ∑i,‖VisitStackAuxiliaryBPActualRowView.localView D i g₁ g₂ C₁ (θ i) false raw z‖^2) := by
  intro h n T E θ₀ θ c hc hcD hcR η hη p hp k hk hkP g hg hgP J₀ J₁ hJ₀ hJ₁
    C₀ C₁ r R b w ι₀ raw new obs hi hInv hRaw hMark z
  classical
  let x := C₁.symm (unpack z)
  let y := C₀ x
  let S : T→L[ℝ]T := shearTest (d:=d) ι₀.castSucc (1/2)
  have hι : slot (p:=D.p) (h:=h) none=ι₀.castSucc := Fin.ext rfl
  have hS : (⇑S)=shearAmbient (p:=D.p) (h:=h) (d:=d) (1/2) := by
    funext v
    change (v.1+(1/2:ℝ) • peek ι₀.castSucc v,v.2)=
      (v.1+(1/2:ℝ) • peek (slot (p:=D.p) (h:=h) none) v,v.2)
    rw [hι]
  have hX : C₀.symm y=x := C₀.symm_apply_apply x
  have hY : S y=unpack z := by
    rw [hS]
    have h := congrFun (factor E (1/2)) x
    exact h.symm.trans (C₁.apply_symm_apply (unpack z))
  have hZ : VisitTerminalActualUpperLaw.pack (C₁ x)=z := by
    rw [show C₁ x=unpack z from C₁.apply_symm_apply (unpack z)]
    exact (equiv d n).right_inv z
  have hNew : Differentiable ℝ new :=
    VisitStackAuxiliaryBPAmbientScore.differentiable g hg hgP J₁ hJ₁
  have ho : obs=new ∘ ⇑S := by rw [hS]
  let K : T→L[ℝ]ℝ := fderiv ℝ obs y-fderiv ℝ raw (C₀.symm y)
  have hPull (v : T) : fderiv ℝ new (unpack z) (S v)-fderiv ℝ raw x v=K v := by
    have hComp : HasFDerivAt obs ((fderiv ℝ new (S y)).comp S) y := by
      rw [ho]
      exact (hNew (S y)).hasFDerivAt.comp y S.hasFDerivAt
    dsimp only [K]
    rw [hComp.fderiv,_root_.sub_apply,comp_apply,hY,hX]
  obtain ⟨hOrth,hW⟩ := VisitStackAuxiliaryBPTransverseColumn.actual (d:=d) η hη hp
  obtain ⟨hU,hF⟩ := VisitStackAuxiliaryBPPhysicalScoreIdentity.actual η ι₀ R (1/2)
    g hg hgP J₀ J₁ hJ₀ hJ₁ b k (hk.of_le (by norm_num)) hkP x (unpack z) z rfl K
    (hRaw x) hOrth hPull
  have hd : delta C₁ b k g J₀ J₁ z=vec K posTest := by
    unfold delta old
    change U (g ∘ unpack) J₁ z-VisitTerminalRoughSelectedFisher.score k J₀
      (VisitActualNativeMomentumEnergy.rawRead b x)=_
    rw [hU]
    abel
  have he : err g J₁ η R (1/2) ι₀ z=vec K (arrayTest w) := by
    change F0 (g ∘ unpack) η R z+((1/2:ℝ)*η ι₀) • U (g ∘ unpack) J₁ z=_
    rw [hF,hU,sub_add_cancel]
  obtain ⟨hRoot,hLocal⟩ := VisitStackAuxiliaryBPPreshearView.actual D g₁ g₂ C₀ C₁
    θ₀ θ (1/2) raw c x (fun i=>hc i x)
  rw [hZ] at hRoot hLocal
  have hr (i : N D.p h) : 0<r i ∧ r i≤1 := by
    exact radius_bounds D.frame.q_pos D.frame.q_ceil i.val.2.1 (rayPath i.val)
  rw [hd,he,hRoot]
  simp only [hLocal]
  exact VisitStackAuxiliaryBPOriginalMarkedGeometry.actual D C₀ y c r (hi y) (hInv y)
    (fun i=>hcD i _) (fun i=>hcR i _) (fun i=>(hr i).1) (fun i=>(hr i).2) w hW K
    _ _ (fun v=>hMark y v)

end
end ColdStartV13.VisitStackAuxiliaryBPActualCorrectedGeometry
#print axioms ColdStartV13.VisitStackAuxiliaryBPActualCorrectedGeometry.actual
