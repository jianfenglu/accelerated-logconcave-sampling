import ColdStartV13.VisitStackAuxiliaryBPNativeTelescope
import ColdStartV13.VisitStackAuxiliaryBPTrueRowDifferentialBundle
import ColdStartV13.VisitStackAuxiliaryBPRowVectorTestBundle

namespace ColdStartV13.VisitStackAuxiliaryBPActualMarkedTelescope
open ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitSparePhysical (basis)
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitCoefficientFreshRefresh (port)
open ColdStartV13.VisitFreshPiola (jac)
open ColdStartV13.VisitFreshPhysicalSplit (twoBlock)
open ColdStartV13.VisitStackAuxiliaryCompactCoefficientLag (rowVec insertPair)
open ColdStartV13.VisitStackAuxiliaryCompactCoefficientRoot (rootVec)
open ColdStartV13.VisitStackAuxiliaryBPRowVectorTest (paidInput)
open ColdStartV13.VisitStackAuxiliaryBPTrueRowPull (unobserved observed)
open ColdStartV13.VisitStackAuxiliaryBPNativeRowDifferential (mark)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open scoped BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 650000
variable {h d : ℕ}
local notation "X" => Space d
local notation "B" => X×X

def rowRead {g : ℕ} (i : N g h) : State d (M g h)→L[ℝ]B :=
  (getRow (some (.inl i))).prod (getRow (some (.inr i)))

/-- Actual scalar full-tree identity from the original relative log
book. Every hatted row is the physical vector used by that row's
same compact law price. The theorem derives the local dlog and
displacement identities from the true readout maps, not assuming
the desired covector decomposition. -/
theorem actual (D : Data d) (E : VisitTerminalAllNodeTape.B D.p h d≃VisitTerminalAllNodeTape.B D.p h d)
    (hX : ∀x,(E x).1.1=x.1.1)
    (c : N D.p h→State d (M D.p h)→X) (r : N D.p h→ℝ) (hr : ∀i,0<r i)
    (θ₀ : X→X≃ᵐX) (θ : N D.p h→X→B≃ᵐB) (t : ℝ)
    (hRoot : ∀y,getRow (p:=D.p) (h:=h) none y=
      θ₀ ((native E).symm y).1 (getRow (p:=D.p) (h:=h) none ((native E).symm y)))
    (hRows : ∀i y,rowRead i y=θ i (c i ((native E).symm y)) (rowRead i ((native E).symm y)))
    (hθ₀ : Differentiable ℝ (fun z : B=>θ₀ z.1 z.2))
    (hθ₀I : Differentiable ℝ (fun z : B=>(θ₀ z.1).symm z.2))
    (hJ₀ : ∀a,(jac (fun z : B=>θ₀ z.1 z.2) a).det≠0)
    (hθ : ∀i,Differentiable ℝ (fun z : X×B=>θ i z.1 z.2))
    (hθI : ∀i,Differentiable ℝ (fun z : X×B=>(θ i z.1).symm z.2))
    (hJ : ∀i a,(jac (fun z : X×B=>θ i z.1 z.2) a).det≠0)
    (raw obs : State d (M D.p h)→ℝ) (y : State d (M D.p h))
    (hI : DifferentiableAt ℝ (native E).symm y)
    (hR : DifferentiableAt ℝ raw ((native E).symm y))
    (hO : DifferentiableAt ℝ obs y)
    (hc : ∀i,DifferentiableAt ℝ (c i) ((native E).symm y))
    (hj₀ : Differentiable ℝ (VisitCoefficientInitialNativeLag.logChart D t θ₀))
    (hj : ∀i,Differentiable ℝ (VisitCoefficientLocalNativeLag.logChart D (r i) false (θ i))) :
    let C := native E
    let R₀ := getRow (d:=d) (p:=D.p) (h:=h) none
    let j₀ := VisitCoefficientInitialNativeLag.logChart D t θ₀ ∘ unobserved C Prod.fst R₀
    let j := fun i=>VisitCoefficientLocalNativeLag.logChart D (r i) false (θ i) ∘ unobserved C (c i) (rowRead i)
    let K := (fderiv ℝ raw (C.symm y)).comp (ContinuousLinearMap.inr ℝ X (ArraySpace (M D.p h) d))
    let m₀ := rootVec D t θ₀ (unobserved C Prod.fst R₀ y) (K.comp (port (slot (p:=D.p) (h:=h) none)))
    let m := fun i=>rowVec D (r i) false (θ i) (unobserved C (c i) (rowRead i) y) (K.comp (insertPair i))
    (fun z=>obs z-raw (C.symm z))=(fun z=>j₀ z+∑i,j i z) →
    ∀v,fderiv ℝ obs y v-fderiv ℝ raw (C.symm y) v=
      inner ℝ m₀ (twoBlock (fderiv ℝ (observed C Prod.fst R₀) y v))+
      ∑i,inner ℝ (m i) (paidInput (r i) (fderiv ℝ (observed C (c i) (rowRead i)) y v)) := by
  intro C R₀ j₀ j K m₀ m hLog
  let T := State d (M D.p h)
  let A₀ : T→L[ℝ]B := fderiv ℝ (observed C Prod.fst R₀) y
  let A : N D.p h→T→L[ℝ](X×B) := fun i=>fderiv ℝ (observed C (c i) (rowRead i)) y
  let M₀ := fun v=>inner ℝ m₀ (twoBlock (A₀ v))
  let M := fun i v=>inner ℝ (m i) (paidInput (r i) (A i v))
  have hDiff₀ : DifferentiableAt ℝ j₀ y := (hj₀ _).comp y
    ((differentiableAt_fst.comp y hI).prodMk (R₀.differentiableAt.comp y hI))
  have hDiff (i : N D.p h) : DifferentiableAt ℝ (j i) y := (hj i _).comp y
    (((hc i).comp y hI).prodMk ((rowRead i).differentiableAt.comp y hI))
  have hmark₀ (v : T) : (fderiv ℝ j₀ y) v = M₀ v+
      fderiv ℝ raw (C.symm y) (0,(lift (basis (slot (p:=D.p) (h:=h) none)))
        (pack D.p h d (v-fderiv ℝ C.symm y v)).1.2) := by
    have H := VisitStackAuxiliaryBPTrueRowPull.actual C Prod.fst R₀ θ₀ hRoot y hI
      differentiableAt_fst hθ₀ hθ₀I hJ₀ _ (hj₀ _) (K.comp (port (slot (p:=D.p) (h:=h) none))) v
    have hM := VisitStackAuxiliaryBPRootVectorTest.actual D t θ₀
      (unobserved C Prod.fst R₀ y) (A₀ v) (K.comp (port (slot (p:=D.p) (h:=h) none)))
    let ψ₀ : B→X := fun z=>θ₀ z.1 z.2
    let ℓ₀ : B→ℝ := VisitCoefficientInitialNativeLag.logChart D t θ₀
    let a₀ : B := unobserved C Prod.fst R₀ y
    let Q₀ : X→L[ℝ]ℝ := K.comp (port (slot (p:=D.p) (h:=h) none))
    change M₀ v=VisitStackAuxiliaryBPRootVectorTest.actualMark ψ₀ ℓ₀ a₀ Q₀ (A₀ v) at hM
    have hM' : M₀ v=mark ψ₀ ℓ₀ a₀ Q₀ (A₀ v) := by
      simpa only [VisitStackAuxiliaryBPRootVectorTest.actualMark,mark,_root_.add_apply,
        ContinuousLinearMap.comp_apply, _root_.sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.coe_snd', Prod.snd_sub, map_sub] using hM
    change fderiv ℝ j₀ y v=mark ψ₀ ℓ₀ a₀ Q₀ (A₀ v)+Q₀ (R₀ (v-fderiv ℝ C.symm y v)) at H
    rw [←hM'] at H
    exact H
  have hmark (i : N D.p h) (v : T) :
      let P := pack D.p h d (v-fderiv ℝ C.symm y v)
      (fderiv ℝ (j i) y) v = M i v+
       fderiv ℝ raw (C.symm y) (0,(lift (basis (slot (some (.inl i))))) (P.2 i).1+
          (lift (basis (slot (some (.inr i))))) (P.2 i).2) := by
    intro P
    have H := VisitStackAuxiliaryBPTrueRowPull.actual C (c i) (rowRead i) (θ i) (hRows i) y hI
      (hc i) (hθ i) (hθI i) (hJ i) _ (hj i _) (K.comp (insertPair i)) v
    have hM := VisitStackAuxiliaryBPRowVectorTest.actual D (hr i).ne' false (θ i)
      (unobserved C (c i) (rowRead i) y) (A i v) (K.comp (insertPair i))
    let ψᵢ : X×B→B := fun z=>θ i z.1 z.2
    let ℓᵢ : X×B→ℝ := VisitCoefficientLocalNativeLag.logChart D (r i) false (θ i)
    let aᵢ : X×B := unobserved C (c i) (rowRead i) y
    let Qᵢ : B→L[ℝ]ℝ := K.comp (insertPair i)
    change M i v=VisitStackAuxiliaryBPRowVectorTest.actualMark ψᵢ ℓᵢ aᵢ Qᵢ (A i v) at hM
    have hM' : M i v=mark ψᵢ ℓᵢ aᵢ Qᵢ (A i v) := by
      simpa only [VisitStackAuxiliaryBPRowVectorTest.actualMark,mark,_root_.add_apply,
        ContinuousLinearMap.comp_apply, _root_.sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.coe_snd', Prod.snd_sub, map_sub] using hM
    change fderiv ℝ (j i) y v=mark ψᵢ ℓᵢ aᵢ Qᵢ (A i v)+Qᵢ (rowRead i (v-fderiv ℝ C.symm y v)) at H
    rw [←hM'] at H
    exact H
  exact VisitStackAuxiliaryBPNativeTelescope.actual E hX raw obs j₀ j y hI hR hO hDiff₀ hDiff hLog M₀ M hmark₀ hmark

end
end ColdStartV13.VisitStackAuxiliaryBPActualMarkedTelescope
#print axioms ColdStartV13.VisitStackAuxiliaryBPActualMarkedTelescope.actual
