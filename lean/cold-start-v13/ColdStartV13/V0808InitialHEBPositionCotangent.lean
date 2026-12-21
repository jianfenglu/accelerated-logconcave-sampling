import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitFullArrayChart
import ColdStartV13.VisitNativeAncestralDensity

/-! Literal fixed-observed-array position differential of the physical
root chart. Use the actual differentiable inverse root map rather than
importing Piola's entropy wrapper. The only scalar inputs are the exact
native log pullback and the exact old momentum directional score. -/
namespace ColdStartV13.V0808InitialHEBPositionCotangent
open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitFullArrayChart (replaceRow rowEquiv read_replaceRow)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => State d n

private theorem replace_left (R : X→L[ℝ]A) (G : X×X→X) (hG : Differentiable ℝ G)
    (y : S) (v : X) :
    fderiv ℝ (replaceRow R (fun x z=>G (x,z))) y (v,0)=
      (v,R (fderiv ℝ G (y.1,R.adjoint y.2) (v,0))) := by
  let Q : S→L[ℝ](X×X) := (fst ℝ X A).prod (R.adjoint.comp (snd ℝ X A))
  let Z := fderiv ℝ G (Q y)
  have h := (((fst ℝ X A).hasFDerivAt).prodMk ((snd ℝ X A).hasFDerivAt.add
    (R.hasFDerivAt.comp y (((hG (Q y)).hasFDerivAt.comp y Q.hasFDerivAt).sub
      (R.adjoint.comp (snd ℝ X A)).hasFDerivAt)))).fderiv
  change fderiv ℝ (replaceRow R (fun x z=>G (x,z))) y =
    (fst ℝ X A).prod (snd ℝ X A+R.comp (Z.comp Q-R.adjoint.comp (snd ℝ X A))) at h
  rw [h]
  change (v,0+R (Z (v,R.adjoint 0)-R.adjoint 0))=(v,R (Z (v,0)))
  simp only [map_zero,sub_zero,zero_add]

/-- Native inverse when one takes the position derivative while
holding the entire observed array fixed. The physical raw carry w,
not a derivative at fixed old root, is returned. -/
theorem inverse_left (R : X→L[ℝ]A) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (D : X→X≃X) (hI : Differentiable ℝ (fun y : X×X=>(D y.1).symm y.2))
    (E : S≃S) (hE : ∀ y,E y=replaceRow R (fun x z=>D x z) y) (y : S) (v : X) :
    let r := R.adjoint (E y).2
    let w := fderiv ℝ (fun z : X×X=>(D z.1).symm z.2) (y.1,r) (v,0)
    fderiv ℝ E.symm (E y) (v,0)=(v,R w) := by
  intro r w
  let g := fun z : X×X=>(D z.1).symm z.2
  have hEq : E=rowEquiv R hR D := Equiv.ext hE
  have hInv : ⇑E.symm=replaceRow R (fun x z=>g (x,z)) := by
    rw [hEq]
    rfl
  have hPos : (E y).1=y.1 := by simp only [hE y,replaceRow]
  rw [hInv,replace_left R g hI,hPos]

/-- Same native old X-score plus the exact chart lag at the given upper
observation. `L` is the actual observed Haar relative log, `L₀` the
chosen old Gaussian likelihood relative log; `J` is the true chart
log-ratio. The displayed direction is on the actual inverse chart. -/
theorem actual (R : X→L[ℝ]A) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (D : X→X≃X) (hI : Differentiable ℝ (fun y : X×X=>(D y.1).symm y.2))
    (E : S≃S) (hE : ∀ y,E y=replaceRow R (fun x z=>D x z) y)
    (heI : Differentiable ℝ E.symm)
    (L L₀ J : S→ℝ) (hL₀ : Differentiable ℝ L₀) (hJ : Differentiable ℝ J)
    (hPull : L ∘ E=fun y=>L₀ y+J y)
    (y : S) (v zβ : X) (s : ℝ)
    (hRaw : ∀w,fderiv ℝ L₀ y (0,R w)=s*inner ℝ zβ w) :
    let r := R.adjoint (E y).2
    let w := fderiv ℝ (fun z : X×X=>(D z.1).symm z.2) (y.1,r) (v,0)
    fderiv ℝ L (E y) (v,0)=
      fderiv ℝ L₀ y (v,0)+(fderiv ℝ J y (v,R w)+s*inner ℝ zβ w) := by
  intro r w
  let F := fun z : S=>L₀ z+J z
  have hCompose : L=F ∘ E.symm := by
    funext z
    have h := congrFun hPull (E.symm z)
    change L (E (E.symm z))=F (E.symm z) at h
    rwa [E.apply_symm_apply] at h
  have hF : HasFDerivAt F (fderiv ℝ L₀ y+fderiv ℝ J y) (E.symm (E y)) := by
    rw [E.symm_apply_apply]
    exact (hL₀ y).hasFDerivAt.add (hJ y).hasFDerivAt
  have hJet := (hF.comp (E y) (heI (E y)).hasFDerivAt).fderiv
  have hDir : fderiv ℝ E.symm (E y) (v,0)=(v,R w) := inverse_left R hR D hI E hE y v
  rw [hCompose,hJet]
  change fderiv ℝ L₀ y (fderiv ℝ E.symm (E y) (v,0))+
    fderiv ℝ J y (fderiv ℝ E.symm (E y) (v,0))=_
  rw [hDir,show (v,R w)=(v,0)+(0,R w) from Prod.ext (add_zero _).symm (zero_add _).symm,
    map_add,hRaw,map_add]
  ring

end
end ColdStartV13.V0808InitialHEBPositionCotangent

#assert_standard_axioms ColdStartV13.V0808InitialHEBPositionCotangent.inverse_left
#print axioms ColdStartV13.V0808InitialHEBPositionCotangent.inverse_left
#assert_standard_axioms ColdStartV13.V0808InitialHEBPositionCotangent.actual
#print axioms ColdStartV13.V0808InitialHEBPositionCotangent.actual
