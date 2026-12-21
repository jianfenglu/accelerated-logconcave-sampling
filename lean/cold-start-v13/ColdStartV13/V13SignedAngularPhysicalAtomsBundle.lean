import ColdStartV13.V13SignedAngularFieldOperatorBundle

section
-- Module fragment physical_atoms
open Set
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowVolterra
open ColdStartV13.SignedAngularSmoothTapeRing ColdStartV13.SignedAngularTrueOperators
open ColdStartV13.SignedAngularTapeRead ColdStartV13.SignedAngularPhysicalGradTape
open ColdStartV13.SignedAngularActualTerms ColdStartV13.SignedAngularExactTape
open ColdStartV13.SignedAngularGeometryRules ColdStartV13.SignedAngularLocalizedAtoms
open ColdStartV13.SignedAngularReflectedSource ColdStartV13.SignedAngularInverseField
open ColdStartV13.SignedAngularTwoLeg ColdStartV13.SignedAngularAtomTape
open ColdStartV13.SignedAngularBranching (Atom)
namespace ColdStartV13.SignedAngularPhysicalAtoms
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "K"=>Option Bool×ι
local notation "X"=>V K
local notation "Op"=>X→L[ℝ]X
local notation "Path"=>C(UnitInterval,Op)
local notation "P"=>Path×Path

def actualCenter {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))} :(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain):=timeConstant (R:=P) (S:=chartDomain) (pairedConst (ι:=ι) (centerGate:Op))
def actualMinus {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))} :(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain):=timeConstant (R:=P) (S:=chartDomain) (-(1:P))

def actualOne {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))} :ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain:=
  timeConstant (R:=P) (S:=chartDomain) (1:P)

def actualA {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (r:ℝ) (gain B:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)):(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain):= (actualOne (ι:=ι) (chartDomain:=chartDomain))-liftedCLM (R:=P) chartDomain (prefixTape r) (gain*B)

def operatorAtoms {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (hS:IsOpen chartDomain) (r:ℝ) (B gain tangent:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)) (hI:∀p,IsUnit ((actualA (ι:=ι) (chartDomain:=chartDomain)) r gain B p)):
    Atom→(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)
  | .B=>B
  | .Bt=>(transposeField (ι:=ι) (chartDomain:=chartDomain)) B
  | .J=>inverse hS ((actualA (ι:=ι) (chartDomain:=chartDomain)) r gain B) hI
  | .Jt=>(transposeField (ι:=ι) (chartDomain:=chartDomain)) (inverse hS ((actualA (ι:=ι) (chartDomain:=chartDomain)) r gain B) hI)
  | .gain n=>iterate (R:=ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain) (D (R:=P) hS ((1:ℝ),(0:X))) n gain
  | .gainT n=>(transposeField (ι:=ι) (chartDomain:=chartDomain)) (iterate (R:=ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain) (D (R:=P) hS ((1:ℝ),(0:X))) n gain)
  | .tangent n=>iterate (R:=ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain) (D (R:=P) hS ((1:ℝ),(0:X))) n tangent
  | .tangentT n=>(transposeField (ι:=ι) (chartDomain:=chartDomain)) (iterate (R:=ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain) (D (R:=P) hS ((1:ℝ),(0:X))) n tangent)
  | .center=>(actualCenter (ι:=ι) (chartDomain:=chartDomain))
  | .centerT=>(transposeField (ι:=ι) (chartDomain:=chartDomain)) (actualCenter (ι:=ι) (chartDomain:=chartDomain))
  | .fixed=>(actualMinus (ι:=ι) (chartDomain:=chartDomain))

omit [DecidableEq ι] in
theorem transpose_one {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))} :(transposeField (ι:=ι) (chartDomain:=chartDomain)) (actualOne (ι:=ι) (chartDomain:=chartDomain))=(actualOne (ι:=ι) (chartDomain:=chartDomain)):=by
  apply Subtype.ext
  funext p
  change adjointTape (ι:=K) (1:P)=(1:P)
  apply Prod.ext <;> ext1 u <;> exact ContinuousLinearMap.adjoint_id

omit [DecidableEq ι] in
theorem transpose_involution {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (U:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)):(transposeField (ι:=ι) (chartDomain:=chartDomain)) ((transposeField (ι:=ι) (chartDomain:=chartDomain)) U)=U:=by
  apply Subtype.ext
  funext p
  change adjointTape (ι:=K) (adjointTape (ι:=K) (U.val p))=U.val p
  apply Prod.ext <;> ext1 u <;> exact ContinuousLinearMap.adjoint_adjoint _

omit [DecidableEq ι] in
theorem transpose_minus {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))} :(transposeField (ι:=ι) (chartDomain:=chartDomain)) ((actualMinus (ι:=ι) (chartDomain:=chartDomain)):(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain))=(actualMinus (ι:=ι) (chartDomain:=chartDomain)):=by
  apply Subtype.ext
  funext p
  change adjointTape (ι:=K) (-(1:P))=-(1:P)
  let A:Op:=ContinuousLinearMap.id ℝ X
  have hOne:adjointCLM (ι:=K) A=A:=ContinuousLinearMap.adjoint_id
  have hNeg:adjointCLM (ι:=K) (-A)=-A:=by
    rw [(adjointCLM (ι:=K)).map_neg,hOne]
  apply Prod.ext
  · ext1 u
    exact hNeg
  · ext1 u
    exact hNeg

omit [DecidableEq ι] in
theorem transpose_D {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}
    (hS:IsOpen chartDomain) (U:ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain):
    D (R:=P) hS ((1:ℝ),(0:X)) ((transposeField (ι:=ι) (chartDomain:=chartDomain)) U)=
    (transposeField (ι:=ι) (chartDomain:=chartDomain)) (D (R:=P) hS ((1:ℝ),(0:X)) U):=by
  let T:P→L[ℝ]P:=adjointTape (ι:=K)
  change D (R:=P) hS ((1:ℝ),(0:X)) (liftedCLM (R:=P) chartDomain T U)=
    liftedCLM (R:=P) chartDomain T (D (R:=P) hS ((1:ℝ),(0:X)) U)
  rw [D_CLM]

/-- The literal operator atoms satisfy the exact manuscript grammar; the
only first derivative hypothesis is the genuine physical B update already
identified by the canonical coefficient and the Gaussian skew rule. -/
theorem actual_geometry {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (hS:IsOpen chartDomain) (r ρ:ℝ) (B gain tangent:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain))
    (hI:∀p,IsUnit ((actualA (ι:=ι) (chartDomain:=chartDomain)) r gain B p))
    (hB:let a:=(operatorAtoms (ι:=ι) (chartDomain:=chartDomain)) hS r B gain tangent hI
      D (R:=P) hS ((1:ℝ),(0:X)) B=((G (ι:=ι) (chartDomain:=chartDomain)) hS ρ) (value a (liftedCLM (R:=P) chartDomain (prefixTape r)) ((G (ι:=ι) (chartDomain:=chartDomain)) hS ρ) ((realAdjGrad (ι:=ι) (chartDomain:=chartDomain)) hS ρ))):
    Geometry ((operatorAtoms (ι:=ι) (chartDomain:=chartDomain)) hS r B gain tangent hI)
      (liftedCLM (R:=P) chartDomain (prefixTape r)) ((G (ι:=ι) (chartDomain:=chartDomain)) hS ρ) ((realAdjGrad (ι:=ι) (chartDomain:=chartDomain)) hS ρ) (D (R:=P) hS ((1:ℝ),(0:X)))
      ((actualA (ι:=ι) (chartDomain:=chartDomain)) r gain B) ((transposeField (ι:=ι) (chartDomain:=chartDomain)) ((actualA (ι:=ι) (chartDomain:=chartDomain)) r gain B)):=by
  let a:=(operatorAtoms (ι:=ι) (chartDomain:=chartDomain)) hS r B gain tangent hI
  let A:=(actualA (ι:=ι) (chartDomain:=chartDomain)) r gain B
  let I : (ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)→+
      (ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain):=
    liftedCLM (R:=P) chartDomain (prefixTape r)
  let G₀:=(G (ι:=ι) (chartDomain:=chartDomain)) hS ρ
  let G₁:=(realAdjGrad (ι:=ι) (chartDomain:=chartDomain)) hS ρ
  let D₀ : (ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)→+
      (ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain):=
    D (R:=P) hS ((1:ℝ),(0:X))
  have hrule:=chart_inverse_right hS A hI
  have hlule:=chart_inverse_left hS A hI
  have hadjmain:(transposeField (ι:=ι) (chartDomain:=chartDomain)) (value a I G₀ G₁)=valueAdj a I G₀ G₁:=
    reflected a I G₀ G₁ (transposeField (ι:=ι) (chartDomain:=chartDomain)) transpose_mul (transpose_prefix r) rfl rfl
      (transpose_involution _) rfl transpose_minus (fun _=>rfl) (fun _=>transpose_involution _)
      (fun _=>rfl) (fun _=>transpose_involution _)
  have hB₁:D₀ (a .Bt)=G₁ (valueAdj a I G₀ G₁):=
    reverse_coefficient_update a D₀ I G₀ G₁ (transposeField (ι:=ι) (chartDomain:=chartDomain)) (fun _=>rfl)
      transpose_involution (transpose_D hS) rfl hadjmain hB
  refine ⟨rfl,?_,hrule,hlule,?_,?_,hB,hB₁,?_,?_,?_,?_,?_,?_,?_⟩
  · change (transposeField (ι:=ι) (chartDomain:=chartDomain)) ((actualOne (ι:=ι) (chartDomain:=chartDomain))-I (gain*B))=(actualOne (ι:=ι) (chartDomain:=chartDomain))-I ((transposeField (ι:=ι) (chartDomain:=chartDomain)) B*(transposeField (ι:=ι) (chartDomain:=chartDomain)) gain)
    rw [map_sub,transpose_one,transpose_prefix,transpose_mul]
  · change (transposeField (ι:=ι) (chartDomain:=chartDomain)) A*(transposeField (ι:=ι) (chartDomain:=chartDomain)) (inverse hS A hI)=(actualOne (ι:=ι) (chartDomain:=chartDomain))
    rw [←transpose_mul,hlule]
    exact transpose_one (ι:=ι) (chartDomain:=chartDomain)
  · change (transposeField (ι:=ι) (chartDomain:=chartDomain)) (inverse hS A hI)*(transposeField (ι:=ι) (chartDomain:=chartDomain)) A=(actualOne (ι:=ι) (chartDomain:=chartDomain))
    rw [←transpose_mul,hrule]
    exact transpose_one (ι:=ι) (chartDomain:=chartDomain)
  · intro n;rfl
  · intro n; exact transpose_D hS _
  · intro n;rfl
  · intro n; exact transpose_D hS _
  · exact D_time_constant hS _
  · let C:P:=pairedConst (ι:=ι) (centerGate:Op)
    change D (R:=P) hS ((1:ℝ),(0:X))
      (transposeField (ι:=ι) (chartDomain:=chartDomain)
        (timeConstant (R:=P) (S:=chartDomain) C))=_
    have hT:transposeField (ι:=ι) (chartDomain:=chartDomain)
        (timeConstant (R:=P) (S:=chartDomain) C)=
        timeConstant (R:=P) (S:=chartDomain) (adjointTape (ι:=K) C):=rfl
    rw [hT]
    exact D_time_constant hS _
  · exact D_time_constant hS _

end
end ColdStartV13.SignedAngularPhysicalAtoms
#print axioms ColdStartV13.SignedAngularPhysicalAtoms.transpose_minus
#print axioms ColdStartV13.SignedAngularPhysicalAtoms.transpose_D
#print axioms ColdStartV13.SignedAngularPhysicalAtoms.actual_geometry

end

