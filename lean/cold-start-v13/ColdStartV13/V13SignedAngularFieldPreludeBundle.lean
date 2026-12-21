import ColdStartV13.V13SignedAngularRawForcePrefixBundle
import Mathlib.Topology.ContinuousMap.Compact
import ColdStartV13.V13SignedAngularQuantitativeTerminalBundle
import ColdStartV13.V13SignedAngularQualifierBundle
import ColdStartV13.V13SignedAngularDivGradeBundle
import ColdStartV13.V13SignedAngularExactTape
import ColdStartV13.V13SignedAngularTreePrice
import ColdStartV13.V13SignedAngularGeometryCoreBundle
import ColdStartV13.V13SignedAngularInverseSpatialBank
import ColdStartV13.V13SignedAngularProductBundle
import ColdStartV13.V13SignedAngularAxisPrefixBundle
import ColdStartV13.V13SignedAngularShapePrefixBundle
import Mathlib.Tactic.NoncommRing
import ColdStartV13.V13SignedAngularGeometrySecondBundle
import ColdStartV13.VisitGaussianFixedBudget
import ColdStartV13.VisitGaussianPhysicalB
import ColdStartV13.V13SignedAngularOriginalInverseBank
import ColdStartV13.V13SignedAngularPairBochner
import ColdStartV13.V13SignedAngularCenterColumn
import ColdStartV13.V13SignedAngularAffineInverse
import ColdStartV13.V13SignedAngularPackedInverse
import ColdStartV13.V13SignedAngularDivergenceProduct
import ColdStartV13.V13SignedAngularFlattenMaterial
import ColdStartV13.V13SignedAngularSkewNorm
import ColdStartV13.V13SignedAngularTangentBank
import ColdStartV13.V13SignedAngularScheduleScale
import Mathlib.Analysis.Normed.Operator.Basic
import ColdStartV13.V13SignedAngularActualBC
import ColdStartV13.V13SignedAngularNoiseBlock
import ColdStartV13.V13SignedAngularCenterFactor

section
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowVolterra
namespace ColdStartV13.SignedAngularPathAlgebra
noncomputable section
variable (ι:Type) [Fintype ι]
abbrev Space:=V (Option Bool×ι)
abbrev Matrix:=Space ι→L[ℝ]Space ι
abbrev Leg:=C(UnitInterval,Matrix ι)
abbrev Tape:=Leg ι×Leg ι

/-- The normed algebra on the literal product of the two continuous
canonical tapes, with exactly its existing sup operator norm and
coordinatewise linear/ring operations. -/
instance legNormedAlgebra:NormedAlgebra ℝ (Leg ι):=by
  letI : CompactSpace UnitInterval :=
    isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact (Set.Icc (0:ℝ) 1))
  exact { ContinuousMap.normedSpace, ContinuousMap.algebra with }

instance tapeNormedAlgebra:NormedAlgebra ℝ (Tape ι):=
  { Prod.normedSpace, Prod.algebra ℝ (Leg ι) (Leg ι) with }

abbrev actualField (S : Set (ℝ × Space ι)) : Subring ((ℝ × Space ι) → Tape ι) :=
  ColdStartV13.SignedAngularSmoothTapeRing.field (X:=ℝ×Space ι) (R:=Tape ι) S

abbrev FieldCarrier (S : Set (ℝ × Space ι)) : Type := ↥(actualField ι S)

example (S : Set (ℝ × Space ι)) (U : FieldCarrier ι S) (p : ℝ × Space ι) : Tape ι :=
  U.val p

example (S : Set (ℝ × Space ι)) (U : ↥(actualField ι S)) (p : ℝ × Space ι) : Tape ι :=
  U p

example (S : Set (ℝ × Space ι)) (hS : IsOpen S) (U : ↥(actualField ι S)) (p : ℝ × Space ι) : Tape ι :=
  (ColdStartV13.SignedAngularSmoothTapeRing.D (X:=ℝ×Space ι) (R:=Tape ι) (S:=S) hS ((0:ℝ),(0:Space ι)) U).val p

#print axioms legNormedAlgebra
#print axioms tapeNormedAlgebra
end
end ColdStartV13.SignedAngularPathAlgebra
end

section
-- Module fragment tape_real_readout
open Set MeasureTheory
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowVolterra
open ColdStartV13.SignedAngularSmoothTapeRing ColdStartV13.SignedAngularTapeRead
open ColdStartV13.SignedAngularAtomicQual ColdStartV13.SignedAngularInverseSpatialBank
open ColdStartV13.SignedAngularTwoLeg ColdStartV13.SignedAngularTwoLegGrade
open ColdStartV13.SignedAngularFiberJets
open ColdStartV13.SignedAngularGradeLinear ColdStartV13.SignedAngularGradePrefix
open ColdStartV13.SignedAngularPhysicalExpressionGrade ColdStartV13.SignedAngularPhysicalGradRead
open ColdStartV13.SignedAngularMatrixBanks
namespace ColdStartV13.SignedAngularTapeRealReadout
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "K"=>Option Bool×ι
local notation "X"=>V K
local notation "Op"=>X→L[ℝ]X
local notation "Path"=>C(UnitInterval,Op)
local notation "P"=>Path×Path

def viewAt {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))} (z : ℝ) (U : ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain) :
    ColdStartV13.SignedAngularTwoLegGrade.LegField (Option Bool × ι) :=
  fun (b : Bool) (u : UnitInterval) (i j : Option Bool × ι) (w : V (Option Bool × ι)) =>
    let A : V (Option Bool × ι) →L[ℝ] V (Option Bool × ι) :=
      if b then ((U.val (z,w)).2 u) else ((U.val (z,w)).1 u)
    A (basisDir (ι:=Option Bool × ι) j) i

#print viewAt
#print axioms viewAt

example {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))} (z : ℝ) (U : ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain) :
    V (Option Bool × ι) → ColdStartV13.SignedAngularPathAlgebra.Tape ι :=
  fun w => U.val (z,w)


theorem view_fiber {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))} (hS:IsOpen chartDomain) (z:ℝ) (hz:∀w:X,(z,w)∈chartDomain) (U:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain))
    (b:Bool) (i j:K) (n:ℕ):
    FiberCN n (fun t=>clipped (viewAt z U) b t i j):=by
  have H:ContDiff ℝ ∞ (fun w:X=>U.val (z,w)):=contDiff_iff_contDiffAt.mpr fun w=>
    (smoothAt hS U (hz w)).comp w (contDiffAt_const.prodMk contDiffAt_id)
  cases b with
  | false=>exact path_entries_fiber (fun w:X=>(U.val (z,w)).1) H.fst i j n
  | true=>exact path_entries_fiber (fun w:X=>(U.val (z,w)).2) H.snd i j n

theorem prefix_read {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))} (r z:ℝ) (U:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)) (b:Bool) (u:UnitInterval):
    viewAt z (liftedCLM chartDomain (prefixTape r) U) b u=primitive r (viewAt z U) b u:=by
  funext i j w
  let L:Op→L[ℝ]ℝ:=entryCLM i j
  let Y:=U (z,w)
  have hInt (f₀:Path) (b:UnitInterval):
      L (∫s in Icc (0:ℝ) (b:ℝ),ImplicitRowVolterra.extend f₀ s)=
        ∫s in (0:ℝ)..(b:ℝ),L (ImplicitRowVolterra.extend f₀ s):=by
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le b.2.1]
    exact (L.intervalIntegral_comp_comm ((ImplicitRowVolterra.extend f₀).continuous.intervalIntegrable 0 (b:ℝ))).symm
  cases b with
  | false=>
    change L ((prefixTape r Y).1 u)=_
    have hF:(prefixTape r Y).1 u=
        (r/2) • (∫ s in Icc (0:ℝ) (u:ℝ),ImplicitRowVolterra.extend Y.1 s):=
      congrArg Prod.fst (prefixTape_formula r Y u)
    rw [hF,map_smul,hInt]
    rfl
  | true=>
    change L ((prefixTape r Y).2 u)=_
    have hS:(prefixTape r Y).2 u=
        (r/2) • ((∫ s in Icc (0:ℝ) 1,ImplicitRowVolterra.extend Y.1 s)+
          (∫ s in Icc (0:ℝ) (u:ℝ),ImplicitRowVolterra.extend Y.2 s)):=
      congrArg Prod.snd (prefixTape_formula r Y u)
    have hF:=hInt Y.1 fullEnd
    change L (∫ s in Icc (0:ℝ) 1,ImplicitRowVolterra.extend Y.1 s)=
      (∫ s in (0:ℝ)..1,L (ImplicitRowVolterra.extend Y.1 s)) at hF
    rw [hS,map_smul,map_add,hF,hInt Y.2 u]
    rfl

/-- Products, actual oriented prefixes, and all smoothness fields have
literal proofs. Only the two matrix commuting identities for the
explicit active rank-one Gaussian operators are supplied to this constructor. -/
def realize {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))} (hS:IsOpen chartDomain) (z:ℝ) (hz:∀w:X,(z,w)∈chartDomain) (r ρ:ℝ) (G H:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)→+(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain))
    (hg:∀U b u,viewAt z (G U) b u=actualGradDiv ρ (viewAt z U b u))
    (hh:∀U b u,viewAt z (H U) b u=tr (actualGradDiv ρ (tr (viewAt z U b u)))) :
    Readout (ι:=ι) r ρ (liftedCLM chartDomain (prefixTape r)) G H where
  view:=viewAt z
  product:=fun U V b u=>read_product (fun w=>U (z,w)) (fun w=>V (z,w)) b u
  integral:=prefix_read r z
  div:=hg
  adjDiv:=hh
  fiber:=view_fiber hS z hz

end
end ColdStartV13.SignedAngularTapeRealReadout
#print axioms ColdStartV13.SignedAngularTapeRealReadout.prefix_read
#print axioms ColdStartV13.SignedAngularTapeRealReadout.realize

end

section
-- Module fragment spatial_read
open Set Finset
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.SignedAngularActiveCommutator
open ColdStartV13.SignedAngularSmoothTapeRing ColdStartV13.SignedAngularTapeRead
open ColdStartV13.SignedAngularAtomicQual ColdStartV13.SignedAngularInverseSpatialBank
open ColdStartV13.ClockMatrixInverse ColdStartV13.SignedAngularPhysicalGradRead
namespace ColdStartV13.SignedAngularSpatialRead
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "K"=>Option Bool×ι
local notation "State"=>V K
local notation "M"=>State→L[ℝ]State

def rankEntry (i j:K):M:=(EuclideanSpace.proj j).smulRight (basisDir i)

theorem column_product (A:M) (i j a b:K):
    (A.comp (rankEntry i j)) (basisDir b) a=if b=j then A (basisDir i) a else 0:=by
  change A ((basisDir b j) • basisDir i) a=_
  rw [map_smul]
  by_cases h:b=j
  · subst b
    simp [basisDir,EuclideanSpace.single]
  · simp [basisDir,EuclideanSpace.single,h]

section Read
variable {R:Type*} [NormedRing R] [NormedAlgebra ℝ R]

abbrev pairCarrier (chartDomain : Set (ℝ×State)) : Type _ :=
  (ColdStartV13.SignedAngularSmoothTapeRing.field (X:=ℝ×State) (R:=R) chartDomain : Type _)

theorem full_spatial_read {chartDomain:Set (ℝ×State)} (hS:IsOpen chartDomain)
    (U:pairCarrier (R:=R) chartDomain) (L:R→L[ℝ]ℝ)
    (z:ℝ) (x:State) (hz:(z,x)∈chartDomain) (j:K):
    L ((ColdStartV13.SignedAngularSmoothTapeRing.D (X:=ℝ×State) (R:=R)
        (S:=chartDomain) hS ((0:ℝ),basisDir j) U).val (z,x))=
      partialD j (fun w:State=>L (U.val (z,w))) x:=by
  rw [ColdStartV13.SignedAngularSmoothTapeRing.D_read hS _ U hz]
  have hF:HasFDerivAt U.val (fderiv ℝ U.val (z,x)) (z,x):=
    ((ColdStartV13.SignedAngularSmoothTapeRing.smoothAt hS U hz).differentiableAt (by simp)).hasFDerivAt
  have H:HasFDerivAt (fun p:ℝ×State=>L (U.val p)) (L.comp (fderiv ℝ U.val (z,x))) (z,x):=
    L.hasFDerivAt.comp (z,x) hF
  have H₀:HasFDerivAt (fun w:State=>L (U.val (z,w)))
      ((L.comp (fderiv ℝ U.val (z,x))).comp (ContinuousLinearMap.inr ℝ ℝ State)) x:=
    H.comp x (hasFDerivAt_prodMk_right z x)
  unfold partialD
  rw [H₀.fderiv]
  rfl

end Read
end
end ColdStartV13.SignedAngularSpatialRead
#print axioms ColdStartV13.SignedAngularSpatialRead.column_product
#print axioms ColdStartV13.SignedAngularSpatialRead.full_spatial_read

end

