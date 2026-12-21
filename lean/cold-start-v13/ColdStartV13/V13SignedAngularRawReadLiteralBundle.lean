import ColdStartV13.V13SignedAngularBUpdateBundle
import ColdStartV13.V13SignedAngularRawPhysicalBCBundle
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
import ColdStartV13.V13SignedAngularGeometryBridgeBundle
import ColdStartV13.V13SignedAngularActualBC
import ColdStartV13.V13SignedAngularPackedTape
import ColdStartV13.V13SignedAngularPathInverseUnits
import ColdStartV13.V13SignedAngularPathRegularity

section
-- Module fragment atom_scale
open Finset
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.ClockMatrixInverse ColdStartV13.ClockProductRows
open ColdStartV13.VisitGaussianInverseSlots ColdStartV13.ClockAllSlotMatrixProduct
open private ColdStartV13.VisitGaussianJointFrozen.jet_fd from ColdStartV13.VisitGaussianJointFrozen
namespace ColdStartV13.SignedAngularAtomScale
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι

def scaledMat (c:ℝ) (A:Mat ι):Mat ι:=fun i j x=>c*A i j x

omit [DecidableEq ι] in
theorem scale_smooth (c:ℝ) (A:Mat ι) (hA:Smooth A):Smooth (scaledMat c A):=
  fun i j=>(hA i j).const_smul c

/-- Recover the original unnormalized force derivatives from the strict
B/(a r) donor, preserving its bank ceiling when a r is at most one. -/
theorem scale_bank (c ρ:ℝ) (A:Mat ι) (hA:Smooth A) (w:E) (n:ℕ)
    {C:ℝ} (hC:0≤C) (hc:|c|≤1) (H:Split (jetMatrix ρ w A n) C):
    Split (jetMatrix ρ w (scaledMat c A) n) C:=by
  have hh:jetMatrix ρ w (scaledMat c A) n=fun d i j=>c*jetMatrix ρ w A n d i j:=by
    funext d i j
    change jet ρ d (fun x=>c • A i j x) w=c*jet ρ d (A i j) w
    have hs:ContDiff ℝ ∞ (fun x:E=>c • A i j x):=(hA i j).const_smul c
    let d₀:=fun l:Fin n=>basisDir (d l)
    have hD:ContDiffAt ℝ n (A i j) w:=(hA i j).contDiffAt.of_le (by simp)
    calc
      _ = ρ^n * iteratedFDeriv ℝ n (fun x:E=>c • A i j x) w d₀ :=
        ColdStartV13.VisitGaussianJointFrozen.jet_fd ρ n d (fun x:E=>c • A i j x) hs w
      _ = c * (ρ^n * iteratedFDeriv ℝ n (A i j) w d₀) := by
        rw [iteratedFDeriv_const_smul_apply' hD]
        simp only [smul_apply,smul_eq_mul]
        ring
      _ = _ := congrArg (fun y:ℝ=>c*y)
        (ColdStartV13.VisitGaussianJointFrozen.jet_fd ρ n d (A i j) (hA i j) w).symm
  rw [hh]
  have H':=ColdStartV13.VisitGaussianJointFrozen.split_scalar c H
  have LL:|c| * C≤C:=mul_le_of_le_one_left hC hc
  intro p hp hn a b
  exact (H' p hp hn a b).trans (by gcongr)
end
end ColdStartV13.SignedAngularAtomScale
#print axioms ColdStartV13.SignedAngularAtomScale.scale_bank

end

section
-- Module fragment original_atoms
open Set Filter
open scoped ContDiff NNReal
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.SignedAngularAtomScale ColdStartV13.SignedAngularInverseSpatialBank
open ColdStartV13.SignedAngularOriginalInverseBank ColdStartV13.SignedAngularActualInverseUnit
open ColdStartV13.SignedAngularPackedInverse ColdStartV13.SignedAngularCenterColumn
open ColdStartV13.SignedAngularPackedObservation ColdStartV13.SignedAngularOrderedLift
open ColdStartV13.VisitGaussianPhysicalB ColdStartV13.VisitGaussianInverseSlots
open ColdStartV13.V13GainPhysicalRows ColdStartV13.V13OrderedGainGeometry ColdStartV13.V13GainPhysicalSolution
open ColdStartV13.SignedAngularSource
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.ClockMatrixInverse
namespace ColdStartV13.SignedAngularOriginalAtoms
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "K"=>Option Bool×ι
local notation "X"=>V K
local notation "Path"=>C(UnitInterval,E)

def originalB (Q:X→Path) (p:ℝ):Mat K:=
  SignedAngularInverseSpatialBank.entries (fun q=>fderiv ℝ (VisitGaussianPhysicalB.field Q none p) q)

def originalJ (r t θ:ℝ) (Q:X→Path) (u:UnitInterval):Mat K:=
  SignedAngularInverseSpatialBank.entries (fun p=>
    (fderiv ℝ (fun w=>packL (lifted r t θ (Q ∘ packL) u (unpackL w))) p).inverse)

theorem physical_raw_B_banks {U:E→ℝ} {κ a r t θ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hsmall:a*3≤1/8)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (hd:t^2+θ^2<1)
    (Y Q:X→Path)
    (hY:∀p,Y p=affine r t θ p+orderedOp r t θ (Q p))
    (hQ:∀p u,Q p u=posteriorForce (scaledPotential U a) (width r t θ u) (Y p u))
    (p:ℝ) (L:ℕ):
    let ρ:=Real.sqrt (1-t^2-θ^2)
    let b:=128*(2*(L:ℝ)+1)
    Smooth (originalB Q p) ∧ ∀w n,n≤2*L→Split (jetMatrix ρ w (originalB Q p) n) (b*b^n):=by
  intro ρ b
  let A:=normalizedB a r Q none p
  have hB:=physical_B hk ha hr hr1 hsmall hU hsc hLip x₀ hmode hd Y Q hY hQ none p L
  have hB':Smooth A:=hB.1
  have hb:0<b:=by dsimp [b];positivity
  have hc:|a*r|≤1:=by
    rw [abs_of_pos (mul_pos ha hr)]
    exact (mul_le_of_le_one_right ha.le hr1).trans (by linarith)
  have he:originalB Q p=scaledMat (a*r) A:=by
    funext i j w
    let V:=fderiv ℝ (VisitGaussianPhysicalB.field Q none p) w
    change V (basisDir j) i=(a*r)*(((a*r)⁻¹ • V) (basisDir j) i)
    simp only [smul_apply,PiLp.smul_apply,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ (mul_ne_zero ha.ne' hr.ne'),one_mul]
  rw [he]
  refine ⟨scale_smooth (a*r) A hB',fun w n hn=>?_⟩
  apply scale_bank _ _ _ hB' _ _ (by positivity) hc
  have hprice:b^(n+1)=b*b^n:=pow_succ' b n
  rw [←hprice]
  exact hB.2 w n hn

theorem physical_original_J_smooth {U:E→ℝ} {κ a r t θ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hsmall:a*3≤1/8)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (hd:t^2+θ^2<1)
    (Y Q:X→Path)
    (hY:∀p,Y p=affine r t θ p+orderedOp r t θ (Q p))
    (hQ:∀p u,Q p u=posteriorForce (scaledPotential U a) (width r t θ u) (Y p u))
    (u:UnitInterval):
    Smooth (originalJ r t θ Q u):=by
  have hQC:=ColdStartV13.SignedAngularSpatialAnalytic.actual_force_spatial_analytic hk ha hr hr1 hsmall hU hsc hLip x₀ hmode hd Y Q hY hQ
  let A:=fun p=>fderiv ℝ (fun w=>packL (lifted r t θ (Q ∘ packL) u (unpackL w))) p
  have hA:ContDiff ℝ ω A:=(packed_chart_smooth r t θ Q hQC u).fderiv_right (by simp)
  have hI(p:X):(A p).IsInvertible:=
    (packed_physical_unit hk ha hr hr1 hsmall hU hsc hLip x₀ hmode hd Y Q hY hQ u p).1
  exact entry_smooth (contDiff_iff_contDiffAt.mpr
    (fun p=>((hI p).contDiffAt_map_inverse (n:=ω)).comp p hA.contDiffAt))

end
end ColdStartV13.SignedAngularOriginalAtoms
#print axioms ColdStartV13.SignedAngularOriginalAtoms.physical_raw_B_banks
#print axioms ColdStartV13.SignedAngularOriginalAtoms.physical_original_J_smooth

end

section
-- Module fragment atom_readouts
open Set
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.SignedAngularTwoLeg
open ColdStartV13.SignedAngularSmoothTapeRing ColdStartV13.SignedAngularLocalizedAtoms
open ColdStartV13.SignedAngularPhysicalAtoms ColdStartV13.SignedAngularOriginalAtoms
open ColdStartV13.SignedAngularActualInverseUnit ColdStartV13.SignedAngularForwardTape
open ColdStartV13.SignedAngularAtomTape ColdStartV13.SignedAngularChart
open ColdStartV13.SignedAngularPackedObservation ColdStartV13.SignedAngularCenterColumn
open ColdStartV13.SignedAngularTapeRealReadout ColdStartV13.SignedAngularBUpdateTape
open ColdStartV13.SignedAngularPhysicalGradTape ColdStartV13.SignedAngularLegView
open ColdStartV13.SignedAngularInverseField ColdStartV13.SignedAngularInverseSpatialBank
open ColdStartV13.SignedAngularBranching (Atom)
namespace ColdStartV13.SignedAngularAtomReadouts
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "K"=>Option Bool×ι
local notation "X"=>V K
local notation "QPath"=>C(UnitInterval,E)
local notation "Op"=>X→L[ℝ]X
local notation "Path"=>C(UnitInterval,Op)
local notation "P"=>Path×Path

def actualBField {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (hS:IsOpen chartDomain) (Q:ℝ×X→QPath) (hQ:ContDiffOn ℝ ∞ Q chartDomain):(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain):=
  localized hS (rawForce Q) (raw_force_smooth hS Q hQ)

theorem read_B {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (hS:IsOpen chartDomain) (z:ℝ) (hz:∀p:X,(z,p)∈chartDomain) (Q:ℝ×X→QPath) (hQ:ContDiffOn ℝ ∞ Q chartDomain)
    (b:Bool) (u:UnitInterval):
    viewAt z (actualBField hS Q hQ) b u=originalB (fun w=>Q (z,w)) (legPoint b u):=by
  funext i j w
  rw [←readEntry b u z (actualBField hS Q hQ) i j w]
  have H:=physical_b_read hS Q hQ b u i j (z,w) (hz w)
  change entryA b u i j (actualBField hS Q hQ (z,w))=
    partialD j (fun w=>qRead Q b u (z,w) i) w at H
  rw [H]
  let L:QPath→L[ℝ]X:=(includeBlock (none:Option Bool)).comp (ContinuousMap.evalCLM ℝ (legPoint b u))
  let F₀:=fun w:X=>L (Q (z,w))
  have hS₀:DifferentiableAt ℝ F₀ w:=L.differentiableAt.comp w
    (((hQ.contDiffAt (hS.mem_nhds (hz w))).differentiableAt (by simp)).comp w
      ((hasFDerivAt_prodMk_right (𝕜:=ℝ) z w).differentiableAt))
  have hEq:VisitGaussianPhysicalB.field (fun w:X=>Q (z,w)) none (legPoint b u)=F₀:=by
    funext h
    change includeBlock (none:Option Bool)
        (Q (z,h) (projIcc 0 1 zero_le_one (legPoint b u:ℝ)))=
      includeBlock (none:Option Bool) (Q (z,h) (legPoint b u))
    rw [projIcc_of_mem _ (legPoint b u).2]
  unfold originalB SignedAngularInverseSpatialBank.entries partialD
  rw [hEq]
  let e:X→L[ℝ]ℝ:=EuclideanSpace.proj i
  have hD:fderiv ℝ (fun v:X=>e (F₀ v)) w=e.comp (fderiv ℝ F₀ w):=
    (e.hasFDerivAt.comp w hS₀.hasFDerivAt).fderiv
  change fderiv ℝ (fun v:X=>e (F₀ v)) w (basisDir j)=_
  (rw [hD]; rfl)

theorem read_J {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (hS:IsOpen chartDomain) (z r t ψ:ℝ) (hz:∀p:X,(z,p)∈chartDomain)
    (Q:ℝ×X→QPath) (hQ:ContDiffOn ℝ ∞ Q chartDomain)
    (gain tangent:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)) (hI:∀p,IsUnit (actualA r gain (actualBField hS Q hQ) p))
    (hGain:∀w:X,gain (z,w)=gainTape t ψ z)
    (hDirect:∀p:X,∀u:UnitInterval,(fderiv ℝ (fun w=>packL (lifted r t (signedAngle ψ z)
      ((fun q=>Q (z,q)) ∘ packL) u (unpackL w))) p).IsInvertible) (b:Bool) (u:UnitInterval):
    viewAt z (operatorAtoms hS r (actualBField hS Q hQ) gain tangent hI .J) b u=
      originalJ r t (signedAngle ψ z) (fun w=>Q (z,w)) (legPoint b u):=by
  funext i j w
  let B:=actualBField hS Q hQ
  let A:=actualA r gain B
  have Hq:ContDiffAt ℝ 1 Q (z,w):=(hQ.contDiffAt (hS.mem_nhds (hz w))).of_le (by simp)
  have hA:A (z,w)=directTape r t ψ Q (z,w):=by
    rw [physical_forward r t ψ Q (z,w) Hq]
    change 1-prefixTape r (gain (z,w)*B (z,w))=_
    rw [hGain]
    change 1-prefixTape r (gainTape t ψ z*zeroOutside chartDomain (rawForce Q) (z,w))=_
    have hZ:zeroOutside (R:=P) chartDomain (rawForce Q) (z,w)=rawForce Q (z,w):=
      ite_eq_left (hz w)
    rw [hZ]
  have hJ:=direct_inverse_reads r t ψ Q (z,w) Hq (hDirect w) u
  rw [←readEntry b u z (operatorAtoms hS r B gain tangent hI .J) i j w]
  change entryA b u i j (Ring.inverse (A (z,w)))=_
  rw [hA]
  cases b
  · exact congrArg (fun q:Op×Op=>q.1 (basisDir j) i) hJ
  · exact congrArg (fun q:Op×Op=>q.2 (basisDir j) i) hJ

end
end ColdStartV13.SignedAngularAtomReadouts
#print axioms ColdStartV13.SignedAngularAtomReadouts.read_B
#print axioms ColdStartV13.SignedAngularAtomReadouts.read_J

end

section
-- Module fragment literal_coefficient
open Set
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowVolterra
open ColdStartV13.SignedAngularSmoothTapeRing ColdStartV13.SignedAngularPhysicalAtoms
open ColdStartV13.SignedAngularActualTerms ColdStartV13.SignedAngularSourceLiteral
open ColdStartV13.SignedAngularTapeRead ColdStartV13.SignedAngularTwoLeg
open ColdStartV13.SignedAngularTrueOperators ColdStartV13.SignedAngularInverseField ColdStartV13.SignedAngularPhysicalGradTape
namespace ColdStartV13.SignedAngularLiteralCoefficient
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "K"=>Option Bool×ι
local notation "X"=>V K
local notation "Op"=>X→L[ℝ]X
local notation "Path"=>C(UnitInterval,Op)
local notation "P"=>Path×Path

/-- Direct pointwise unfold of the actual grammar, valid on each
leg and jointly for both legs. In particular true ∇δ does not enter
the original order-zero coefficient value. -/
theorem evaluate {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (hS:IsOpen chartDomain) (r ρ:ℝ) (B gain tangent:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain))
    (hI:∀p,IsUnit (actualA r gain B p)) (p:ℝ×X):
    let a:=operatorAtoms hS r B gain tangent hI
    let J:=inverse hS (actualA r gain B) hI
    value a (liftedCLM (R:=P) chartDomain (prefixTape r)) (G hS ρ) (realAdjGrad hS ρ) p=
      paddedCoefficient r (B p) (J p) ((actualCenter:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)) p) (tangent p) (gain p):=by
  intro a J
  (rw [value_eq a (liftedCLM (R:=P) chartDomain (prefixTape r)) (G hS ρ) (realAdjGrad hS ρ) (by rfl)]; rfl)


end
end ColdStartV13.SignedAngularLiteralCoefficient
#print axioms ColdStartV13.SignedAngularLiteralCoefficient.evaluate
end

