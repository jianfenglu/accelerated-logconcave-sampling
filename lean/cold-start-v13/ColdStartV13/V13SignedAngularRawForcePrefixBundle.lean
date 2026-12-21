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
-- Module fragment tape_read
open ColdStartV13.ImplicitRowKernelBlocks
open Set MeasureTheory
open scoped InnerProduct
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowVolterra
open ColdStartV13.SignedAngularAtomicQual ColdStartV13.SignedAngularInverseSpatialBank
open ColdStartV13.ClockMatrixInverse ColdStartV13.SignedAngularMatrixBanks
open ColdStartV13.SignedAngularTwoLeg
namespace ColdStartV13.SignedAngularTapeRead
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "R"=>E→L[ℝ]E
local notation "Path"=>C(UnitInterval,R)
local notation "P"=>Path×Path

def adjointCLM:R→L[ℝ]R:=
  (ContinuousLinearMap.adjoint (𝕜:=ℝ)).toContinuousLinearEquiv.toContinuousLinearMap

theorem adjoint_entries (F:E→R):
    entries (fun w=>(F w).adjoint)=tr (entries F):=by
  funext i j w
  have h:=ContinuousLinearMap.adjoint_inner_left (F w) (basisDir i) (basisDir j)
  rw [←real_inner_comm ((F w).adjoint (basisDir j)) (basisDir i)] at h
  simpa only [entries,tr,basisDir,EuclideanSpace.inner_single_left,map_one,one_mul] using h

def adjointTape:P→L[ℝ]P:=
  ((mapPath adjointCLM).comp (ContinuousLinearMap.fst ℝ Path Path)).prod
    ((mapPath adjointCLM).comp (ContinuousLinearMap.snd ℝ Path Path))

omit [DecidableEq ι] in
theorem adjoint_tape_mul (U V:P):
    adjointTape (U*V)=adjointTape V*adjointTape U:=by
  apply Prod.ext <;> ext1 u <;> exact ContinuousLinearMap.adjoint_comp _ _

def readLeg (F:E→P) (p:Bool) (u:UnitInterval):Mat ι:=
  entries (fun w=>if p then (F w).2 u else (F w).1 u)

theorem read_product (F G:E→P) (p:Bool) (u:UnitInterval):
    readLeg (fun w=>F w*G w) p u=matProduct (readLeg F p u) (readLeg G p u):=by
  cases p
  · exact (entries_comp (fun w=>(F w).1 u) (fun w=>(G w).1 u)).symm
  · exact (entries_comp (fun w=>(F w).2 u) (fun w=>(G w).2 u)).symm

theorem read_transpose (F:E→P) (p:Bool) (u:UnitInterval):
    readLeg (fun w=>adjointTape (F w)) p u=tr (readLeg F p u):=by
  cases p
  · exact adjoint_entries (fun w=>(F w).1 u)
  · exact adjoint_entries (fun w=>(F w).2 u)

omit [DecidableEq ι] in
theorem prefix_adjoint (r:ℝ) (U:P):adjointTape (prefixTape r U)=
    prefixTape r (adjointTape U):=by
  let A:R→L[ℝ]R:=adjointCLM
  have hMap (F:Path) (b:ℝ):
      A (∫s in Icc (0:ℝ) b, ImplicitRowVolterra.extend F s)=
        ∫s in Icc (0:ℝ) b, ImplicitRowVolterra.extend (mapPath A F) s:=by
    have hInt:IntegrableOn (ImplicitRowVolterra.extend F) (Icc (0:ℝ) b) volume:=
      (ImplicitRowVolterra.extend F).continuous.continuousOn.integrableOn_compact isCompact_Icc
    exact (A.integral_comp_comm hInt).symm
  have hF(F:P)(u:UnitInterval):(prefixTape r F).1 u=
      (r/2) • (∫ s in Icc (0:ℝ) (u:ℝ),ImplicitRowVolterra.extend F.1 s):=
    congrArg Prod.fst (prefixTape_formula r F u)
  have hS(F:P)(u:UnitInterval):(prefixTape r F).2 u=
      (r/2) • ((∫ s in Icc (0:ℝ) 1,ImplicitRowVolterra.extend F.1 s)+
        (∫ s in Icc (0:ℝ) (u:ℝ),ImplicitRowVolterra.extend F.2 s)):=
    congrArg Prod.snd (prefixTape_formula r F u)
  apply Prod.ext <;> ext1 u
  · change A ((prefixTape r U).1 u)=(prefixTape r (adjointTape U)).1 u
    rw [hF,hF,map_smul,hMap]
    rfl
  · change A ((prefixTape r U).2 u)=(prefixTape r (adjointTape U)).2 u
    rw [hS,hS,map_smul,map_add,hMap,hMap]
    rfl

end
end ColdStartV13.SignedAngularTapeRead
#print axioms ColdStartV13.SignedAngularTapeRead.adjoint_entries
#print axioms ColdStartV13.SignedAngularTapeRead.read_product
#print axioms ColdStartV13.SignedAngularTapeRead.prefix_adjoint

end


section
-- Module fragment actual_force_join
open Set Finset MeasureTheory
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature
open ColdStartV13.GainPath ColdStartV13.GainCenterField ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.SignedAngularOrderedLift
open ColdStartV13.SignedAngularCenterColumn ColdStartV13.SignedAngularChart
open ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularScheduleScale
open ColdStartV13.SignedAngularTangentBank ColdStartV13.SignedAngularPairBochner
open ColdStartV13.SignedAngularFlattenMaterial ColdStartV13.SignedAngularOriginalSkew
open ColdStartV13.SignedAngularActualBC ColdStartV13.SignedAngularFlatNoise
open ColdStartV13.SignedAngularForceBridge ColdStartV13.SignedAngularSkewRule
open ColdStartV13.SignedAngularVelocityGaussian ColdStartV13.SignedAngularPackedBridge
open ColdStartV13.SignedAngularActiveCommutator ColdStartV13.VisitGaussianFixedCenter
namespace ColdStartV13.SignedAngularActualForceJoin
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "P"=>E×(E×E)
local notation "X"=>V (Option Bool×ι)
local notation "N"=>Bool×ι
local notation "W"=>V N
local notation "D"=>V (ι⊕ι)
local notation "Path"=>C(UnitInterval,E)
local notation "Op"=>X→L[ℝ]X

/-- The force adjoint coefficient exactly as written by the already
kernel-checked prefix identity, before orthogonal repacking. -/
def manuscriptColumn (U:E→ℝ) (a r t ψ:ℝ) (Q:ℝ×P→Path)
    (z:ℝ) (x:E) (b:ℝ) (p:D):D→L[ℝ]E:=
  let F:=scaledPotential U a
  let θ:=signedAngle ψ z
  let c:=projIcc (0:ℝ) 1 zero_le_one
  let s:=c b
  let O:=fun w:E×E=>observe r t θ (fun q=>Q (z,q)) s (x,w)
  let J:=(flatten ι).comp ((fderiv ℝ O (split ι p)).inverse.comp (unflatten ι))
  let h:=(flatten ι).comp (gainBank (tangent ψ s))
  let K:=fun d u=>pathK F r t θ ψ (fun q=>Q (z,q)) x d (c u) p
  let B:=fderiv ℝ (fun q:P=>Q (z,q) s) (x,split ι p)
  let J₀:=(fderiv ℝ (lifted r t θ (fun q=>Q (z,q)) s) (x,split ι p)).inverse
  let Z:= (ContinuousLinearMap.inr ℝ E (E×E)).comp (unflatten ι)
  let C₀:=J₀.comp ((ContinuousLinearMap.inl ℝ E (E×E)).comp (h.adjoint.comp J.adjoint))
  let C:=C₀+r^2 • Z.comp ((∫u in (0:ℝ)..(min b (1/2)),K (0,2*θ) u)+
    (∫u in (min b (1/2))..b,K (2*t,0) u))
  B.comp C

set_option maxHeartbeats 500000 in
/-- Use the literal original ∂zQ=δ_Z(BC) and same orthogonal seed
relabeling to attach the normalized tape read to the true signed force.
The sole identification here is coefficient equality, before the
divergence; it cannot assume any angular derivative or bound. -/
theorem force_prefix {U:E→ℝ} {κ a r t ψ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x)
    (Y Q:ℝ×P→Path)
    (hQc:∀p,t^2+(signedAngle ψ p.1)^2<1→ContDiffAt ℝ 2 Q p)
    (hY:∀z,t^2+(signedAngle ψ z)^2<1→∀q:P,
      Y (z,q)=affine r t (signedAngle ψ z) (packed q.1 q.2.1 q.2.2)+orderedOp r t (signedAngle ψ z) (Q (z,q)))
    (hQ:∀z,t^2+(signedAngle ψ z)^2<1→∀q:P,∀u,
      Q (z,q) u=posteriorForce (scaledPotential U a) (width r t (signedAngle ψ z) u) (Y (z,q) u))
    (z ρ:ℝ) (hz:t^2+(signedAngle ψ z)^2<1) (x:E) (w:W) (b:UnitInterval)
    (V:X→Op) (hV:ContDiff ℝ ∞ V)
    (hVcenter:∀(p:X)(i:Bool)(j:ι)(v:X),V p v (some i,j)=0)
    (hCoeff:∀v:W,
      manuscriptColumn U a r t ψ Q z x (b:ℝ) (relabel (Equiv.boolProdEquivSum ι) v)=
        ρ^2 • ((projectBlock (none:Option Bool)).comp ((V (pull x v)).comp originalNoisePad)))
    (i:Option Bool×ι):
    deriv (fun ξ=>includeBlock (none:Option Bool)
        (Q (ξ,(x,split ι (relabel (Equiv.boolProdEquivSum ι) w))) b) i) z=
      ρ^2*noiseDiv univ (fun j v=>V (pull x v) (basisDir (twoCoordinates j)) i) w:=by
  let e:=Equiv.boolProdEquivSum ι
  let B:=fun p:D=>manuscriptColumn U a r t ψ Q z x (b:ℝ) p
  let Z:=fun j p=>B p (basisDir j)
  have H:=actual_BC hk ha hr hr1 hU hsc hLip x₀ hmode Y Q hQc hY hQ z hz x (relabel e w) b b.2
  have hb:(projIcc (0:ℝ) 1 zero_le_one (b:ℝ))=b:=projIcc_of_mem _ b.2
  dsimp only at H
  have hc:deriv (fun ξ=>Q (ξ,(x,split ι (relabel e w))) b) z=vectorDiv univ Z (relabel e w):=by
    change deriv (fun ξ=>Q (ξ,(x,split ι (relabel e w))) b) z=
      vectorDiv univ (fun j p=>manuscriptColumn U a r t ψ Q z x (b:ℝ) p (basisDir j)) (relabel e w)
    unfold manuscriptColumn
    simpa only [hb,ContinuousLinearMap.comp_apply] using H
  rcases i with ⟨o,i⟩
  cases o with
  | some o=>
    simp [includeBlock_apply,hVcenter,noiseDiv,adjoint,partialD]
  | none=>
    have hF:=force_rows (ρ^2) x w Z V hV
      (fun i v=>by
        change manuscriptColumn U a r t ψ Q z x (b:ℝ) (relabel e v) (basisDir (e i))=_
        rw [hCoeff]
        change ρ^2 • projectBlock (none:Option Bool) (V (pull x v) (originalNoisePad (basisDir (e i))))=_
        rw [packed_noise_basis]) i
    let F:=fun ξ=>Q (ξ,(x,split ι (relabel e w))) b
    have hs:DifferentiableAt ℝ F z:=by
      have hA:ContDiffAt ℝ 2 (fun ξ=>Q (ξ,(x,split ι (relabel e w)))) z:=
        (hQc _ hz).comp z (contDiffAt_id.prodMk contDiffAt_const)
      exact ((ContinuousMap.evalCLM ℝ b):Path→L[ℝ]E).differentiableAt.comp z
        (hA.differentiableAt (by norm_num))
    have hd:deriv (fun ξ=>F ξ i) z=deriv F z i:=by
      let L:E→L[ℝ]ℝ:=EuclideanSpace.proj i
      exact (L.hasFDerivAt.comp_hasDerivAt z hs.hasDerivAt).deriv
    have hInc:(fun ξ=>includeBlock (none:Option Bool) (F ξ) (none,i))=(fun ξ=>F ξ i):=by
      funext ξ
      simp [includeBlock_apply]
    change deriv (fun ξ=>includeBlock (none:Option Bool) (F ξ) (none,i)) z=_
    rw [hInc,hd]
    change deriv (fun ξ=>Q (ξ,(x,split ι (relabel e w))) b) z i=_
    rw [hc]
    exact hF
end
end ColdStartV13.SignedAngularActualForceJoin
#print axioms ColdStartV13.SignedAngularActualForceJoin.force_prefix
end

section
-- Module fragment contiguous_donors
open ColdStartV13.ImplicitRowKernelBlocks
open Set
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowVolterra
open ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.SignedAngularPackedTape ColdStartV13.SignedAngularPathInverseUnits
open ColdStartV13.SignedAngularJointTape ColdStartV13.SignedAngularForwardTape
open ColdStartV13.SignedAngularLegView ColdStartV13.SignedAngularAtomTape
open ColdStartV13.SignedAngularCenterColumn ColdStartV13.SignedAngularPackedObservation
open ColdStartV13.SignedAngularChart ColdStartV13.SignedAngularAdjointPadding
namespace ColdStartV13.SignedAngularContiguousDonors
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "X"=>V (Option Bool×ι)
local notation "Op"=>X→L[ℝ]X
local notation "Path"=>C(UnitInterval,Op)
local notation "QPath"=>C(UnitInterval,E)
local notation "BPath"=>C(UnitInterval,X→L[ℝ]E)

def packedDifferential (r t ψ:ℝ) (Q:ℝ×X→QPath) (p:ℝ×X) (u:UnitInterval):Op:=
  fderiv ℝ (fun w=>packL (lifted r t (signedAngle ψ p.1)
    ((fun q=>Q (p.1,q)) ∘ packL) u (unpackL w))) p.2

omit [DecidableEq ι] in
theorem contiguous_inverse (r t ψ:ℝ) (Q:ℝ×X→QPath) (p:ℝ×X)
    (hQ:ContDiffAt ℝ 1 Q p) (H:∀u,(packedDifferential r t ψ Q p u).IsInvertible):
    ∃ J:Path,(∀u,J u=(packedDifferential r t ψ Q p u).inverse) ∧
      Ring.inverse (directTape r t ψ Q p)=onLegs J:=by
  let A:=spatialTape (ΦTape r t ψ Q) p
  have hD:=((ΦTape_contDiffAt 1 r t ψ Q p hQ).differentiableAt one_ne_zero)
  have hA(u:UnitInterval):A u=packedDifferential r t ψ Q p u:=by
    dsimp only [A,packedDifferential]
    rw [spatialTape_eq _ p hD,funext (fun w=>ΦTape_read r t ψ Q (p.1,w) u)]
  have hI(u:UnitInterval):(A u).IsInvertible:=(hA u).symm ▸ H u
  let J:Path:=inverseTape A hI
  have hJ(u:UnitInterval):J u=(packedDifferential r t ψ Q p u).inverse:=by
    change (A u).inverse=_
    rw [hA]
  refine ⟨J,hJ,?_⟩
  apply Prod.ext
  · ext1 u
    exact (congrArg Prod.fst (ColdStartV13.SignedAngularActualInverseUnit.direct_inverse_reads
      r t ψ Q p hQ H u)).trans (hJ _).symm
  · ext1 u
    exact (congrArg Prod.snd (ColdStartV13.SignedAngularActualInverseUnit.direct_inverse_reads
      r t ψ Q p hQ H u)).trans (hJ _).symm

omit [DecidableEq ι] in
theorem contiguous_force (Q:ℝ×X→QPath) (p:ℝ×X) (hQ:DifferentiableAt ℝ Q p):
    ∃(B:BPath)(B₀:Path),
      (∀u,B u=fderiv ℝ (fun v:X=>Q (p.1,v) u) p.2) ∧
      (∀u,B₀ u=(includeBlock (none:Option Bool)).comp (B u)) ∧ rawForce Q p=onLegs B₀:=by
  let e:E→L[ℝ]X:=includeBlock none
  let R:X→L[ℝ]E:=projectBlock none
  let BP:Path:=spatialTape (fun p=>mapPath e (Q p)) p
  let B:BPath:=mapPath (ContinuousLinearMap.compL ℝ X X E R) BP
  have hS:DifferentiableAt ℝ (fun p=>mapPath e (Q p)) p:=(mapPath e).differentiableAt.comp p hQ
  have hF(u:UnitInterval):BP u=e.comp (fderiv ℝ (fun v:X=>Q (p.1,v) u) p.2):=by
    rw [show BP u=fderiv ℝ (fun v:X=>mapPath e (Q (p.1,v)) u) p.2 from spatialTape_eq _ p hS u]
    let L:QPath→L[ℝ]E:=ContinuousMap.evalCLM ℝ u
    have hPair:DifferentiableAt ℝ (fun v:X=>(p.1,v)) p.2:=
      (hasFDerivAt_prodMk_right p.1 p.2).differentiableAt
    have hA:DifferentiableAt ℝ (fun v:X=>Q (p.1,v) u) p.2:=
      L.differentiableAt.comp p.2 (hQ.comp _ hPair)
    exact (e.hasFDerivAt.comp p.2 hA.hasFDerivAt).fderiv
  have hId:R.comp e=ContinuousLinearMap.id ℝ E:=by
    apply ContinuousLinearMap.ext
    exact project_includeBlock (none:Option Bool)
  have hB(u:UnitInterval):B u=fderiv ℝ (fun v:X=>Q (p.1,v) u) p.2:=by
    change R.comp (BP u)=_
    rw [hF,←ContinuousLinearMap.comp_assoc,hId,ContinuousLinearMap.id_comp]
  exact ⟨B,BP,hB,fun u=>by rw [hF,hB],rfl⟩
end
end ColdStartV13.SignedAngularContiguousDonors
#print axioms ColdStartV13.SignedAngularContiguousDonors.contiguous_inverse
#print axioms ColdStartV13.SignedAngularContiguousDonors.contiguous_force
end

section
-- Module fragment literal_coefficient
open Set
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowVolterra
open ColdStartV13.SignedAngularTapeRead ColdStartV13.SignedAngularTwoLeg
namespace ColdStartV13.SignedAngularLiteralCoefficient
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "K"=>Option Bool×ι
local notation "X"=>V K
local notation "Op"=>X→L[ℝ]X
local notation "Path"=>C(UnitInterval,Op)
local notation "P"=>Path×Path

/-- The exact augmented B C coefficient with two original ordered
prefix legs. This is a concrete tape, not an arbitrary Sobolev donor. -/
def paddedCoefficient (r:ℝ) (B J M V D:P):P:=
  B*(J*M*adjointTape V*adjointTape J+
    prefixTape r (J*(V*(B*J*M)*adjointTape D-D*(B*J*M)*adjointTape V)*adjointTape J))


end
end ColdStartV13.SignedAngularLiteralCoefficient
end

section
-- Module fragment padded_prefix_transport
open ColdStartV13.ImplicitRowKernelBlocks
open Set MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowVolterra
open ColdStartV13.SignedAngularTwoLeg ColdStartV13.SignedAngularLegView
open ColdStartV13.SignedAngularSplicedPrefix
open ColdStartV13.SignedAngularAugmentedCoefficient ColdStartV13.SignedAngularCoefficientJoin
open ColdStartV13.SignedAngularPaddedWords ColdStartV13.SignedAngularTapeRead
open ColdStartV13.SignedAngularLiteralCoefficient ColdStartV13.SignedAngularPackedTape
open ColdStartV13.SignedAngularSkewNorm
namespace ColdStartV13.SignedAngularPaddedPrefixTransport
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "X"=>V (Option Bool×ι)
local notation "D"=>V (ι⊕ι)
local notation "O"=>X→L[ℝ]X
local notation "Path"=>C(UnitInterval,O)
local notation "P"=>Path×Path
local notation "BPath"=>C(UnitInterval,X→L[ℝ]E)

def prefixPoint (b:Bool) (u:UnitInterval):UnitInterval:=if b then secondLeg u else firstLeg u

def readLegOp (b:Bool) (u:UnitInterval) (F:P):O:=if b then F.2 u else F.1 u

def adjPath (A:Path):Path:=mapPath adjointCLM A

def skewPath (B A M h d:Path):Path:=
  A*(h*(B*A*M)*adjPath d-d*(B*A*M)*adjPath h)*adjPath A

omit [DecidableEq ι] in
theorem skewAt (B A M h d:Path) (u:UnitInterval):
    skewPath B A M h d u=
      A u*(h u*(B u*A u*M u)*(d u).adjoint-d u*(B u*A u*M u)*(h u).adjoint)*(A u).adjoint:=rfl

omit [DecidableEq ι] in
set_option maxHeartbeats 750000 in
/-- The angular score word evaluated at a literal two-leg prefix has
exactly the original Gaussian columns. Its skew terms use the two
original oriented integrals, with the original tangent slope of each
leg. The external center is only a readout, not a Gaussian variable. -/
theorem padded_prefix (r:ℝ) (N:D→L[ℝ]X) (e:E→L[ℝ]X)
    (A Bp V:Path) (B:BPath)
    (J:UnitInterval→D→L[ℝ]D) (H:UnitInterval→E→L[ℝ]E)
    (h:UnitInterval→E→L[ℝ]D) (d₀ d₁:E→L[ℝ]D)
    (he:e.adjoint.comp e=ContinuousLinearMap.id ℝ E)
    (hN:N.adjoint.comp N=ContinuousLinearMap.id ℝ D)
    (hA:∀u,(A u).comp N=N.comp (J u))
    (hB:∀u,Bp u=e.comp (B u))
    (hH:∀u,(B u).comp ((A u).comp e)=r • H u)
    (hV:∀u,V u=(N.comp (h u)).comp e.adjoint)
    (hInt₀:IntervalIntegrable (fun s:ℝ=>let u:=projIcc 0 1 zero_le_one s;skewBank (J u) (H u) (h u) d₀) volume 0 (1/2))
    (hInt₁:IntervalIntegrable (fun s:ℝ=>let u:=projIcc 0 1 zero_le_one s;skewBank (J u) (H u) (h u) d₁) volume (1/2) 1)
    (b:Bool) (u:UnitInterval):
    let s:=prefixPoint b u
    let v:ℝ:=s
    let K(d:E→L[ℝ]D)(q:ℝ):D→L[ℝ]D:=
      let w:=projIcc 0 1 zero_le_one q
      skewBank (J w) (H w) (h w) d
    let M:=constPath (e.comp e.adjoint)
    let D₀:=constPath ((N.comp d₀).comp e.adjoint)
    let D₁:=constPath ((N.comp d₁).comp e.adjoint)
    let F:=paddedCoefficient r (onLegs Bp) (onLegs A) (onLegs M) (onLegs V) (D₀,D₁)
    (e.adjoint.comp (readLegOp b u F)).comp N=
      (B s).comp ((((A s).comp e).comp ((h s).adjoint.comp (J s).adjoint))+
        r^2 • N.comp ((∫q in (0:ℝ)..min v (1/2),K d₀ q)+
          ∫q in min v (1/2)..v,K d₁ q)):=by
  intro s v K M D₀ D₁ F
  let S₀:=skewPath Bp A M V D₀
  let S₁:=skewPath Bp A M V D₁
  have hSkew(d:E→L[ℝ]D)(w:UnitInterval):
      ((skewPath Bp A M V (constPath ((N.comp d).comp e.adjoint))) w).comp N=
        r • N.comp (skewBank (J w) (H w) (h w) d):=by
    rw [skewAt,hB,hV]
    change ((A w)*(((N.comp (h w)).comp e.adjoint)*((e.comp (B w))*(A w)*(e.comp e.adjoint))*
      ((N.comp d).comp e.adjoint).adjoint-((N.comp d).comp e.adjoint)*((e.comp (B w))*(A w)*(e.comp e.adjoint))*
      ((N.comp (h w)).comp e.adjoint).adjoint)*(A w).adjoint).comp N=_
    rw [skew_difference N e (A w) (B w) (h w) d he]
    exact skew_read N e (J w) (A w) (B w) (H w) (h w) d r (hA w) hN (hH w)
  have hFirst(q:ℝ)(_hq:q∈Icc (0:ℝ) (1/2)):
      (extend S₀ q).comp N=r • N.comp (K d₀ q):=
    hSkew d₀ (projIcc 0 1 zero_le_one q)
  have hSecond(q:ℝ)(_hq:q∈Icc (1/2:ℝ) 1):
      (extend S₁ q).comp N=r • N.comp (K d₁ q):=
    hSkew d₁ (projIcc 0 1 zero_le_one q)
  have hS:(onLegs A)*((onLegs V)*((onLegs Bp)*(onLegs A)*(onLegs M))*adjointTape (D₀,D₁)-
      (D₀,D₁)*((onLegs Bp)*(onLegs A)*(onLegs M))*adjointTape (onLegs V))*adjointTape (onLegs A)=
      spliceLegs S₀ S₁:=by
    apply Prod.ext
    · ext1 w; rfl
    · ext1 w; rfl
  have hGate:readLegOp b u ((onLegs A)*(onLegs M)*adjointTape (onLegs V)*adjointTape (onLegs A))=
      ((A s).comp e).comp ((N.comp (h s)).adjoint.comp (A s).adjoint):=by
    cases b <;>
      change (A s)*(e.comp e.adjoint)*(V s).adjoint*(A s).adjoint=_
    all_goals rw [hV]; exact center_word N e (A s) (h s) he
  have hF:readLegOp b u F=(Bp s)*
      (((A s).comp e).comp ((N.comp (h s)).adjoint.comp (A s).adjoint)+
        readLegOp b u (prefixTape r (spliceLegs S₀ S₁))):=by
    dsimp only [F,paddedCoefficient]
    rw [hS]
    cases b
    · exact congrArg (fun Q:O=>Bp s*(Q+(prefixTape r (spliceLegs S₀ S₁)).1 u)) hGate
    · exact congrArg (fun Q:O=>Bp s*(Q+(prefixTape r (spliceLegs S₀ S₁)).2 u)) hGate
  rw [hF,hB]
  change (e.adjoint.comp (e.comp ((B s).comp _))).comp N=_
  rw [←ContinuousLinearMap.comp_assoc e.adjoint e,he,ContinuousLinearMap.id_comp]
  have h:=prefix_columns r N e (J s) (A s) (B s) (h s) S₀ S₁ (K d₀) (K d₁)
    (hA s) hN hFirst hSecond hInt₀ hInt₁ b u
  cases b <;> exact h
end
end ColdStartV13.SignedAngularPaddedPrefixTransport
#print axioms ColdStartV13.SignedAngularPaddedPrefixTransport.padded_prefix
end

