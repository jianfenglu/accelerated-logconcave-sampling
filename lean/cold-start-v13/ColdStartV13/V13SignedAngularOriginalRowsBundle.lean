import ColdStartV13.V13SignedAngularActualColumnsBundle

section
open ColdStartV13.ImplicitRowKernelBlocks
open Set Finset MeasureTheory
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowBlockLift ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.SignedAngularChart
open ColdStartV13.SignedAngularCenterColumn ColdStartV13.SignedAngularPackedObservation
open ColdStartV13.SignedAngularPackedBridge ColdStartV13.SignedAngularPairBochner
open ColdStartV13.SignedAngularFlatNoise ColdStartV13.SignedAngularForceBridge
open ColdStartV13.SignedAngularActualDomain ColdStartV13.SignedAngularActualInverseUnit
open ColdStartV13.SignedAngularSmoothTapeRing ColdStartV13.SignedAngularLocalizedAtoms
open ColdStartV13.SignedAngularPhysicalAtoms ColdStartV13.SignedAngularTrueOperators
open ColdStartV13.SignedAngularActualTerms ColdStartV13.SignedAngularAtomReadouts
open ColdStartV13.SignedAngularAtomTape ColdStartV13.SignedAngularGainAtoms
open ColdStartV13.SignedAngularGainGeometryRead ColdStartV13.SignedAngularFixedLeaves
open ColdStartV13.SignedAngularForwardTape ColdStartV13.SignedAngularContiguousDonors
open ColdStartV13.SignedAngularLiteralCoefficient ColdStartV13.SignedAngularActualColumnIdentity
open ColdStartV13.SignedAngularPaddedPrefixTransport ColdStartV13.SignedAngularActualForceJoin
open ColdStartV13.SignedAngularTwoLeg ColdStartV13.SignedAngularLegView
open ColdStartV13.SignedAngularBUpdateTape ColdStartV13.SignedAngularPhysicalGradTape
open ColdStartV13.SignedAngularTapeRealReadout ColdStartV13.SignedAngularActiveCommutator
open ColdStartV13.VisitGaussianFixedCenter
open ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularSkewRule
namespace ColdStartV13.SignedAngularOriginalRows
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "N"=>Bool×ι
local notation "W"=>V N
local notation "K"=>Option Bool×ι
local notation "X"=>V K
local notation "Op"=>X→L[ℝ]X
local notation "Path"=>C(UnitInterval,Op)
local notation "P"=>Path×Path
local notation "QPath"=>C(UnitInterval,E)


theorem direct_prefix_unit {U:E→ℝ} {κ a r t ψ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hsmall:a*3≤1/8)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (m:E) (hmode:∀x,U m≤U x)
    (Y Q:ℝ×X→QPath)
    (hPhys:∀p∈region t ψ,
      Y p=affine r t (signedAngle ψ p.1) p.2+orderedOp r t (signedAngle ψ p.1) (Q p) ∧
      ∀u,Q p u=posteriorForce (scaledPotential U a) (width r t (signedAngle ψ p.1) u) (Y p u))
    (s:ℝ) (hs:∀w:X,(s,w)∈region t ψ) (p:X) (u:UnitInterval):
    (packedDifferential r t ψ Q (s,p) u).IsInvertible:=
  (packed_physical_unit hk ha hr hr1 hsmall hU hsc hLip m hmode (hs p)
    (fun w=>Y (s,w)) (fun w=>Q (s,w)) (fun w=>(hPhys _ (hs w)).1)
    (fun w=>(hPhys _ (hs w)).2) u p).1

theorem chart_units {U:E→ℝ} {κ a r t ψ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hsmall:a*3≤1/8)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (m:E) (hmode:∀x,U m≤U x)
    (Y Q:ℝ×X→QPath) (hQ:ContDiffOn ℝ ∞ Q (region t ψ))
    (hPhys:∀p∈region t ψ,
      Y p=affine r t (signedAngle ψ p.1) p.2+orderedOp r t (signedAngle ψ p.1) (Q p) ∧
      ∀u,Q p u=posteriorForce (scaledPotential U a) (width r t (signedAngle ψ p.1) u) (Y p u)):
    let hS:=region_open (ι:=ι) t ψ
    ∀p,IsUnit (actualA r (gainField hS t ψ) (actualBField hS Q hQ) p):=by
  intro hS p
  let S:=region (ι:=ι) t ψ
  let B:=actualBField hS Q hQ
  let gain:=gainField hS t ψ
  by_cases hp:p∈S
  · have hQp:ContDiffAt ℝ 1 Q p:=(hQ.contDiffAt (hS.mem_nhds hp)).of_le (by simp)
    have hA:actualA r gain B p=directTape r t ψ Q p:=by
      rw [physical_forward r t ψ Q p hQp]
      have hb:B p=rawForce Q p:=ite_eq_left hp
      have hg:gain p=gainTape (ι:=ι) t ψ p.1:=ite_eq_left hp
      change (1:P)-prefixTape r (gain p*B p)=_
      rw [hb,hg]
    rw [hA]
    exact direct_tape_unit r t ψ Q p hQp
      (direct_prefix_unit hk ha hr hr1 hsmall hU hsc hLip m hmode Y Q hPhys p.1 (fun _=>hp) p.2)
  · have hA:actualA r gain B p=1:=by
      have hb:B p=(0:P):=ite_eq_right hp
      change (1:P)-prefixTape r (gain p*B p)=1
      let I:P→L[ℝ]P:=prefixTape r
      have hMul {A:Type} [NormedRing A] (w:A):w*0=0:=mul_zero w
      have hSub {A:Type} [NormedRing A] (w:A):w-0=w:=sub_zero w
      have hZ:I (0:P)=0:=I.map_zero
      change (1:P)-I (gain p*B p)=1
      rw [hb,hMul (gain p),hZ,hSub (1:P)]
    rw [hA]
    exact isUnit_one

set_option maxRecDepth 2500 in
set_option maxHeartbeats 1700000 in
theorem original_prefix_row {U:E→ℝ} {κ a r t ψ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (m:E) (hmode:∀x,U m≤U x)
    (Y Q:ℝ×X→QPath) (hQ:ContDiffOn ℝ ∞ Q (region t ψ))
    (hPhys:∀p∈region t ψ,
      Y p=affine r t (signedAngle ψ p.1) p.2+orderedOp r t (signedAngle ψ p.1) (Q p) ∧
      ∀u,Q p u=posteriorForce (scaledPotential U a) (width r t (signedAngle ψ p.1) u) (Y p u))
    (ρ:ℝ) (hρ:0<ρ)
    (hI:let hS:=region_open (ι:=ι) t ψ
      ∀p,IsUnit (actualA r (gainField hS t ψ) (actualBField hS Q hQ) p))
    (s:ℝ)(b:Bool)(u:UnitInterval)(hs:∀p:X,(s,p)∈region t ψ)(x:E)(w:W)(i:K):
    let S:=region (ι:=ι) t ψ
    let hS:=region_open (ι:=ι) t ψ
    let a₀:=operatorAtoms hS r (actualBField hS Q hQ) (gainField hS t ψ)
      (timeConstant (R:=P) (S:=S) (normalizedTangentTape (ι:=ι) ψ ρ)) hI
    let C:=value a₀ (liftedCLM (R:=P) S (prefixTape r)) (G hS ρ) (realAdjGrad hS ρ)
    deriv (fun ξ=>qRead Q b u (ξ,pull x w) i) s=
      ρ^2*divergence (fun j v=>viewAt s C b u i (twoCoordinates j) (pull x v)) w:=by
  intro S hS a₀ C
  let e:=Equiv.boolProdEquivSum ι
  let Q₀:=fun p:ℝ×(E×(E×E))=>Q (p.1,packL p.2)
  let Y₀:=fun p:ℝ×(E×(E×E))=>Y (p.1,packL p.2)
  let C₀:=fun v:X=>readLegOp b u (C (s,v))
  let T₀:=fun p:ℝ×(E×(E×E))=>(p.1,packL p.2)
  let PL:(E×(E×E))→L[ℝ]X:=packL
  have hPL:ContDiff ℝ ∞ (fun p:ℝ×(E×(E×E))=>PL p.2):=
    PL.contDiff.comp contDiff_snd
  have hT₀:ContDiff ℝ ∞ T₀:=contDiff_fst.prodMk hPL
  have hCF:ContDiff ℝ ∞ C₀:=by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    have hMap:ContDiffAt ℝ ∞ (fun w:X=>(s,w)) p:=
      contDiffAt_const.prodMk contDiffAt_id
    have hCS:ContDiffAt ℝ ∞ (fun q:ℝ×X=>C.val q) (s,p):=
      smoothAt hS C (hs p)
    have H:ContDiffAt ℝ ∞ (fun w:X=>C (s,w)) p:=hCS.comp p hMap
    let L:Path→L[ℝ]Op:=ContinuousMap.evalCLM ℝ u
    cases b
    · change ContDiffAt ℝ ∞ (fun w:X=>L ((C (s,w)).1)) p
      exact L.contDiff.contDiffAt.comp p (contDiffAt_fst.comp p H)
    · change ContDiffAt ℝ ∞ (fun w:X=>L ((C (s,w)).2)) p
      exact L.contDiff.contDiffAt.comp p (contDiffAt_snd.comp p H)
  have hC₀(p:X)(j:Bool)(l:ι)(v:X):C₀ p v (some j,l)=0:=by
    have H:=literal_raw_value hS r t ψ ρ Q hQ hI (s,p) (hs p)
    change C (s,p)=ColdStartV13.SignedAngularRawColumnIdentity.rawCoefficient r t ψ ρ Q (s,p) at H
    change (readLegOp b u (C (s,p))) v (some j,l)=0
    rw [H]
    exact ColdStartV13.SignedAngularRawColumnIdentity.raw_coefficient_center_only r t ψ ρ Q (s,p)
      (((hQ.contDiffAt (hS.mem_nhds (hs p))).differentiableAt (by simp))) b u v j l
  have HF:=force_prefix hk ha hr hr1 hU hsc hLip m hmode Y₀ Q₀
    (fun p hp=>by
      have hp' : T₀ p∈S:=hp
      have Hq:ContDiffAt ℝ 2 Q (T₀ p):=(hQ.contDiffAt (hS.mem_nhds hp')).of_le (by simp)
      exact Hq.comp p ((hT₀.of_le (by simp)).contDiffAt))
    (fun ξ hξ q=>(hPhys (ξ,packL q) hξ).1)
    (fun ξ hξ q=>(hPhys (ξ,packL q) hξ).2)
    s ρ (hs (pull x w)) x w (legPoint b u) C₀ hCF hC₀
    (fun v=>by
      have h:=actual_columns hk ha hr hr1 hU hsc hLip m hmode s ρ hρ.ne' (hs (pull x v))
        Y Q (fun q=>(hPhys _ (hs q)).1) (fun q=>(hPhys _ (hs q)).2)
        hS hs hQ hI x (relabel e v) b u
      have he:packL (x,split ι (relabel e v))=pull x v:=point_packing x v
      change manuscriptColumn U a r t ψ Q₀ s x (legPoint b u:ℝ) (relabel e v)=
        ρ^2 • ((projectBlock (none:Option Bool)).comp
          ((readLegOp b u (C (s,packL (x,split ι (relabel e v))))).comp originalNoisePad)) at h
      rw [he] at h
      exact h) i
  have he (j:N) (v:W):
      C₀ (pull x v) (basisDir (twoCoordinates j)) i=
        viewAt s C b u i (twoCoordinates j) (pull x v):=by
    cases b <;> rfl
  simp_rw [he] at HF
  simpa only [qRead,Q₀,point_packing,SignedAngularSkewRule.noiseDiv,GaussianSobolev.divergence]
    using HF
end
end ColdStartV13.SignedAngularOriginalRows
#print axioms ColdStartV13.SignedAngularOriginalRows.direct_prefix_unit
#print axioms ColdStartV13.SignedAngularOriginalRows.chart_units
#print axioms ColdStartV13.SignedAngularOriginalRows.original_prefix_row
end
