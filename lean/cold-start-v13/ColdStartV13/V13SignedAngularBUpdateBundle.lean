import ColdStartV13.V13SignedAngularFieldOperatorBundle
import ColdStartV13.V13SignedAngularFieldOutsideBundle
import ColdStartV13.V13SignedAngularPhysicalAtomsBundle

section
-- Module fragment b_update_tape
open Set Filter Finset
open scoped ContDiff Topology
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.SignedAngularSmoothTapeRing ColdStartV13.SignedAngularActualTerms
open ColdStartV13.SignedAngularPhysicalGradTape ColdStartV13.SignedAngularPhysicalGradRead
open ColdStartV13.SignedAngularTapeRealReadout ColdStartV13.SignedAngularIterateRead
open ColdStartV13.SignedAngularForwardTape ColdStartV13.SignedAngularAtomTape
open ColdStartV13.SignedAngularLocalizedAtoms ColdStartV13.SignedAngularLegView
open ColdStartV13.SignedAngularFullCoefficientUpdate ColdStartV13.SignedAngularActiveCommutator
open ColdStartV13.SignedAngularExactTape ColdStartV13.SignedAngularGradTape
open ColdStartV13.SignedAngularInverseField
open ColdStartV13.SignedAngularSkewReinsert (one_vector)
open ColdStartV13.ClockMatrixInverse ColdStartV13.VisitGaussianFixedCenter
open ColdStartV13.SignedAngularOutsideScore
namespace ColdStartV13.SignedAngularBUpdateTape
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "K"=>Option Bool×ι
local notation "X"=>V K
local notation "W"=>V (Bool×ι)
local notation "N"=>Bool×ι
local notation "Op"=>X→L[ℝ]X
local notation "Path"=>C(UnitInterval,Op)
local notation "P"=>Path×Path
local notation "QPath"=>C(UnitInterval,E)

def legPoint (b:Bool) (u:UnitInterval):UnitInterval:=if b then secondLeg u else firstLeg u

def qRead (Q:ℝ×X→QPath) (b:Bool) (u:UnitInterval) (p:ℝ×X):X:=
  includeBlock none (Q p (legPoint b u))

omit [DecidableEq ι] in
theorem qread_smooth (Q:ℝ×X→QPath) (b:Bool) (u:UnitInterval) (p:ℝ×X)
    (n:WithTop ENat) (hQ:ContDiffAt ℝ n Q p):ContDiffAt ℝ n (qRead Q b u) p:=by
  let L:QPath→L[ℝ]X:=(includeBlock (none:Option Bool)).comp (ContinuousMap.evalCLM ℝ (legPoint b u))
  exact L.contDiff.contDiffAt.comp p hQ

theorem physical_b_read {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (hS:IsOpen chartDomain) (Q:ℝ×X→QPath) (hQ:ContDiffOn ℝ ∞ Q chartDomain)
    (b:Bool) (u:UnitInterval) (i j:K) (p:ℝ×X) (hp:p∈chartDomain):
    entryA b u i j ((localized hS (rawForce Q) (raw_force_smooth hS Q hQ):(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)) p)=
      partialD j (fun w=>qRead Q b u (p.1,w) i) p.2:=by
  let L:QPath→L[ℝ]X:=(includeBlock (none:Option Bool)).comp (ContinuousMap.evalCLM ℝ (legPoint b u))
  let F₀:X→QPath:=fun w=>Q (p.1,w)
  have hD:HasFDerivAt Q (fderiv ℝ Q p) p:=
    ((hQ.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hF:HasFDerivAt F₀ ((fderiv ℝ Q p).comp (ContinuousLinearMap.inr ℝ ℝ X)) p.2:=
    hD.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
  have hproj: fderiv ℝ (fun w=>qRead Q b u (p.1,w) i) p.2=
      (EuclideanSpace.proj i).comp (L.comp (fderiv ℝ F₀ p.2)):=by
    rw [hF.fderiv]
    exact ((EuclideanSpace.proj i).hasFDerivAt.comp p.2 (L.hasFDerivAt.comp p.2 hF)).fderiv
  unfold partialD
  rw [hproj]
  change entryA b u i j (zeroOutside chartDomain (rawForce Q) p)=L (fderiv ℝ F₀ p.2 (basisDir j)) i
  simp only [zeroOutside,ite_eq_left hp]
  have H:=physical_raw_apply Q p hD.differentiableAt (basisDir j)
  cases b
  · exact congrArg (fun w:X=>w i) (H.1 u)
  · exact congrArg (fun w:X=>w i) (H.2 u)

theorem operator_ext_entries (A B:Op) (H:∀i j,A (basisDir j) i=B (basisDir j) i):A=B:=by
  have h(j:K):A (basisDir j)=B (basisDir j):=by
    apply PiLp.ext
    exact fun i=>H i j
  apply ContinuousLinearMap.ext
  intro z
  rw [←one_vector z,map_sum,map_sum]
  simp [h]

/-- Attach the ∇δ update to the literal canonical path atom. The
hypothesis is the genuine order-one coefficient equality on the original
two Gaussian blocks, which the physical BC theorem supplies, not a
derivative or a Sobolev norm assumption. -/
theorem physical_B_update {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (hS:IsOpen chartDomain) (Q:ℝ×X→QPath) (hQ:ContDiffOn ℝ ∞ Q chartDomain)
    (hSlice:∀p∈chartDomain,∀w:X,(p.1,w)∈chartDomain)
    (ρ:ℝ) (U:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain))
    (H:∀z b u, (∀p:X,(z,p)∈chartDomain)→∀ (x:E) (w:W) (i:K),
      deriv (fun s=>qRead Q b u (s,pull x w) i) z=
      ρ^2*divergence (fun k v=>viewAt z U b u i (twoCoordinates k) (pull x v)) w):
    D (R:=P) hS ((1:ℝ),(0:X)) (localized hS (rawForce Q) (raw_force_smooth hS Q hQ))=(G (ι:=ι) (chartDomain:=chartDomain)) hS ρ U:=by
  let B:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain):=localized hS (rawForce Q) (raw_force_smooth hS Q hQ)
  apply Subtype.ext
  funext p
  by_cases hp:p∈chartDomain
  · have hAll:=hSlice p hp
    have hAt(b:Bool)(u:UnitInterval)(i j:K):
        entryA b u i j ((D (R:=P) hS ((1:ℝ),(0:X)) B:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)) p)=entryA b u i j (((G (ι:=ι) (chartDomain:=chartDomain)) hS ρ U:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)) p):=by
      let A:=viewAt p.1 U b u
      have hSmooth:∀m n:K,ContDiff ℝ ∞ (A m n):=by
        intro m n
        have hh:(fun w:X=>entryA b u m n (U (p.1,w)))=A m n:=
          funext fun w=>readEntry b u p.1 U m n w
        rw [←hh]
        apply contDiff_iff_contDiffAt.mpr
        intro w
        exact (entryA b u m n).contDiff.contDiffAt.comp w
          ((smoothAt hS U (hAll w)).comp w (contDiffAt_const.prodMk contDiffAt_id))
      have hQc(w:X):ContDiffAt ℝ 2 (qRead Q b u) (p.1,w):=
        qread_smooth Q b u (p.1,w) 2 ((hQ.contDiffAt (hS.mem_nhds (hAll w))).of_le (by simp))
      have hD:=update_full_B ρ (qRead Q b u) p.1 A hSmooth hQc (H p.1 b u hAll) p.2 i j
      have hRead:=iterated_read hS (entryA b u i j) B 1 p.1 p.2 hp
      have hEvt:(fun t=>entryA b u i j (B (t,p.2)))=ᶠ[𝓝 p.1]
          (fun t=>partialD j (fun w=>qRead Q b u (t,w) i) p.2):=by
        have hcp:ContinuousAt (fun t:ℝ=>(t,p.2)) p.1:=continuousAt_id.prodMk continuousAt_const
        exact (hcp.eventually (hS.mem_nhds hp)).mono (fun t ht=>physical_b_read hS Q hQ b u i j (t,p.2) ht)
      rw [iteratedDeriv_one,hEvt.deriv_eq,hD] at hRead
      have hG:entryA b u i j (((G (ι:=ι) (chartDomain:=chartDomain)) hS ρ U) p)=actualGradDiv ρ A i j p.2:=
        (readEntry b u p.1 ((G (ι:=ι) (chartDomain:=chartDomain)) hS ρ U) i j p.2).trans
          (congrArg (fun M:Mat K=>M i j p.2) (read_graded_div hS ρ p.1 hAll U b u))
      exact hRead.trans hG.symm
    apply Prod.ext
    · ext1 u; apply operator_ext_entries; exact fun i j=>hAt false u i j
    · ext1 u; apply operator_ext_entries; exact fun i j=>hAt true u i j
  · have hL:(D (R:=P) hS ((1:ℝ),(0:X)) B).val p=(0:P):=
      deriv_outside (R:=P) hS ((1:ℝ),(0:X)) B p hp
    have hR:(G (ι:=ι) (chartDomain:=chartDomain) hS ρ U).val p=(0:P):=by
      unfold G
      exact grad_outside (R:=P) hS p hp (scale (ι:=ι) (chartDomain:=chartDomain) ρ)
        (fun i:N=>((0:ℝ),basisDir (twoCoordinates i))) (fun j:K=>((0:ℝ),basisDir j))
        (score (ι:=ι) (chartDomain:=chartDomain)) (Rcol (ι:=ι) (chartDomain:=chartDomain)) U
    exact hL.trans hR.symm

end
end ColdStartV13.SignedAngularBUpdateTape
#print axioms ColdStartV13.SignedAngularBUpdateTape.physical_B_update

end


