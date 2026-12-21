import ColdStartV13.V13SignedAngularFieldOperatorBundle
import ColdStartV13.V13SignedAngularShapePrefixBundle
import ColdStartV13.V13SignedAngularGeometryCoreBundle
import ColdStartV13.V13SignedAngularQuantitativeTerminalBundle
import ColdStartV13.V13SignedAngularQualifierBundle
import ColdStartV13.V13SignedAngularGeometryBridgeBundle
import ColdStartV13.V13SignedAngularProductBundle

section
-- Module fragment terminal_handoff
open Set Finset MeasureTheory
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.SignedAngularMixedPartial
open ColdStartV13.SignedAngularSmoothTapeRing ColdStartV13.SignedAngularActualTerms
open ColdStartV13.SignedAngularGeometryRules ColdStartV13.SignedAngularExactTape
open ColdStartV13.SignedAngularPhysicalGradTape ColdStartV13.SignedAngularTrueOperators
open ColdStartV13.SignedAngularTapeRealReadout ColdStartV13.SignedAngularIterateRead
open ColdStartV13.SignedAngularPhysicalExpressionGrade ColdStartV13.SignedAngularTermTerminal
open ColdStartV13.SignedAngularTerminalGrade ColdStartV13.SignedAngularTerminalComplete
open ColdStartV13.SignedAngularNumericGrade ColdStartV13.SignedAngularRmsPrice
open ColdStartV13.SignedAngularDerivativeTree ColdStartV13.SignedAngularTreePrice
open ColdStartV13.SignedAngularUniformMat ColdStartV13.SignedAngularTwoLegGrade
open ColdStartV13.SignedAngularLeafGrade ColdStartV13.SignedAngularGradeProduct
open ColdStartV13.ClockAllSlotMatrixProduct ColdStartV13.VisitGaussianCarriedOperator
open ColdStartV13.SignedAngularActiveCommutator ColdStartV13.VisitGaussianFixedCenter
open ColdStartV13.SignedAngularTwoLeg ColdStartV13.VisitGaussianAdmissible
open ColdStartV13.ImplicitRowVolterra ColdStartV13.SignedAngularSkewRule
open ColdStartV13.SignedAngularBranching (Atom)
namespace ColdStartV13.SignedAngularTerminalHandoff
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

def endpointRead {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (U:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)) (x:E) (j:ι) (i:N) (p:ℝ×W):ℝ:=
  entryA true fullEnd (centerOutput j) (twoCoordinates i) (U (p.1,pull x p.2))

omit [DecidableEq ι] in
theorem endpoint_read_opens (chartDomain:Set (ℝ×X)) (hS:IsOpen chartDomain) (x:E):
    IsOpen ((fun p:ℝ×W=>(p.1,pull x p.2)) ⁻¹' chartDomain):=by
  apply hS.preimage
  exact continuous_fst.prodMk (((twoBlocks:W→L[ℝ]X).continuous.comp continuous_snd).const_add _)

theorem endpoint_coeff_smooth {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (hS:IsOpen chartDomain) (x:E) (U:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)) (j:ι) (i:N)
    (p:ℝ×W) (hp:(p.1,pull x p.2)∈chartDomain):
    ContDiffAt ℝ ∞ (endpointRead U x j i) p:=by
  let P₀:=fun q:ℝ×W=>(q.1,pull x q.2)
  let M:=entryA true fullEnd (centerOutput j) (twoCoordinates i)
  have hc:ContDiff ℝ ∞ P₀:=by
    change ContDiff ℝ ∞ (fun q:ℝ×W => (q.1, _ + (twoBlocks:W→L[ℝ]X) q.2))
    exact contDiff_fst.prodMk
      (contDiff_const.add ((twoBlocks:W→L[ℝ]X).contDiff.comp contDiff_snd))
  have hf:ContDiffAt ℝ ∞ (⇑M ∘ ⇑U) (P₀ p):=
    M.contDiff.contDiffAt.comp (P₀ p) (smoothAt hS U hp)
  change ContDiffAt ℝ ∞ ((⇑M ∘ ⇑U) ∘ P₀) p
  exact hf.comp p hc.contDiffAt

omit [DecidableEq ι] in
theorem prefix_commutes {chartDomain : Set (ℝ×X)} (hS:IsOpen chartDomain) (r:ℝ)
    (U:ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain):
    D (R:=P) hS ((1:ℝ),(0:X)) (liftedCLM (R:=P) chartDomain (prefixTape r) U)=
    liftedCLM (R:=P) chartDomain (prefixTape r) (D (R:=P) hS ((1:ℝ),(0:X)) U):=by
  rw [D_CLM]

set_option maxHeartbeats 600000 in
/-- Exact terminal consumer of the canonical physical signed rules.
All angular Taylor ingredients are actual matrix terms. The only
remaining inputs at the caller are the exact stationary geometry
identities and the original spatial leaf banks. -/
theorem terminal_rms {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (hS:IsOpen chartDomain) (r ρ z:ℝ) (hr:0≤r) (hr1:r≤1) (hρ:ρ^2≤1)
    (x:E) (hz:∀p:X,(z,p)∈chartDomain)
    (L k:ℕ) (hkl:k<L)
    (a:Atom→(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)) (A AT:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain))
    (geometry:Geometry a (liftedCLM (R:=P) chartDomain (prefixTape r)) (G hS ρ) (realAdjGrad hS ρ) (D (R:=P) hS ((1:ℝ),(0:X))) A AT)
    (base:Atom→ℝ)
    (hBase:∀b,0<base b ∧ base b≤bound L)
    (hAtom:∀b,Vertex (real_readout hS z hz r ρ) (weight L) L x (a b) 0 (base b))
    (force:ℝ×W→E)
    (hForce:∀(q:ℝ×W),(q.1,pull x q.2)∈chartDomain→∀j:ι,
      deriv (fun t=>force (t,q.2) j) q.1=
        ρ^2*noiseDiv univ (fun i w=>endpointRead
          (value a (liftedCLM (R:=P) chartDomain (prefixTape r)) (G hS ρ) (realAdjGrad hS ρ)) x j i (q.1,w)) q.2)
    (hD:∀w,ContDiffAt ℝ (k+1:ℕ) (fun t=>force (t,w)) z):
    let Q:=fun w=>iteratedDeriv (k+1) (fun t=>force (t,w)) z
    MemLp Q 2 (gaussian N) ∧ (∫w,‖Q w‖^2 ∂gaussian N)≤
      (Real.sqrt (Fintype.card ι:ℝ)*bound L^(33*L))^2:=by
  intro Q
  let I:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)→+(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain):=liftedCLM (R:=P) chartDomain (prefixTape r)
  let G₀:=(G (ι:=ι) (chartDomain:=chartDomain)) hS ρ
  let H₀:=(realAdjGrad (ι:=ι) (chartDomain:=chartDomain)) hS ρ
  let U:=value a I G₀ H₀
  let b:=weight L
  let C:=bound L
  let p:ℝ:=((2*L:ℕ):ℝ)+1
  let d:=22*(L:ℝ)*b^2
  let f:=eval a I G₀ H₀
  let F₀:=fun U₀:T=>viewAt z (f U₀) true fullEnd
  have hL:0<L:=by omega
  have H:=grade_compatible L
  have hb:1≤b:=H.1
  have hb':0<b:=zero_lt_one.trans_le hb
  have hbp:p≤b:=by
    have hI:((2*L:ℕ):ℝ)+1≤ inverseBase L:=by
      unfold inverseBase
      have hQ:1≤(1+4*SignedAngularNumericGrade.b L):=by
        linarith only [show 0≤4*SignedAngularNumericGrade.b L by unfold SignedAngularNumericGrade.b;positivity]
      have hA:1≤2*SignedAngularNumericGrade.b L:=by
        unfold SignedAngularNumericGrade.b
        linarith only [Nat.cast_nonneg (α:=ℝ) L]
      calc _≤(2*SignedAngularNumericGrade.b L)*((2*L:ℕ)+1):=le_mul_of_one_le_left (by positivity) hA
           _≤_:=le_mul_of_one_le_right (by positivity) hQ
    exact hI.trans H.2.2.1
  have Hp:0<p ∧ p≤C:=⟨by dsimp [p];positivity,hbp.trans H.2.2.2.2.2.1⟩
  have Hd:0<d ∧ d≤C:=⟨by dsimp [d];positivity,H.2.2.2.2.2.2.1⟩
  have hkCast:((4*(18+32*k):ℕ):ℝ)≤((4*(18+32*L):ℕ):ℝ):=by
    exact_mod_cast (show 4*(18+32*k)≤4*(18+32*L) by omega)
  have Hk:((4*(18+32*k):ℕ):ℝ)≤C:=hkCast.trans H.2.2.2.2.2.2.2
  have AtomPrice(T₀:T):Vertex (real_readout hS z hz r ρ) b L x (f T₀)
      (divergenceCount (erase T₀)) (price base p 2 d (erase T₀)):=
    physical_expression hρ hb hr hr1 L hL (by dsimp [p] at hbp;linarith) x a base
      (fun a=>(hBase a).1) I G₀ H₀ (real_readout hS z hz r ρ) hAtom T₀
  have hQual(T₀:T):GoodJets (F₀ T₀) ρ x:=by
    have HG:UMat (clipped (viewAt z (f T₀)) true):=(AtomPrice T₀).qual true
    simpa [F₀,clipped] using HG.goodJets ρ x (fullEnd:ℝ)
  have hCost:=terminal_terms hb' hkl F₀ base p 2 d H.2.2.2.2.1 hBase Hp
    ⟨by norm_num,by linarith only [H.2.2.2.2.1]⟩ Hd Hk
    (fun T₀ _=>(AtomPrice T₀).grade true fullEnd) (fun T₀ _=>hQual T₀)
  let TDer:=(D (R:=P) hS ((1:ℝ),(0:X)))
  have hProd (u v:ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain):
      TDer (u*v)=TDer u*v+u*TDer v:=by
    change D (R:=P) hS ((1:ℝ),(0:X)) (u*v)=_
    exact D_leibniz (R:=P) hS ((1:ℝ),(0:X)) u v
  have hPrefix (q:ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain):
      TDer (I q)=I (TDer q):=prefix_commutes hS r q
  have hGrad (q:ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain):
      TDer (G₀ q)=G₀ (TDer q):=commute_grad hS ρ q
  have hAdj (q:ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain):
      TDer (H₀ q)=H₀ (TDer q):=commute_adj_grad hS ρ q
  have HT:(iterate TDer k U:ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)=
      (((iterated diffAtom source k).map f).sum:ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain):=
    actual_signed_geometry (R:=ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain)
      a I G₀ H₀ TDer A AT geometry hProd hPrefix hGrad hAdj k
  have hEq (j:ι)(i:N)(w:W):
      zj k (endpointRead U x j i) (z,w)=
        ((iterated diffAtom source k).map (fun T₀=>forceRows x (F₀ T₀) j i w)).sum:=by
    let M:P→L[ℝ]ℝ:=entryA true fullEnd (centerOutput j) (twoCoordinates i)
    let ev:ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain→+ℝ:=
      entryEval (chartDomain:=chartDomain) true fullEnd z (pull x w)
        (centerOutput j) (twoCoordinates i)
    have readEq:zj k (endpointRead U x j i) (z,w)=ev (iterate TDer k U):=by
      have hsmooth:ContDiffAt ℝ (k:ℕ∞ω) (endpointRead U x j i) (z,w):=
        (endpoint_coeff_smooth hS x U j i (z,w) (hz _)).of_le (by simp)
      rw [←zj_slice k hsmooth]
      change iteratedDeriv k (fun t=>M (U (t,pull x w))) z=
        M ((iterate TDer k U:ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain) (z,pull x w))
      exact (iterated_read (R:=P) hS M U k z (pull x w) (hz _)).symm
    refine readEq.trans ((congrArg (fun V=>ev V) HT).trans ?_)
    rw [map_list_sum,List.map_map]
    rfl
  let S₀:=(fun q:ℝ×W=>(q.1,pull x q.2)) ⁻¹' chartDomain
  have hGood(j:ι)(i:N):Good (fun w=>zj k (endpointRead U x j i) (z,w)):=by
    simp_rw [hEq]
    let l:=iterated diffAtom source k
    have hg(T₀:T):Good (forceRows x (F₀ T₀) j i):=by
      let v:Slots (Fin 0)→K
        | .inl (.inl w)=>Fin.elim0 w
        | .inl (.inr _)=>centerOutput j
        | .inr _=>twoCoordinates i
      exact hQual T₀ 0 v
    change Good (fun w=>(l.map (fun T₀=>forceRows x (F₀ T₀) j i w)).sum)
    induction l with
    | nil=>exact good_const 0
    | cons t l ih=>exact (hg t).plus ih
  have hT:Complete ρ b 1 k (C^(19+33*k))
      (fun j i w=>zj k (endpointRead U x j i) (z,w)):=by
    simpa only [hEq] using hCost
  have Hout:=angular_output_of_complete (endpointRead U x) force S₀
    (endpoint_read_opens chartDomain hS x) k k z hρ hb (fun w=>hz _)
    (fun j i w hw=>(endpoint_coeff_smooth hS x U j i w hw).of_le (by simp))
    (fun j t w ht=>hForce (t,w) ht j) hD hGood hT
  refine ⟨Hout.1,Hout.2.trans ?_⟩
  exact numerical_terminal (d:=Fintype.card ι) hkl

end
end ColdStartV13.SignedAngularTerminalHandoff
#print axioms ColdStartV13.SignedAngularTerminalHandoff.terminal_rms

end
