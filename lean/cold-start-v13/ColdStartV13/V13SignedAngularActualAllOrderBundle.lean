import ColdStartV13.V13SignedAngularOriginalRowsBundle
import ColdStartV13.V13SignedAngularCanonicalLeafBudgetBundle
import ColdStartV13.V13SignedAngularTerminalGlueBundle
import ColdStartV13.V13SignedAngularScheduleScale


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
open ColdStartV13.SignedAngularCanonicalLeafBudget ColdStartV13.SignedAngularActualLeafBudget
open ColdStartV13.SignedAngularTerminalGlue ColdStartV13.SignedAngularNumericGrade
open ColdStartV13.SignedAngularTwoLeg ColdStartV13.SignedAngularLegView
open ColdStartV13.SignedAngularBUpdateTape ColdStartV13.SignedAngularPhysicalGradTape
open ColdStartV13.SignedAngularTapeRealReadout ColdStartV13.SignedAngularActiveCommutator
open ColdStartV13.VisitGaussianFixedCenter ColdStartV13.SignedAngularSource
open ColdStartV13.SignedAngularOriginalRows ColdStartV13.SignedAngularOriginalAtoms
open ColdStartV13.SignedAngularExactTape
namespace ColdStartV13.SignedAngularActualAllOrder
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

omit [DecidableEq ι] in
theorem tangent_norm_generic (ψ ρ:ℝ) (hρ:0<ρ) (hψ:|ψ|≤4*ρ^2) (u:UnitInterval):
    ‖(normalizedTangentPath (ι:=ι) ψ ρ) u‖≤4:=by
  rw [tangent_path_value]
  unfold scaledTangent
  refine (padded_gain_norm _ _).trans ?_
  rw [abs_zero,zero_add,abs_div,abs_of_pos (sq_pos_of_pos hρ),div_le_iff₀ (sq_pos_of_pos hρ)]
  change |-ψ*vertRamp u|≤4*ρ^2
  have hh:=ramp_bounds u
  rw [abs_mul,abs_neg,abs_of_nonneg hh.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) hh.2.1).trans hψ

set_option maxRecDepth 2500 in
set_option maxHeartbeats 1800000 in
/-- Angular RMS bound on the original smooth selected v13 signed path,
at every order n≤L and every admissible center z. No restriction z∈[0,1]
is imposed, so the initial one-seed specialization uses the same law. -/
theorem actual_signed_rms {U:E→ℝ} {κ a r t ψ z:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hsmall:a*3≤1/8)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (m:E) (hmode:∀x,U m≤U x)
    (hz:t^2+(signedAngle ψ z)^2<1) (hψ:|ψ|≤1)
    (hT:|ψ|≤4*(1-t^2-(signedAngle ψ z)^2))
    (Y Q:ℝ×X→QPath)
    (hQ:ContDiffOn ℝ ∞ Q (region t ψ))
    (hPhys:∀p∈region t ψ,
      Y p=affine r t (signedAngle ψ p.1) p.2+orderedOp r t (signedAngle ψ p.1) (Q p) ∧
      ∀u,Q p u=posteriorForce (scaledPotential U a) (width r t (signedAngle ψ p.1) u) (Y p u))
    (x:E) (L k:ℕ) (hkL:k<L):
    let F:=fun w:W=>iteratedDeriv (k+1) (fun s=>Q (s,pull x w) fullEnd) z
    MemLp F 2 (gaussian N) ∧ (∫w,‖F w‖^2 ∂gaussian N)≤
      (Real.sqrt (Fintype.card ι:ℝ)*bound L^(33*L))^2:=by
  intro F
  let S:=region (ι:=ι) t ψ
  let hS:=region_open (ι:=ι) t ψ
  let θ:=signedAngle ψ z
  let ρ:=Real.sqrt (1-t^2-θ^2)
  have hρ:0<ρ:=Real.sqrt_pos.mpr (by dsimp [θ];linarith)
  have hρeq:ρ^2=1-t^2-θ^2:=Real.sq_sqrt (by dsimp [θ];linarith)
  have hρ₁:ρ^2≤1:=by rw [hρeq];nlinarith only [sq_nonneg t,sq_nonneg θ]
  have hTan:|ψ|≤4*ρ^2:=by rwa [hρeq]
  have hz₀(w:X):(z,w)∈S:=hz
  have hSl(p:ℝ×X)(hp:p∈S)(w:X):(p.1,w)∈S:=hp
  let B:=actualBField hS Q hQ
  let gain:=gainField hS t ψ
  let tangent:=timeConstant (R:=P) (S:=S) (normalizedTangentTape (ι:=ι) ψ ρ)
  have hI(p:ℝ×X):IsUnit (actualA r gain B p):=
    chart_units hk ha hr hr1 hsmall hU hsc hLip m hmode Y Q hQ hPhys p
  have hDirect:=direct_prefix_unit hk ha hr hr1 hsmall hU hsc hLip m hmode Y Q hPhys
  let a₀:=operatorAtoms hS r B gain tangent hI
  let C:=value a₀ (liftedCLM (R:=P) S (prefixTape r)) (G hS ρ) (realAdjGrad hS ρ)
  have hb:∀b u,viewAt z (a₀ .B) b u=originalB (fun w=>Q (z,w)) (legPoint b u):=
    read_B hS z hz₀ Q hQ
  have hJ:∀b u,viewAt z (a₀ .J) b u=originalJ r t θ (fun w=>Q (z,w)) (legPoint b u):=
    read_J hS z r t ψ hz₀ Q hQ gain tangent hI
      (fun w=>by
        change zeroOutside (R:=P) S (fun p=>gainTape (ι:=ι) t ψ p.1) (z,w)=_
        exact ite_eq_left (hz₀ w))
      (hDirect z hz₀)
  have H:=canonical_B_and_J hk ha hr hr1 hsmall hU hsc hLip m hmode hz
    (fun w=>Y (z,w)) (fun w=>Q (z,w)) (fun w=>(hPhys _ (hz₀ w)).1)
    (fun w=>(hPhys _ (hz₀ w)).2) hS z hz₀ x L (a₀ .B) (a₀ .J) hb hJ
  have hFixed(k:ℕ):
      (∃V:P,(∀w:X,a₀ (.gain k) (z,w)=V) ∧ ∀b u,‖EAt b u V‖≤4) ∧
      (∃V:P,(∀w:X,a₀ (.tangent k) (z,w)=V) ∧ ∀b u,‖EAt b u V‖≤4):=by
    have ht':|t|≤1:=abs_le_of_sq_le_sq (by nlinarith only [hz,sq_nonneg θ]) zero_le_one
    have hθ:|θ|≤1:=abs_le_of_sq_le_sq (by nlinarith only [hz,sq_nonneg t]) zero_le_one
    constructor
    · refine ⟨_,fun w=>gain_field_read hS t ψ z w (hz₀ w) k,?_⟩
      exact gain_norm t ψ z ht' hθ hψ k
    · refine ⟨if k=0 then normalizedTangentTape ψ ρ else 0,?_,?_⟩
      · intro w
        change (iterate (R:=ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι S)
          (D (R:=P) hS ((1:ℝ),(0:X))) k
          (timeConstant (R:=P) (S:=S) (normalizedTangentTape (ι:=ι) ψ ρ))) (z,w)=_
        rw [constant_iterated hS (normalizedTangentTape (ι:=ι) ψ ρ) k]
        split <;> rfl
      · intro b u
        by_cases hk:k=0
        · rw [ite_eq_left hk]
          cases b
          · change ‖(normalizedTangentPath (ι:=ι) ψ ρ) (legPoint false u)‖≤4
            exact tangent_norm_generic (ι:=ι) ψ ρ hρ hTan _
          · change ‖(normalizedTangentPath (ι:=ι) ψ ρ) (legPoint true u)‖≤4
            exact tangent_norm_generic (ι:=ι) ψ ρ hρ hTan _
        · rw [ite_eq_right hk]
          cases b <;> change ‖(0:Op)‖≤4 <;> norm_num
  have hAtom:=all_atoms (hS:=hS) (r:=r) (ρ:=ρ) hz₀ hρ L x a₀ rfl rfl
    (fun _=>rfl) (fun _=>rfl) rfl H.1 H.2 hFixed
    ⟨_,fun _=>rfl,fun b u=>by
      have hG:‖(centerGate:Op)‖≤1:=centerGate_norm
      cases b <;> exact hG.trans (by norm_num)⟩
    ⟨_,fun _=>rfl,fun b u=>by
      have hG:‖(-1:Op)‖≤1:=by rw [norm_neg];exact ContinuousLinearMap.norm_id_le
      cases b <;> exact hG.trans (by norm_num)⟩
  have hFirst(s:ℝ)(b:Bool)(u:UnitInterval)(hs:∀p:X,(s,p)∈S)(x:E)(w:W)(i:K):
      deriv (fun ξ=>qRead Q b u (ξ,pull x w) i) s=
        ρ^2*divergence (fun j v=>viewAt s C b u i (twoCoordinates j) (pull x v)) w:=
    original_prefix_row hk ha hr hr1 hU hsc hLip m hmode Y Q hQ hPhys ρ hρ hI s b u hs x w i
  exact terminal_of_prefix_rows hS r ρ z hr.le hr1 hρ₁ x hz₀ hSl L k hkL
    Q hQ gain tangent hI hAtom hFirst
end
end ColdStartV13.SignedAngularActualAllOrder
#print axioms ColdStartV13.SignedAngularActualAllOrder.actual_signed_rms
end

