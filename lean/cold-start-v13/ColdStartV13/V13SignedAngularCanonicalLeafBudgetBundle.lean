import ColdStartV13.V13SignedAngularRawReadLiteralBundle
import ColdStartV13.V13SignedAngularGradePrimitivesBundle

section
-- Module fragment canonical_leaf_budget
open Set
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature
open ColdStartV13.ImplicitRowVolterra ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.SignedAngularSmoothTapeRing ColdStartV13.SignedAngularActualLeafBudget
open ColdStartV13.SignedAngularVertexBanks ColdStartV13.SignedAngularPhysicalExpressionGrade
open ColdStartV13.SignedAngularTrueOperators ColdStartV13.SignedAngularTapeRealReadout
open ColdStartV13.SignedAngularOriginalAtoms ColdStartV13.SignedAngularOriginalInverseBank
open ColdStartV13.SignedAngularAtomReadouts ColdStartV13.SignedAngularNumericGrade
open ColdStartV13.SignedAngularCommonAtomPrice ColdStartV13.SignedAngularBUpdateTape
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.ClockMatrixInverse
open ColdStartV13.SignedAngularSource
open ColdStartV13.VisitGaussianInverseSlots
namespace ColdStartV13.SignedAngularCanonicalLeafBudget
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "K"=>Option Bool×ι
local notation "X"=>V K
local notation "Op"=>X→L[ℝ]X
local notation "Path"=>C(UnitInterval,Op)
local notation "P"=>Path×Path
local notation "QPath"=>C(UnitInterval,E)

set_option maxHeartbeats 500000 in
/-- Attach the genuine original canonical B and J matrices to the
all-split proof bank, including a separate arbitrary-order growth
bound at the same frozen radius. -/
theorem canonical_B_and_J {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  {U:E→ℝ} {κ a r t θ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hsmall:a*3≤1/8)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (hd:t^2+θ^2<1)
    (Y Q:X→QPath)
    (hY:∀p,Y p=affine r t θ p+orderedOp r t θ (Q p))
    (hQ:∀p u,Q p u=posteriorForce (scaledPotential U a) (width r t θ u) (Y p u))
    (hS:IsOpen chartDomain) (z:ℝ) (hz:∀w:X,(z,w)∈chartDomain) (x:E) (L:ℕ) (B J:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain))
    (hB:∀b u,viewAt z B b u=originalB Q (legPoint b u))
    (hJ:∀b u,viewAt z J b u=originalJ r t θ Q (legPoint b u)):
    let ρ:=Real.sqrt (1-t^2-θ^2)
    Vertex (real_readout hS z hz r ρ) (weight L) L x B 0 (2*b L) ∧
      Vertex (real_readout hS z hz r ρ) (weight L) L x J 0 8:=by
  intro ρ
  have hρ:0<ρ:=Real.sqrt_pos.mpr (by linarith)
  have hΛ:0<weight L:=zero_lt_one.trans_le (grade_compatible L).1
  have hb:0<b L:=by unfold b;positivity
  have hI:=basic_ceilings L
  have hIB:0< inverseBase L:=zero_lt_one.trans_le hI.2.2.2.2.2
  have hBW:b L≤weight L:=(grade_compatible L).2.1
  have hIW:inverseBase L≤weight L:=(grade_compatible L).2.2.1
  have hBankB(b₀:Bool)(u:UnitInterval)(M:ℕ):=
    physical_raw_B_banks hk ha hr hr1 hsmall hU hsc hLip x₀ hmode hd
      Y Q hY hQ (legPoint b₀ u:ℝ) M
  have hBankJ(b₀:Bool)(u:UnitInterval)(p:X)(M:ℕ):=
    original_inverse_bank hk ha hr hr1 hsmall hU hsc hLip x₀ hmode hd
      Y Q hY hQ (legPoint b₀ u) p M
  constructor
  · apply vertex_of_banks hz hρ hΛ hb hb hBW L (atom_weight_b L) x B
    · intro b₀ u; rw [hB]; exact (hBankB b₀ u L).1
    · intro b₀ u p n hn; rw [hB]
      exact (hBankB b₀ u L).2 p n hn
    · intro n
      have hb₀:0<b n:=by unfold b;positivity
      refine ⟨b n*(b n)^n,by positivity,?_⟩
      intro b₀ u p
      rw [hB]
      exact (hBankB b₀ u n).2 p n (by omega)
  · have h8:(2:ℝ)*4=8:=by norm_num
    rw [←h8]
    apply vertex_of_banks (hS:=hS) (r:=r) hz hρ hΛ (by norm_num:0<(4:ℝ)) hIB hIW L
      (grade_compatible L).2.2.2.1 x J
    · intro b₀ u
      rw [hJ]
      exact physical_original_J_smooth hk ha hr hr1 hsmall hU hsc hLip x₀ hmode hd Y Q hY hQ (legPoint b₀ u)
    · intro b₀ u p n hn; rw [hJ]
      exact (hBankJ b₀ u p L n hn).1
    · intro n
      have hN:0< inverseBase n:=zero_lt_one.trans_le (basic_ceilings n).2.2.2.2.2
      refine ⟨4*(inverseBase n)^n,by positivity,?_⟩
      intro b₀ u p
      rw [hJ]
      exact (hBankJ b₀ u p n n (by omega)).1

end
end ColdStartV13.SignedAngularCanonicalLeafBudget
#print axioms ColdStartV13.SignedAngularCanonicalLeafBudget.canonical_B_and_J
end
