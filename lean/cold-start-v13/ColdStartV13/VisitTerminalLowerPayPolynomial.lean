import ColdStartV13.VisitTerminalNativeLowerSignedFibre
import ColdStartV13.VisitTerminalNativeNSignedMeasurable
namespace ColdStartV13.VisitTerminalLowerPayPolynomial
open Set Real MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGeneralSideFrame
open ColdStartV13.VisitTerminalLiteralMixedTrace (dx dO physical mixedSymm identity_pay)
open ColdStartV13.VisitPositionMixedScore (posScore momScore)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open scoped ContDiff RealInnerProductSpace MeasureTheory ProbabilityTheory
noncomputable section
set_option maxHeartbeats 870000
variable {I:Type*}[Fintype I]
local notation "X" => V I
local notation "S" => X×X
local notation "B" => (std (I:=I))

private theorem partial_coord (f:S→X)(z:S)(h:DifferentiableAt ℝ f z)(i j:I):
    |⟪dx f z (B i),B j⟫_ℝ|≤‖fderiv ℝ f z‖ ∧
    |⟪dO f z (B i),B j⟫_ℝ|≤‖fderiv ℝ f z‖:=by
  let A:=inl ℝ X X
  let D:=inr ℝ X X
  have hA:HasFDerivAt (fun y:X=>f (y,z.2)) ((fderiv ℝ f z).comp A) z.1:=
    h.hasFDerivAt.comp z.1 ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1))
  have hD:HasFDerivAt (fun o:X=>f (z.1,o)) ((fderiv ℝ f z).comp D) z.2:=
    h.hasFDerivAt.comp z.2 ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
  have n₁:‖B i‖=1:=(std (I:=I)).orthonormal.norm_eq_one i
  have n₂:‖B j‖=1:=(std (I:=I)).orthonormal.norm_eq_one j
  constructor
  · rw [dx,hA.fderiv]
    change |⟪fderiv ℝ f z (B i,0),B j⟫_ℝ|≤_
    exact (abs_real_inner_le_norm _ _).trans (by rw [n₂,mul_one];simpa [Prod.norm_def,n₁] using (fderiv ℝ f z).le_opNorm (B i,0))
  · rw [dO,hD.fderiv]
    change |⟪fderiv ℝ f z (0,B i),B j⟫_ℝ|≤_
    exact (abs_real_inner_le_norm _ _).trans (by rw [n₂,mul_one];simpa [Prod.norm_def,n₁] using (fderiv ℝ f z).le_opNorm (0,B i))

variable [DecidableEq I]

/-- The fixed original side's signed payoff has a polynomial envelope.
Its constants are only qualitative and are not used as uniform side prices:
the numerical argument still integrates the one global fourth moment. -/
theorem actual (D:Frame I I){a v p σ η:ℝ}(r:Regular D a v σ η)(hp:p∈Icc a (a+1))
    (hid:D.N=(fun _=>ContinuousLinearMap.id ℝ X))(hφ:Differentiable ℝ (D.φ p)):
    ∃C≥0,∃n:ℕ,∀z:S,|D.pay v p z|≤C*(1+‖z‖)^n:=by
  classical
  obtain ⟨m,A,hA,_,_,_,hW⟩:=r.polynomial
  obtain ⟨n,E,hE,hF⟩:=r.markPoly
  let L:=D.lo v p
  let f:=D.φ p
  let w:=momScore L
  let u:=posScore L
  have lC:ContDiff ℝ 2 L:=r.lowSmooth p hp
  have hw:Differentiable ℝ w:=(r.momSmooth p hp).differentiable (by norm_num)
  let count:ℝ:=Fintype.card I
  refine ⟨count*count*(2*(A*E)),by positivity,m+n,fun z=>?_⟩
  rw [←identity_pay D hid v p lC hφ z]
  unfold physical
  have Wz(i j:I):|⟪dO w z (B j),B i⟫_ℝ|≤A*(1+‖z‖)^m:=
    (partial_coord w z (hw z) j i).2.trans ((hW p hp z).2.1)
  have Uz(i j:I):|⟪dO u z (B j),B i⟫_ℝ|≤A*(1+‖z‖)^m:=by
    rw [show ⟪dO u z (B j),B i⟫_ℝ=⟪dx w z (B i),B j⟫_ℝ from mixedSymm L lC z i j]
    exact (partial_coord w z (hw z) i j).1.trans ((hW p hp z).2.1)
  have Fz(i j:I):|⟪dx f z (B i),B j⟫_ℝ|≤E*(1+‖z‖)^n ∧
      |⟪dO f z (B i),B j⟫_ℝ|≤E*(1+‖z‖)^n:=
    ⟨(partial_coord f z (hφ z) i j).1.trans (hF p hp z),
      (partial_coord f z (hφ z) i j).2.trans (hF p hp z)⟩
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have bf(i j:I):|⟪dO w z (B j),B i⟫_ℝ*⟪dx f z (B i),B j⟫_ℝ+
       ⟪dO u z (B j),B i⟫_ℝ*⟪dO f z (B i),B j⟫_ℝ|≤
       (2*(A*E))*(1+‖z‖)^(m+n):=by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,pow_add]
    exact (add_le_add (mul_le_mul (Wz i j) (Fz i j).1 (abs_nonneg _) (by positivity))
      (mul_le_mul (Uz i j) (Fz i j).2 (abs_nonneg _) (by positivity))).trans_eq (by ring)
  calc
    _ ≤ ∑_i:I,∑_j:I,(2*(A*E))*(1+‖z‖)^(m+n):=by
      apply Finset.sum_le_sum
      intro i _
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _=>bf i j))
    _ = _:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,count];ring
end
end ColdStartV13.VisitTerminalLowerPayPolynomial
#print axioms ColdStartV13.VisitTerminalLowerPayPolynomial.actual
