import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitNativeTraceRead
import ColdStartV13.VisitFullArrayChart
import ColdStartV13.VisitStackBiLipschitz
import ColdStartV13.VisitStackJacobianEnvelope
import ColdStartV13.VisitChartContinuity

set_option maxHeartbeats 1500000

/-! The actual selected root chart leaves the original spare both readable
and translation-equivariant. That supplies the two geometric inputs to
the original common-retained beta=1 / finite-p split. -/
namespace ColdStartV13.V0808InitialPhysicalSpareFixed
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.VisitSparePhysical (basis basis_adjoint)
open ColdStartV13.ComparisonPhysicalDraws (readBlock readBlock_apply)
open ColdStartV13.VisitFullArrayChart (replaceRow)
open ColdStartV13.VisitNativeTraceRead (atom peek peek_atom)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "M" => (X×A)

theorem actual (i j : Fin n) (hij : i≠j) (D : X→X→X) (E : M→M)
    (he : ∀ y,E y=replaceRow (lift (basis i)) D y) :
    (∀ y,peek j (E y)=peek j y) ∧
      ∀ y u,E (y+atom j u)=E y+atom j u := by
  let R := lift (d:=d) (basis i)
  have hr (w : A) : R.adjoint w=readBlock i w := by
    ext k
    change (lift (basis i)).adjoint w k=(readBlock i w) k
    rw [basis_adjoint,readBlock_apply]
  have hji (u : X) : readBlock j (R u)=0 := by
    change peek j (atom i u)=0
    simp [peek_atom,Ne.symm hij]
  have hij₀ (u : X) : R.adjoint (atom j u).2=0 := by
    rw [hr]
    change peek i (atom j u)=0
    simp [peek_atom,hij]
  constructor
  · intro y
    rw [he]
    change readBlock j (y.2+R (D y.1 (R.adjoint y.2)-R.adjoint y.2))=readBlock j y.2
    rw [map_add,hji,add_zero]
  · intro y u
    rw [he,he]
    apply Prod.ext
    · rfl
    · change y.2+(atom j u).2+
        R (D (y.1+0) (R.adjoint (y.2+(atom j u).2))-R.adjoint (y.2+(atom j u).2))=
        y.2+R (D y.1 (R.adjoint y.2)-R.adjoint y.2)+(atom j u).2
      simp only [map_add,hij₀,add_zero]
      abel

end
end ColdStartV13.V0808InitialPhysicalSpareFixed
#assert_standard_axioms ColdStartV13.V0808InitialPhysicalSpareFixed.actual
#print axioms ColdStartV13.V0808InitialPhysicalSpareFixed.actual

/-! Global Lipschitz and inverse Jacobian bound for the *same selected*
root-only initial chart, deriving it from the pinned original rank-one
root solve without importing broad scheduled array-price modules. -/
namespace ColdStartV13.V0808InitialObservedChartEnvelope
open Set ContinuousLinearMap
open scoped NNReal BigOperators
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift lift_isometry)
open ColdStartV13.VisitSparePhysical (basis basis_unit)
open ColdStartV13.VisitFullArrayChart (replaceRow rowEquiv)
open ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.GainActualForwardClock
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.QuadratureFit
open ColdStartV13.QuadratureFitTransfer ColdStartV13.Quadrature
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds ColdStartV13.ScheduledComparisonLaw
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "M" => (X×A)

private theorem row_lip (R : X→L[ℝ]A) (e : X→X→X) {L : NNReal}
    (h : LipschitzWith L (fun z : X×X=>e z.1 z.2)) :
    ∃ K : NNReal,LipschitzWith K (replaceRow R e) := by
  let I : X→L[ℝ]M := (0 : X→L[ℝ]X).prod R
  let Q := R.adjoint.comp (snd ℝ X A)
  let B := (fst ℝ X A).prod Q
  have hh := LipschitzWith.id.add (I.lipschitzWith.comp ((h.comp B.lipschitzWith).sub Q.lipschitzWith))
  have he : replaceRow R e=fun z : M=>z+I (e (B z).1 (B z).2-Q z) := by
    funext z
    exact Prod.ext (show z.1=z.1+0 from (add_zero _).symm) rfl
  rw [he]
  exact ⟨_,hh⟩

theorem actual {p : ℕ} {q L₀ : ℝ} (F : Frame p q L₀ X) (hp : 1≤p)
    {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (i : Fin n) (E : M≃M) (D : X→X≃X)
    (hFt : (F.rootBound:ℝ)=rowBound p q)
    (hD : ∀ x z,D x z=z-∑ j,primitiveWeight p hp (2*t) j •
      F.force (rootRadius p j) (F.rootSolve x z j))
    (hE₃ : ContDiff ℝ 3 E) (hI₃ : ContDiff ℝ 3 E.symm) :
    let R := lift (d:=d) (basis i)
    (∀y,E y=replaceRow R (fun x z=>D x z) y) →
    ∃ a D₀ : ℝ,0<a ∧ 0<D₀ ∧ (∀y,‖E y‖≤a*(1+‖y‖)) ∧
      ∀y,|(fderiv ℝ E.symm y).det|≤D₀ := by
  intro R hOn
  let f := fun j : Clock p=>F.force (rootRadius p j)
  let w := primitiveWeight p hp (2*t)
  have hv : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have hrow (j : Clock p) : ∑ k,|adjusted (rootMatrix p) (clockTime p) w j k|≤(F.rootBound:ℝ) := by
    rw [hFt]
    exact root_adjusted_row hp F.q_pos (by nlinarith [F.q_ceil,sq_nonneg (q-1)]) _ hv j
  let e := momentumEquiv (rootMatrix p) (clockTime p) w f F.root_force_lip F.root_row hrow F.root_contract
  have he : D=e := by
    funext x
    apply Equiv.ext
    intro z
    rw [hD]
    rfl
  obtain ⟨k₀,k₁,h₀,h₁⟩ := ColdStartV13.VisitStackBiLipschitz.root_joint_lip
    (rootMatrix p) (clockTime p) w f F.root_force_lip F.root_row hrow F.root_contract
  change LipschitzWith k₀ (fun z : X×X=>(e z.1) z.2) at h₀
  change LipschitzWith k₁ (fun z : X×X=>(e z.1).symm z.2) at h₁
  rw [←he] at h₀ h₁
  obtain ⟨L,hL⟩ := row_lip R (fun x z=>D x z) h₀
  obtain ⟨K,hK⟩ := row_lip R (fun x z=>(D x).symm z) h₁
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X := lift_isometry _ (basis_unit i)
  have hEr : E=rowEquiv R hR D := Equiv.ext hOn
  have hLf : LipschitzWith L E := by rw [hEr]; exact hL
  have hKi : LipschitzWith K E.symm := by rw [hEr]; exact hK
  obtain ⟨_,_,J,_,_,hJ,_,hBounds,_⟩ :=
    ColdStartV13.VisitStackJacobianEnvelope.inverse_absdet_bounds E hE₃ hI₃ hLf hKi
  let a := (L:ℝ)+‖E 0‖+1
  refine ⟨a,J,by positivity,hJ,?_,fun y=>(hBounds y).2⟩
  intro y
  have hy := hLf.norm_sub_le y 0
  rw [sub_zero] at hy
  have ht' : ‖E y‖≤(L:ℝ)*‖y‖+‖E 0‖ := by
    calc
      _ = ‖(E y-E 0)+E 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖E y-E 0‖+‖E 0‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hy le_rfl
  have hprod : 0≤‖E 0‖*‖y‖ := mul_nonneg (norm_nonneg (E 0)) (norm_nonneg y)
  apply ht'.trans
  dsimp only [a]
  nlinarith only [norm_nonneg y,norm_nonneg (E 0),L.coe_nonneg,hprod]

end
end ColdStartV13.V0808InitialObservedChartEnvelope
#assert_standard_axioms ColdStartV13.V0808InitialObservedChartEnvelope.actual
#print axioms ColdStartV13.V0808InitialObservedChartEnvelope.actual

/-! The compact upper Gaussian envelope required for the already staged
canonical-side argument. Only the forward chart growth and the absolute
inverse Jacobian bound are needed; no score-ratio derivative is used. -/
namespace ColdStartV13.V0808InitialObservedUpperEnvelope
open ColdStartV13.VisitChartContinuity (obs)
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actual (e : E≃E) (f : E→ℝ)
    {a D C b : ℝ} (ha : 0<a) (hD : 0<D) (hC : 0<C) (hb : 0<b)
    (hg : ∀ x,‖e x‖≤a*(1+‖x‖)) (hJac : ∀ y,|(fderiv ℝ e.symm y).det|≤D)
    (hF : ∀x,0≤f x) (hf : ∀x,f x≤C*Real.exp (-b*‖x‖^2)) :
    let c := b/(2*a^2)
    let B := D*C*Real.exp b
    0<B ∧ 0<c ∧ ∀y,obs e f y≤B*Real.exp (-c*‖y‖^2) := by
  intro c B
  have hc : 0<c := by positivity
  have hB : 0<B := by positivity
  refine ⟨hB,hc,fun y=>?_⟩
  let x := e.symm y
  have hy : ‖y‖≤a*(1+‖x‖) := by simpa only [x,Equiv.apply_symm_apply] using hg (e.symm y)
  have hy₂ := pow_le_pow_left₀ (norm_nonneg y) hy 2
  have hSq : ‖y‖^2≤(2*a^2)*(1+‖x‖^2) := by
    refine hy₂.trans ?_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left
      (show (1+‖x‖)^2≤2*(1+‖x‖^2) by nlinarith only [sq_nonneg (1-‖x‖)])
      (sq_nonneg a)).trans_eq (by ring)
  have hcEq : c*(2*a^2)=b := by
    change b/(2*a^2)*(2*a^2)=b
    exact div_mul_cancel₀ _ (by positivity)
  have he : -b*‖x‖^2≤b-c*‖y‖^2 := by
    have h := mul_le_mul_of_nonneg_left hSq hc.le
    rw [←mul_assoc,hcEq] at h
    nlinarith only [h]
  calc
    obs e f y ≤ D*(C*Real.exp (-b*‖x‖^2)) := by
      unfold obs
      exact mul_le_mul (hJac y) (hf x) (hF x) hD.le
    _ ≤ D*(C*Real.exp (b-c*‖y‖^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hC.le) hD.le
    _ = B*Real.exp (-c*‖y‖^2) := by
      unfold B
      rw [sub_eq_add_neg,Real.exp_add]
      ring

end
end ColdStartV13.V0808InitialObservedUpperEnvelope
#assert_standard_axioms ColdStartV13.V0808InitialObservedUpperEnvelope.actual
#print axioms ColdStartV13.V0808InitialObservedUpperEnvelope.actual

namespace ColdStartV13.V0808InitialHeldScheduledGeometry
export ColdStartV13.V0808InitialObservedChartEnvelope (actual)
namespace Spare
export ColdStartV13.V0808InitialPhysicalSpareFixed (actual)
end Spare
namespace Observed
export ColdStartV13.V0808InitialObservedUpperEnvelope (actual)
end Observed
end ColdStartV13.V0808InitialHeldScheduledGeometry
