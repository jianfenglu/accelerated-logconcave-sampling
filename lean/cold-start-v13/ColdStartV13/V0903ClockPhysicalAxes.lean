import ColdStartV13.V0903ClockRemainderAxes
import ColdStartV13.VisitStackAuxiliaryColumnIdentity

/-! The path in the clock price is precisely the selected physical
all-branch coefficient tape; no endpoint interpolation is fitted. -/
namespace ColdStartV13.V0903ClockPhysicalAxes
open Set
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs physical_mass)
open ColdStartV13.VisitCoefficientPhysicalPath (mass retained retained_mass tangent)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitTerminalPaddedFrame (act ncol)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryFullLabels (size)
noncomputable section
variable {p h:ℕ}

theorem linear (ζ:Reduction p (h+1))(s:ℝ)(i:Fin (physicalCount p h+size p h)):
    physicalCoeffs ζ s i=s*physicalCoeffs ζ 1 i:=by
  simp only [physicalCoeffs,Function.comp_apply,retained,one_mul]

theorem mass_one (hp:1≤p)(ζ:Reduction p (h+1)):mass (physicalCoeffs ζ 1)≤2:=by
  rw [physical_mass]
  simpa using retained_mass hp ζ 1

/-- The global W coupon may use this constant, measurable, full-bank
direction: the native remainder matrix annihilates the spare direction. -/
def billVector (ζ:Reduction p (h+1)):Fin (physicalCount p h+size p h+1)→ℝ:=
  Fin.snoc (α:=fun _=>ℝ) (physicalCoeffs ζ 1) 0

theorem bill_mass (hp:1≤p)(ζ:Reduction p (h+1)):
    mass (billVector ζ)≤2:=by
  simpa only [mass,billVector,Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last,
    zero_pow (by decide : (2:ℕ)≠0),add_zero] using mass_one hp ζ

theorem tangent_agrees (ζ:Reduction p (h+1))(s b:ℝ)
    (i:Fin (physicalCount p h+size p h+1))(hi:i≠Fin.last _):
    billVector ζ i=tangent b (physicalCoeffs ζ s) (physicalCoeffs ζ 1) i:=by
  induction i using Fin.lastCases with
  | last=>exact (hi rfl).elim
  | cast j=>simp only [billVector,tangent,Fin.snoc_castSucc,Fin.lastCases_castSucc]

theorem actual (hp:1≤p)(ζ:Reduction p (h+1))(i:Fin (physicalCount p h+size p h))
    {s:ℝ}(hs:s∈Icc (0:ℝ) (1/16)):
    let η:=physicalCoeffs ζ
    let e:=fun t=>act (η t)
    let n:=fun t=>ncol (η t) i
    HasDerivAt e (deriv e s) s ∧ HasDerivAt n (deriv n s) s ∧
      ‖deriv e s‖≤2 ∧ ‖deriv n s‖≤5 ∧ mass (η s)≤1/128:=by
  intro η e n
  have H:physicalCoeffs ζ=(fun t j=>t*physicalCoeffs ζ 1 j):=
    funext (fun t=>funext (linear ζ t))
  let a:=physicalCoeffs ζ 1
  have L:η=(fun t j=>t*a j):=H
  dsimp only [e,n]
  rw [show η=(fun t j=>t*a j) from L]
  exact V0903ClockRemainderAxes.jet a i hs (mass_one hp ζ)

/-- Unit-column completion of a linear path has exactly the original
off-spare derivative; no derivative of the radius is dropped on the
spare itself. -/
theorem complete_deriv {n:ℕ}(a:Fin n→ℝ)(s:ℝ)
    (hm:mass (fun j=>s*a j)<1):
    let η:=fun t:ℝ=>fun j=>t*a j
    let c:=fun t=>VisitSubarrayCoordinates.spareCompletion (η t)
    HasDerivAt c (tangent 1 (η s) a) s:=by
  intro η c
  have he(i:Fin n):HasDerivAt (fun t=>η t i) (a i) s:=by
    simpa [η] using (hasDerivAt_id s).mul_const (a i)
  have idc(t:ℝ)(i):c t i=VisitCoefficientPhysicalPath.full 1 (η t) i:=by
    induction i using Fin.lastCases with
    | last=>simp only [c,VisitSubarrayCoordinates.spareCompletion,Fin.snoc_last,VisitCoefficientPhysicalPath.full,
        Fin.lastCases_last,one_pow,mass]
    | cast i=>simp only [c,VisitSubarrayCoordinates.spareCompletion,Fin.snoc_castSucc,VisitCoefficientPhysicalPath.full,
        Fin.lastCases_castSucc]
  apply hasDerivAt_pi.2
  intro i
  change HasDerivAt (fun t=>c t i) _ _
  simp_rw [idc]
  exact VisitCoefficientPhysicalPath.tangent_deriv a he (by simpa using hm) i

/-- The bill uses one fixed direction on the whole tree, but it agrees
off the spare with the true derivative of the completed physical column.
This also gives that derivative as an actual vector at s=hi. -/
theorem bill_deriv (hp:1≤p)(ζ:Reduction p (h+1))(j:Fin (physicalCount p h+size p h))
    {s:ℝ}(hs:s∈Icc (0:ℝ) (1/16)):
    let η:=physicalCoeffs ζ
    let c:=fun t=>VisitSubarrayCoordinates.spareCompletion (η t)
    HasDerivAt c (deriv c s) s ∧ ∀i,i≠Fin.last _→billVector ζ i=deriv c s i:=by
  intro η c
  let a:=physicalCoeffs ζ 1
  have lin:η=(fun t j=>t*a j):=funext (fun t=>funext (linear ζ t))
  have mass₀:mass (η s)<1:=(actual hp ζ j hs).2.2.2.2.trans_lt (by norm_num)
  have der:HasDerivAt c (tangent 1 (η s) a) s:=by
    dsimp only [c]
    rw [lin] at mass₀ ⊢
    exact complete_deriv a s mass₀
  refine ⟨der.differentiableAt.hasDerivAt,?_⟩
  intro i hi
  rw [der.deriv]
  exact tangent_agrees ζ s 1 i hi

end
end ColdStartV13.V0903ClockPhysicalAxes
#assert_standard_axioms ColdStartV13.V0903ClockPhysicalAxes.actual

#assert_standard_axioms ColdStartV13.V0903ClockPhysicalAxes.bill_deriv
