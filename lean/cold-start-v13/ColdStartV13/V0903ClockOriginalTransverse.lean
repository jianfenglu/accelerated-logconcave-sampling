import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0903ClockBodyTensor
import ColdStartV13.V0903ClockTransverseRows
import ColdStartV13.VisitStackAuxiliaryBPOriginalMarks
import ColdStartV13.VisitStackAuxiliaryBPOldZScore

/-! On the original, unattenuated full tree, not an arbitrary source score,
all physical tests of E₁ are the mixed packed derivatives transported by
the finite-spare conditional theorem. The fresh row contributes nothing. -/
namespace ColdStartV13.V0903ClockOriginalTransverse
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space lift)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitTerminalActualUpperLaw (Block pack unpack equiv)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitTerminalPaddedFrame (C act ldir rho rho_price)
open ColdStartV13.VisitTerminalOriginalPhaseVectors (momentum momentum_test)
open ColdStartV13.VisitTerminalOriginalMarks (raw)
open ColdStartV13.VisitPostChartFourthTransport (absScore)
open ColdStartV13.VisitStackAuxiliaryBPOriginalMarks (unpack_direction)
open ColdStartV13.VisitTerminalNativeUpperScores (up)
open ColdStartV13.V0903ClockTransverseRows (body coord coefficient transverse)
open private direction physical_bank from ColdStartV13.VisitStackAuxiliaryBPOriginalMarks
noncomputable section
variable {d n:ℕ}
local notation "X" => Space d
local notation "S" => State d (n+1)
local notation "B" => Block d n

def bodyRow (r:C n)(i:Fin n):ℝ:=r (some i.castSucc)

theorem tested_momentum (f:S→ℝ)(hf:ContDiff ℝ 2 f)(hp:∀x,0<f x)(r:C n)(x:B)(q:X):
    inner ℝ (momentum f r (unpack x)) q=
      up (f ∘ unpack) (coord (bodyRow r) q) (body (bodyRow r) q) (r (some (Fin.last n)) • q) x:=by
  let a:=bodyRow r
  let b:=r (some (Fin.last n))
  have he:(fun j=>r (some j))=Fin.snoc a b:=by
    funext j;induction j using Fin.lastCases with
    | last=>rw [Fin.snoc_last]
    | cast j=>rw [Fin.snoc_castSucc];rfl
  have hh:pack (unpack x)=x:=(equiv d n).apply_symm_apply x
  have hs(j:Fin n):peek j.castSucc (unpack x)=x.1.2 j:=congrArg (fun w:B=>w.1.2 j) hh
  have hl:peek (Fin.last n) (unpack x)=x.2:=congrArg Prod.snd hh
  have hd:=((hf.log (fun z=>(hp z).ne')).differentiable (by norm_num) (unpack x)).hasFDerivAt.comp x
    (equiv d n).symm.hasFDerivAt
  have hlog:fderiv ℝ (Real.log ∘ (f ∘ unpack)) x (body a q,b • q)=
      absScore f (unpack x) ((0:X),lift (Fin.snoc a b) q):=by
    change fderiv ℝ ((fun z=>Real.log (f z)) ∘ unpack) x _=_
    rw [hd.fderiv]
    change fderiv ℝ (Real.log ∘ f) (unpack x) (unpack ((0,fun j=>a j • q),b • q))=_
    rw [unpack_direction];rfl
  have hj (j : Fin (n+1)) : r (some j)=Fin.snoc (α:=fun _ : Fin (n+1)=>ℝ) a b j := congrFun he j
  rw [momentum_test,raw,direction,physical_bank,he,←hlog,inner_sum,Fin.sum_univ_castSucc]
  simp only [hj,Fin.snoc_castSucc,Fin.snoc_last,hs,hl,real_inner_smul_right]
  unfold up coord
  simp_rw [real_inner_smul_right]
  dsimp only [a,b]
  simp_rw [real_inner_comm q]
  ring

theorem inner_act (r:C n)(η:Fin n→ℝ):
    inner ℝ r (act η)=coefficient (bodyRow r) η+r (some (Fin.last n))*rho η:=by
  rw [PiLp.inner_apply,Fintype.sum_option,Fin.sum_univ_castSucc]
  change inner ℝ (r none) (0:ℝ)+((∑i:Fin n,inner ℝ (r (some i.castSucc)) _)+_)=_
  simp only [inner_zero_right,zero_add,Real.inner_apply]
  unfold coefficient
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    change r (some i.castSucc)*ColdStartV13.VisitSubarrayCoordinates.spareCompletion η i.castSucc=_
    rw [ColdStartV13.VisitSubarrayCoordinates.spareCompletion,Fin.snoc_castSucc];rfl

theorem tested (f:S→ℝ)(hf:ContDiff ℝ 2 f)(hp:∀x,0<f x)(η:Fin n→ℝ)
    (hm:∑i,(η i)^2≤1/128)(r:C n)(x:B)(q:X):
    inner ℝ (momentum f r (unpack x)-
      inner ℝ r (act η) • momentum f (ldir η) (unpack x)) q=
      transverse (f ∘ unpack) (bodyRow r) η (rho η) q x:=by
  rw [inner_sub_left,real_inner_smul_left,tested_momentum f hf hp,
    VisitStackAuxiliaryBPOldZScore.actual f hf hp η,inner_act]
  let a:=bodyRow r
  let b:=r (some (Fin.last n))
  let c:= -coefficient a η / rho η
  let F:=fderiv ℝ (Real.log ∘ (f ∘ unpack)) x
  have split (v:ℝ):F (body a q,v • q)=F (body a q,(0:X))+v*(F (0,q)):=by
    rw [show (body a q,v • q)=((body a q,(0:X)):B)+v • (0,q) by simp]
    rw [map_add,map_smul,smul_eq_mul]
  change (F (body a q,b • q)+coord a q x.1+inner ℝ x.2 (b • q))-
    (coefficient a η+b*rho η)*((rho η)⁻¹*(F (0,q)+inner ℝ x.2 q))=
      F (body a q,c • q)+coord a q x.1+inner ℝ x.2 (c • q)
  rw [split,split,real_inner_smul_right,real_inner_smul_right]
  dsimp only [c]
  field_simp [(rho_price η hm).1.ne']
  ring

/-- The actual simultaneous old field, with no new choice of row scores. -/
theorem tensor (f:S→ℝ)(hf:ContDiff ℝ 2 f)(hp:∀x,0<f x)(η:Fin n→ℝ)
    (hm:∑i,(η i)^2≤1/128)(r:C n)(y:S):
    let Z:=fun t:C n=>momentum f t y-inner ℝ t (act η) • momentum f (ldir η) y
    (ColdStartV13.VisitTerminalComplementLift.lift r).adjoint
      (V0903ClockBodyTensor.pack fun i=>Z (VisitTerminalPaddedFrame.init i))=Z r:=by
  intro Z
  rw [V0903ClockBodyTensor.read]
  apply ext_inner_right ℝ
  intro q
  let x:=pack y
  have h (t:C n):inner ℝ (Z t) q=transverse (f ∘ unpack) (bodyRow t) η (rho η) q x:=by
    have u:=tested f hf hp η hm t x q
    have e:unpack x=y:=(equiv d n).left_inv y
    simpa only [e] using u
  have b (i:Fin n):bodyRow (VisitTerminalPaddedFrame.init i)=Pi.single i 1:=by
    funext j
    simp [bodyRow,VisitTerminalPaddedFrame.init,VisitTerminalPaddedFrame.ax,PiLp.single_apply,Pi.single_apply]
  rw [sum_inner,h r,V0903ClockTransverseRows.basis_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_left,h,b];rfl

end
end ColdStartV13.V0903ClockOriginalTransverse
#assert_standard_axioms ColdStartV13.V0903ClockOriginalTransverse.tested
#assert_standard_axioms ColdStartV13.V0903ClockOriginalTransverse.tensor
