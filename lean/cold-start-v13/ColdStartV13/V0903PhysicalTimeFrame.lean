import ColdStartV13.VisitTerminalPaddedFrame
import Mathlib.Analysis.Calculus.ContDiff.WithLp

namespace ColdStartV13.V0903PhysicalTimeFrame
open Real WithLp InnerProductSpace ContinuousLinearMap MeasureTheory Filter
open ColdStartV13.VisitTerminalPaddedFrame
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion spareCompletion_unit)
open scoped Topology
noncomputable section

private theorem frame {m : ℕ} (a : Fin m→ℝ) (i : Fin m)
    (hm : ∑j,(a j)^2≤1) :
    inner ℝ (act a) (act a)=1 ∧ inner ℝ (act a) (ncol a i)=0 := by
  have hE : inner ℝ (act a) (act a)=1 := by
    rw [PiLp.inner_apply,Fintype.sum_option]
    change inner ℝ (0:ℝ) 0+∑j,inner ℝ (spareCompletion a j) (spareCompletion a j)=1
    simpa [Real.inner_apply,←pow_two] using spareCompletion_unit a hm
  have hG : inner ℝ (act a) (gs m)=0 :=
    (real_inner_comm _ _).trans (axread none (act a))
  have hI : inner ℝ (act a) (init i)=a i := by
    rw [real_inner_comm (init i) (act a),init,axread]
    change spareCompletion a i.castSucc = a i
    exact Fin.snoc_castSucc _ _ i
  refine ⟨hE,?_⟩
  simp only [ncol,inner_sub_right,real_inner_smul_right,inner_add_right,hE,hG,hI]
  ring

/-- The literal spare square root and both reading axes are differentiable even
when the schedule is on a compact-box face: only the strict spare gap, not
an arbitrarily postulated differentiable-frame field, is needed. -/
theorem jets {m : ℕ} (η : ℝ→Fin m→ℝ) (i : Fin m) {s : ℝ}
    (hη : ∀ j,DifferentiableAt ℝ (fun t=>η t j) s)
    (hm : ∑j,(η s j)^2<1) :
    let e := fun t=>act (η t)
    let n := fun t=>ncol (η t) i
    DifferentiableAt ℝ e s ∧ DifferentiableAt ℝ n s ∧
    inner ℝ (e s) (deriv e s)+inner ℝ (deriv e s) (e s)=0 ∧
    inner ℝ (e s) (deriv n s)+inner ℝ (deriv e s) (n s)=0 := by
  intro e n
  let M := fun t=>∑j,(η t j)^2
  have hM : DifferentiableAt ℝ M s := DifferentiableAt.fun_sum (fun j _=>(hη j).pow 2)
  have he : DifferentiableAt ℝ e s := by
    apply (differentiableAt_piLp 2).2
    intro j
    cases j with
    | none => exact differentiableAt_const _
    | some j =>
      induction j using Fin.lastCases with
      | last =>
        change DifferentiableAt ℝ (fun t=>spareCompletion (η t) (Fin.last m)) s
        simp only [spareCompletion,Fin.snoc_last]
        exact (differentiableAt_const (1:ℝ) |>.sub hM).sqrt (by change (1-∑j,(η s j)^2)≠0; exact (sub_pos.mpr hm).ne')
      | cast j =>
        change DifferentiableAt ℝ (fun t=>spareCompletion (η t) j.castSucc) s
        simpa only [spareCompletion,Fin.snoc_castSucc] using hη j
  have hn : DifferentiableAt ℝ n s :=
    ((hη i).smul (he.add_const (gs m))).sub_const (init i)
  have neigh : ∀ᶠ t in 𝓝 s, M t<1 := hM.continuousAt.eventually_lt (by fun_prop) hm
  have hu : HasDerivAt (fun t=>inner ℝ (e t) (e t)) 0 s :=
    (hasDerivAt_const s (1:ℝ)).congr_of_eventuallyEq
      (neigh.mono fun t ht=>(frame (η t) i ht.le).1)
  have ho : HasDerivAt (fun t=>inner ℝ (e t) (n t)) 0 s :=
    (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
      (neigh.mono fun t ht=>(frame (η t) i ht.le).2)
  exact ⟨he,hn,(he.hasDerivAt.inner ℝ he.hasDerivAt).unique hu,
    (he.hasDerivAt.inner ℝ hn.hasDerivAt).unique ho⟩

/-- All four entries of the skew frame derivative on the physical
normalized rows; the off-diagonal entries do not generally vanish. -/
theorem actual_skew {m : ℕ} (η : ℝ→Fin m→ℝ) (i : Fin m) {s : ℝ}
    (hη : ∀j,DifferentiableAt ℝ (fun t=>η t j) s) (hm : ∑j,(η s j)^2<1) :
    let e := fun t=>act (η t)
    let n := fun t=>ncol (η t) i
    inner ℝ (n s) (deriv n s)=0 ∧ inner ℝ (e s) (deriv e s)=0 ∧
      inner ℝ (e s) (deriv n s)+inner ℝ (n s) (deriv e s)=0 := by
  intro e n
  obtain ⟨he,hn,hU,hX⟩ := jets η i hη hm
  change DifferentiableAt ℝ n s at hn
  have M : ContinuousAt (fun t=>∑j,(η t j)^2) s := (DifferentiableAt.fun_sum (fun j _=>(hη j).pow 2)).continuousAt
  have full (t) (h : ∑j,(η t j)^2≤1) : inner ℝ (n t) (n t)=1 := by
    let a := η t
    have ha := (frame a i h).1
    have hG : inner ℝ (act a) (gs m)=0 := (real_inner_comm _ _).trans (axread none (act a))
    have hI : inner ℝ (act a) (init i)=a i := by rw [real_inner_comm (init i) (act a),init,axread]; change spareCompletion a i.castSucc=a i; exact Fin.snoc_castSucc _ _ i
    change inner ℝ (ncol a i) (ncol a i)=1
    simp only [ncol,inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,ha,hG,hI,
      (real_inner_comm (act a) (gs m)).trans hG,(real_inner_comm (act a) (init i)).trans hI]
    simp only [gs,init,axes]
    simp; ring
  have constNorm : HasDerivAt (fun t=>inner ℝ (n t) (n t)) 0 s :=
    (hasDerivAt_const s (1:ℝ)).congr_of_eventuallyEq ((M.eventually_lt continuousAt_const hm).mono fun t ht=>full t ht.le)
  have hn0 := (hn.hasDerivAt.inner ℝ hn.hasDerivAt).unique constNorm
  change inner ℝ (n s) (deriv n s)+inner ℝ (deriv n s) (n s)=0 at hn0
  change inner ℝ (e s) (deriv e s)+inner ℝ (deriv e s) (e s)=0 at hU
  change inner ℝ (e s) (deriv n s)+inner ℝ (deriv e s) (n s)=0 at hX
  rw [real_inner_comm (n s) (deriv n s)] at hn0
  rw [real_inner_comm (e s) (deriv e s)] at hU
  rw [real_inner_comm (n s) (deriv e s)] at hX
  exact ⟨by linarith only [hn0],by linarith only [hU],hX⟩

variable {m : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Specialize both time derivatives to the same original normalized padded
column and selected impulse. The large longitudinal score z cancels pointwise
in the actual two-read velocity, leaving only R and E. The unchanged independent
last Gaussian adds no time velocity. No material sample trajectories or
assumption that Λe is constant enter. -/
theorem original (a : Fin m→ℝ) (i : Fin m) {s : ℝ} (hs : s≠0)
    (hm : ∑j,(a j)^2≤1/128) (β : ℝ) (z : H) (R E : C m→L[ℝ]H) :
    let η := fun t j=>(t/s)*a j
    let e := fun t=>act (η t)
    let n := fun t=>ncol (η t) i
    let B := (innerSL ℝ (e s)).smulRight z+E
    let V := (innerSL ℝ (deriv e s)).smulRight z+R
    e s=act a ∧ n s=ncol a i ∧
      (V (n s)+B (deriv n s),β • (V (e s)+B (deriv e s))) =
        (R (n s)+E (deriv n s),β • (R (e s)+E (deriv e s))) := by
  intro η e n B V
  have hη : η s=a := funext (fun j=>by dsimp [η]; rw [div_self hs,one_mul])
  have hlt : ∑j,(η s j)^2<1 := by rw [hη]; linarith
  have h := jets η i (s:=s) (fun j=>by dsimp [η]; fun_prop) hlt
  change _ ∧ _ ∧ inner ℝ (e s) (deriv e s)+inner ℝ (deriv e s) (e s)=0 ∧
    inner ℝ (e s) (deriv n s)+inner ℝ (deriv e s) (n s)=0 at h
  obtain ⟨_,_,hu,ho⟩ := h
  refine ⟨congrArg act hη,congrArg (fun w=>ncol w i) hη,?_⟩
  have eq (t v : C m) (heq : inner ℝ (e s) v+inner ℝ (deriv e s) t=0) :
      V t+B v=R t+E v := by
    change (inner ℝ (deriv e s) t • z+R t)+(inner ℝ (e s) v • z+E v)=_
    calc
      _=(inner ℝ (e s) v+inner ℝ (deriv e s) t) • z+(R t+E v) := by rw [add_smul]; abel
      _=_ := by rw [heq,zero_smul,zero_add]
  rw [eq _ _ ho,eq _ _ hu]

end
end ColdStartV13.V0903PhysicalTimeFrame
#print axioms ColdStartV13.V0903PhysicalTimeFrame.original
