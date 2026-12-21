import ColdStartV13.VisitTerminalBetaFullNativeB0Law
import ColdStartV13.VisitTerminalBetaFlatWeakScore

namespace ColdStartV13.VisitTerminalBetaPackedOldMarks
open Real WithLp ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitTerminalComplementLift (vec lift)
open ColdStartV13.VisitTerminalBPPaddedMomentum (New)
open ColdStartV13.VisitTerminalBetaFullNativeB0Law (X S)
open ColdStartV13.VisitTerminalBetaFlatWeakFrame (Tape dir line)
open ColdStartV13.VisitTerminalBetaFlatWeakScore (source)
open ColdStartV13.VisitComplementDensity (pairDensity stdDensity_contDiff stdDensity_pos)
noncomputable section
variable {m d : ℕ}

def old (r : vec (Option (Fin (m+1)))) : vec (Fin (m+1)) :=
  toLp 2 (fun i=>r (some i))

theorem packed_column (r : vec (Option (Fin (m+1)))) (q : X d) :
    ColdStartV13.VisitTerminalBPPaddedMomentum.pack m d (toLp 2 (lift (old r) q,r none • q))=
      lift r q := by
  ext i
  rcases i with ⟨i,j⟩
  cases i <;> rfl

private theorem packed_source_line (r : vec (Option (Fin (m+1)))) (z : S m d×X d) :
    (lift (J:=Fin d) r).adjoint ((ColdStartV13.VisitTerminalBetaFullNativeB0Law.pack m d) z).2 =
      line (old r,r none) z := by
  apply ext_inner_left ℝ
  intro q
  have hA := (lift (J:=Fin d) r).adjoint_inner_right q
    ((ColdStartV13.VisitTerminalBetaFullNativeB0Law.pack m d) z).2
  rw [hA]
  change inner ℝ (lift r q)
    (ColdStartV13.VisitTerminalBPPaddedMomentum.pack m d (toLp 2 (z.1.2,z.2))) =
    inner ℝ q ((lift (old r)).adjoint z.1.2+r none • z.2)
  rw [←packed_column r q,LinearIsometryEquiv.inner_map_map,WithLp.prod_inner_apply]
  change inner ℝ (lift (old r) q) z.1.2+inner ℝ (r none • q) z.2 =
    inner ℝ q ((lift (old r)).adjoint z.1.2+r none • z.2)
  have hB := (lift (J:=Fin d) (old r)).adjoint_inner_right q z.1.2
  rw [inner_add_right,hB,real_inner_smul_left,real_inner_smul_right]

/-- The original packed signed old row equals the original terminal
mark before adding G₀: its fresh Gaussian derivative and score
cancel exactly through the physical Option-label padding. This works
for both l and e−l, and no approximate score version is chosen. -/
theorem actual (f : S m d→ℝ) (hf : ContDiff ℝ 1 f) (hf₀ : ∀x,0<f x)
    {c : ℝ} (hc : 0<c) (z : S m d×X d) (G : X d)
    (r : vec (Option (Fin (m+1)))) (q : X d) :
    let P := ColdStartV13.VisitTerminalBetaFullNativeB0Law.pack m d
    let g := fun x : X d×New m d=>pairDensity f (P.symm x)*c
    source g (P z,G) r q=source f z (old r) q := by
  intro P g
  let K : S m d×X d→ℝ := log ∘ pairDensity f
  have hP : Differentiable ℝ (pairDensity (E:=X d) f) :=
    (hf.differentiable_one.comp differentiable_fst).mul
      ((stdDensity_contDiff.differentiable (by norm_num)).comp differentiable_snd)
  have hK : Differentiable ℝ K := hP.log (fun x=>
    (mul_pos (hf₀ x.1) (stdDensity_pos x.2)).ne')
  have hEq : log ∘ g=(K ∘ P.symm)+fun _=>log c := by
    funext x
    exact log_mul (mul_pos (hf₀ (P.symm x).1) (stdDensity_pos (P.symm x).2)).ne' hc.ne'
  have hd : fderiv ℝ (log ∘ g) (P z)=
      (fderiv ℝ K z).comp P.symm.toContinuousLinearMap := by
    rw [hEq,(((hK (P.symm (P z))).hasFDerivAt.comp (P z)
      P.symm.hasFDerivAt).add (hasFDerivAt_const (log c) (P z))).fderiv]
    simp only [add_zero,P.symm_apply_apply]
  have hC : P (dir (old r,r none) q)=(0,lift r q) := by
    apply Prod.ext
    · rfl
    · exact packed_column r q
  change fderiv ℝ (log ∘ g) (P z) (0,lift r q)+
    inner ℝ q ((lift r).adjoint (P z).2)=_
  have hLine : (lift (J:=Fin d) r).adjoint (P z).2 = line (old r,r none) z :=
    packed_source_line r z
  rw [hd,←hC]
  change fderiv ℝ K z (P.symm (P (dir (old r,r none) q))) +
    inner ℝ q ((lift r).adjoint (P z).2) = _
  rw [P.symm_apply_apply,hLine]
  exact VisitTerminalBetaFlatWeakScore.cancel f hf.differentiable_one hf₀ z (old r,r none) q

end
end ColdStartV13.VisitTerminalBetaPackedOldMarks
#print axioms ColdStartV13.VisitTerminalBetaPackedOldMarks.actual
