import ColdStartV13.VisitCoefficients
import ColdStartV13.GainAngleRead

/-! Exact graded continuous primitives on the two original gain legs.
The primitive is a calculus identity, not an approximation hypothesis
or a high-order analytic derivative estimate. -/
namespace ColdStartV13.FreshIdealPrimitives
open Set MeasureTheory InnerProductSpace
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients ColdStartV13.GainAngleRead
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Horizontal exact gain on the graded chart. This is the continuous
counterpart of the implemented r·dRow readout. -/
theorem horizontal_graded_read (p : ℕ) (R : ℝ) {r s e b : ℝ} (hS : s=ColdStartV13.VisitShift.endpoint R)
    (hs : 0<s) (hsb : s<b) (A : ℝ→ℝ→E→E→E) (f : ℝ→E→E)
    (hA₀ : ∀ θ x w, A 0 θ x w=w)
    (hDt : ∀ t∈Ioo (-b) b, ∀ θ, |θ|≤e → ∀ x w,
      HasDerivAt (fun u => A u θ x w)
        (-r • f (r*Real.sqrt (1-t^2-θ^2)) (x+(r*t) • A t θ x w)) t)
    (x w g : E) {θ v : ℝ} (hθ : |θ|≤e) (hv : v∈Icc (0:ℝ) 1)
    (hF : ContinuousOn (fun y => orderedForce A f r x w g (time p R y) θ) (Icc (0:ℝ) 1)) :
    orderedRead A r x w g (time p R v) θ =
      w-r • (∫ y in (0:ℝ)..v, gradeWeight p R y • orderedForce A f r x w g (time p R y) θ) := by
  let X := shiftedCenter A r x g θ
  let W := fun y => orderedRead A r x w g (time p R y) θ
  let Q := fun y => orderedForce A f r x w g (time p R y) θ
  have ht (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : time p R y∈Ioo (-b) b := by
    have h := time_bounds p R hy.1 hy.2
    rw [← hS] at h
    exact ⟨by linarith only [h.1,hs,hsb],h.2.trans_lt hsb⟩
  have hDW (y : ℝ) (hy : y∈Icc (0:ℝ) 1) :
      HasDerivAt W (-r • (gradeWeight p R y • Q y)) y := by
    have h := (hDt (time p R y) (ht y hy) θ hθ X w).scomp y (grade_deriv p R y)
    simpa only [W,Q,orderedRead,orderedForce,X,Function.comp_def,smul_smul,
      mul_comm (gradeWeight p R y)] using h
  have hSub : Icc (0:ℝ) v ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hv.2
  have hCont : ContinuousOn W (Icc (0:ℝ) v) := fun y hy =>
    (hDW y (hSub hy)).continuousAt.continuousWithinAt
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv.1 hCont
    (fun y hy => hDW y (hSub (Ioo_subset_Icc_self hy)))
    (((grade_cont p R).continuousOn.smul (hF.mono hSub)).intervalIntegrable_of_Icc hv.1 |>.smul (-r))
  rw [intervalIntegral.integral_smul] at hI
  have h0 : W 0=w := by unfold W orderedRead; rw [time_zero,hA₀]
  rw [h0] at hI
  change W v = w-r • _
  rw [neg_smul] at hI
  exact (eq_add_of_sub_eq' hI.symm).trans (by abel)

/-- Vertical exact gain uses the same force at horizontal gain zero.
The sign is fixed by θ(z)=ψ(1/2−z); this is the exact source zRow
primitive, including z below the midpoint. -/
theorem vertical_graded_read {R L r b e : ℝ} (A : ℝ→ℝ→E→E→E) (f : ℝ→E→E)
    (hA₀ : ∀ θ x w, A 0 θ x w=w)
    (hDt : ∀ t∈Ioo (-b) b, ∀ θ, |θ|≤e → ∀ x w,
      HasDerivAt (fun u => A u θ x w)
        (-r • f (r*Real.sqrt (1-t^2-θ^2)) (x+(r*t) • A t θ x w)) t)
    (he : 0≤e) (x w g : E) {z : ℝ} (hz : z∈Icc (0:ℝ) 1)
    (hθ : ∀ y∈Icc (0:ℝ) 1, tilt R L y∈Ioo (-b) b)
    (hF : ContinuousOn (fun y => orderedForce A f r x w g 0 (tilt R L y)) (Icc (0:ℝ) 1)) :
    A (tilt R L z) 0 x g = g+(r*(R^2/L)) •
      ((∫ y in (0:ℝ)..z, orderedForce A f r x w g 0 (tilt R L y))-
        (∫ y in (0:ℝ)..(1/2), orderedForce A f r x w g 0 (tilt R L y))) := by
  let ψ := R^2/L
  let Q := fun y => orderedForce A f r x w g 0 (tilt R L y)
  let G := fun y => A (tilt R L y) 0 x g
  have hmid : (1/2:ℝ)∈Icc (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have hF0 (y : ℝ) : Q y = f (r*Real.sqrt (1-(tilt R L y)^2)) (x+(r*(tilt R L y)) • G y) := by
    simp [Q,G,orderedForce,shiftedCenter]
  have hDG (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : HasDerivAt G ((r*ψ) • Q y) y := by
    have hTilt : HasDerivAt (tilt R L) (-ψ) y := by
      unfold tilt ψ
      simpa using ((hasDerivAt_const y (1/2:ℝ)).sub (hasDerivAt_id y)).const_mul (R^2/L)
    have h := (hDt _ (hθ y hy) 0 (by simpa using he) x g).scomp y hTilt
    change HasDerivAt G ((-ψ) • (-r • f (r*Real.sqrt (1-(tilt R L y)^2-0^2))
      (x+(r*tilt R L y) • G y))) y at h
    rw [hF0]
    simpa only [zero_pow (by norm_num : (2:ℕ)≠0),sub_zero,smul_smul,neg_mul_neg,mul_comm ψ r] using h
  have FTC (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      ((r*ψ) • ∫ y in (0:ℝ)..t, Q y)=G t-G 0 := by
    have hSub : Icc (0:ℝ) t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right ht.2
    have hCont : ContinuousOn G (Icc (0:ℝ) t) := fun y hy =>
      (hDG y (hSub hy)).continuousAt.continuousWithinAt
    rw [← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hCont
      (fun y hy => hDG y (hSub (Ioo_subset_Icc_self hy))) ((hF.mono hSub).intervalIntegrable_of_Icc ht.1 |>.smul _)
  change G z = g+(r*ψ) • ((∫ y in (0:ℝ)..z, Q y)-(∫ y in (0:ℝ)..(1/2), Q y))
  have h0 : G (1/2)=g := by unfold G tilt; rw [sub_self,mul_zero,hA₀]
  rw [smul_sub,FTC z hz,FTC (1/2) hmid,h0]
  abel

end
end ColdStartV13.FreshIdealPrimitives

#print axioms ColdStartV13.FreshIdealPrimitives.horizontal_graded_read
#print axioms ColdStartV13.FreshIdealPrimitives.vertical_graded_read
