import ColdStartV13.FreshIdealRow
import ColdStartV13.FreshIdealPrimitives
import ColdStartV13.FreshIdealAngular
import ColdStartV13.FreshCubeResidual
import ColdStartV13.GainActualForwardClock

/-! The exact pointwise row of the v13 graded signed force cube.
All six primitives use the same true skew/ordered gain read. -/
namespace ColdStartV13.FreshIdealRow
open Set MeasureTheory InnerProductSpace
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients ColdStartV13.Quadrature
open ColdStartV13.GainAngleFlow ColdStartV13.GainAngleRead
open ColdStartV13.FreshIdealAngular ColdStartV13.FreshIdealPrimitives
open ColdStartV13.FreshCubeResidual ColdStartV13.FreshReadoutLoss
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 520000 in
/-- Direct pointwise identification of the true six-primitive ideal row.
The two clock inputs are the original first clock identity and second
skew ODE; the horizontal and vertical integrals are independently
recovered from the actual ordered gain ODE. -/
theorem ordered_signed_row {p : ℕ} {r R L δ s e b : ℝ}
    (hr : 0<r) (hR : 0<R) (hR1 : R≤1/2)
    (hS : s=ColdStartV13.VisitShift.endpoint R) (hsb : s<b)
    (he : 0<e) (heb : e<b) (hDisk : s^2+e^2<1) (hψ : 0<R^2/L)
    (hTilt : ∀ z∈Icc (0:ℝ) 1, |tilt R L z|≤e)
    (A : ℝ→ℝ→E→E→E) (f : ℝ→E→E)
    (hA : ContDiffOn ℝ 1 (fun q : AngleState E => A q.1 q.2.1 q.2.2.1 q.2.2.2)
      (Ioo (-b) b ×ˢ (univ : Set (ℝ×(E×E)))))
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set E)))
    (hA₀ : ∀ θ x w, A 0 θ x w=w)
    (hDt : ∀ t∈Ioo (-b) b, ∀ θ, |θ|≤e → ∀ x w,
      HasDerivAt (fun y => A y θ x w)
        (-r • f (r*Real.sqrt (1-t^2-θ^2)) (x+(r*t) • A t θ x w)) t)
    (x : E) (W G : ℝ→E) (hW : ContinuousOn W (Icc (0:ℝ) 1))
    {u v z : ℝ} (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    let C := fun j => A s 0 x (W j)
    let Q := fun j t θ => orderedForce A f r x (W j) (G j) t θ
    let F := fun j k y => Q j (time p R k) (tilt R L y)
    let Fz := fun j k y => deriv (F j k) y
    let t := time p R v
    let θ := tilt R L z
    let Y := shiftedCenter A r x (G u) θ+(r*t) • orderedRead A r x (W u) (G u) t θ
    C u=C 0+δ • (∫ j in (0:ℝ)..u, deriv (fun α => ∫ t in (0:ℝ)..s, Q j t α) 0) →
    (∀ j∈Icc (0:ℝ) 1, HasDerivAt G (δ • (f r x-f (r*R) (x+(r*s) • C j))) j) →
    Y=centerFromPrim r t θ δ (R^2/L) x (W 0) (G 0) (primitives p R F Fz u v z) ∧
    f (r*Real.sqrt (1-t^2-θ^2)) Y = F u v z := by
  intro C Q F Fz t θ Y hClock hG'
  let ψ := R^2/L
  have hsq : 0<1-R^2 := by nlinarith
  have hs : 0<s := by rw [hS]; exact Real.sqrt_pos.mpr hsq
  have hsx : s^2=1-R^2 := by rw [hS,ColdStartV13.VisitShift.endpoint,Real.sq_sqrt hsq.le]
  have hb : 0<b := hs.trans hsb
  have hb0 : (0:ℝ)∈Ioo (-b) b := ⟨by linarith,hb⟩
  have hsr : Real.sqrt (1-s^2)=R := by rw [hsx,sub_sub_cancel,Real.sqrt_sq hR.le]
  have h0 : (0:ℝ)∈Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hmid : tilt R L (1/2)=0 := by simp [tilt]
  have hT1 : time p R 1=s := (time_one p R).trans hS.symm
  have htI (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : time p R y∈Icc 0 s := by rw [hS]; exact time_bounds p R hy.1 hy.2
  let O := (Ioo (-b) b ×ˢ Ioo (-b) b) ∩ {q : ℝ×ℝ | 0<1-q.2^2-q.1^2}
  have hRect (a t : ℝ) (ha : |a|≤e) (ht : t∈Icc 0 s) : (a,t)∈O := by
    have hAb := abs_le.mp ha
    have ha2 : a^2≤e^2 := by rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) ha _
    have ht2 : t^2≤s^2 := pow_le_pow_left₀ ht.1 ht.2 _
    exact ⟨⟨⟨by linarith [hAb.1],hAb.2.trans_lt heb⟩,⟨by linarith [ht.1],ht.2.trans_lt hsb⟩⟩,
      by change 0<1-t^2-a^2; linarith⟩
  have hQ (j : ℝ) : ContinuousOn (fun q : ℝ×ℝ => Q j q.2 q.1) O :=
    (ordered_joint_contDiff A f hr hb hA hf x (W j) (G j)).2.continuousOn
  have hTime : Continuous (time p R) :=
    continuous_iff_continuousAt.mpr (fun y => (grade_deriv p R y).continuousAt)
  have hTiltC : Continuous (tilt R L) := by
    unfold tilt
    exact continuous_const.mul (continuous_const.sub continuous_id)
  have hHor (j a : ℝ) (ha : |a|≤e) :
      ContinuousOn (fun y => Q j (time p R y) a) (Icc (0:ℝ) 1) := by
    have hMap : Continuous (fun y : ℝ => (a,time p R y)) := continuous_const.prodMk hTime
    have hMaps : MapsTo (fun y : ℝ => (a,time p R y)) (Icc (0:ℝ) 1) O :=
      fun y hy => hRect a (time p R y) ha (htI y hy)
    refine ((hQ j).comp hMap.continuousOn hMaps).congr ?_
    intro y _
    rfl
  have hVer :
      ContinuousOn (fun y => Q u 0 (tilt R L y)) (Icc (0:ℝ) 1) := by
    have hMap : Continuous (fun y : ℝ => (tilt R L y,(0:ℝ))) := hTiltC.prodMk continuous_const
    have hMaps : MapsTo (fun y : ℝ => (tilt R L y,(0:ℝ))) (Icc (0:ℝ) 1) O :=
      fun y hy => hRect (tilt R L y) 0 (hTilt y hy) ⟨le_rfl,hs.le⟩
    refine ((hQ u).comp hMap.continuousOn hMaps).congr ?_
    intro y _
    rfl
  have hAxis (j : ℝ) : C j=W j-r •
      (∫ y in (0:ℝ)..1, gradeWeight p R y • F j y (1/2)) := by
    have h := horizontal_graded_read p R hS hs hsb A f hA₀ hDt x (W j) (G j)
      (show |(0:ℝ)|≤e by simpa using he.le) h1 (hHor j 0 (by simpa using he.le))
    simpa only [hT1,C,F,Q,hmid,orderedRead,shiftedCenter,mul_zero,zero_smul,add_zero] using h
  have hGrade : C 0=W 0-r • (∫ j in (0:ℝ)..s, Q 0 j 0) := by
    have hG := intervalIntegral.integral_deriv_smul_comp'
      (fun (y : ℝ) (_ : y∈uIcc (0:ℝ) 1) => grade_deriv p R y) (grade_cont p R).continuousOn
      (show ContinuousOn (fun j => Q 0 j 0) (time p R '' uIcc (0:ℝ) 1) from by
        refine ((hQ 0).comp (by fun_prop : ContinuousOn (fun t : ℝ => ((0:ℝ),t)) (Icc 0 s))
          (fun t ht => hRect 0 t (by simpa using he.le) ht)).mono ?_
        rintro _ ⟨y,hy,rfl⟩
        rw [uIcc_of_le zero_le_one] at hy
        exact htI y hy)
    have hG' : (∫ y in (0:ℝ)..1, gradeWeight p R y • F 0 y (1/2)) =
        ∫ j in (0:ℝ)..s, Q 0 j 0 := by
      simpa only [Function.comp_apply,F,hmid,time_zero,hT1] using hG
    rw [hAxis 0,hG']
  have hAngle := ordered_ideal_angular_clock (p:=p) hr hb hs.le hsb he heb hDisk hS hψ.ne'
    A f hA hf x W G hGrade hClock
  have hC : C u=W 0-r • (∫ y in (0:ℝ)..1, gradeWeight p R y • F 0 y (1/2)) -
      (δ/ψ) • (∫ j in (0:ℝ)..u, ∫ y in (0:ℝ)..1, gradeWeight p R y • Fz j y (1/2)) := by
    simpa only [F,Fz,Q,ψ,hmid] using hAngle
  have hStart (j : ℝ) : F j 0 (1/2)=f r x := by
    change Q j (time p R 0) (tilt R L (1/2)) = _
    rw [time_zero,hmid]
    simp [Q,orderedForce,shiftedCenter]
  have hOut (j : ℝ) : F j 1 (1/2)=f (r*R) (x+(r*s) • C j) := by
    change Q j (time p R 1) (tilt R L (1/2)) = _
    rw [hT1,hmid]
    simp [Q,orderedForce,shiftedCenter,orderedRead,C,hsr]
  have hCc : ContinuousOn C (Icc (0:ℝ) 1) :=
    hA.continuousOn.comp (continuous_const.continuousOn.prodMk
      (continuous_const.continuousOn.prodMk (continuous_const.continuousOn.prodMk hW)))
      (fun _ _ => ⟨⟨by linarith,hsb⟩,mem_univ _⟩)
  have hOutc : ContinuousOn (fun j => F j 1 (1/2)) (Icc (0:ℝ) 1) := by
    simp_rw [hOut]
    exact hf.continuousOn.comp (continuous_const.continuousOn.prodMk
      (continuous_const.continuousOn.add (hCc.const_smul (r*s))))
      (fun _ _ => ⟨mul_pos hr hR,mem_univ _⟩)
  have hI : Icc (0:ℝ) u ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hu.2
  have hG : G u=G 0+δ • ((∫ j in (0:ℝ)..u, F j 0 (1/2))-
      (∫ j in (0:ℝ)..u, F j 1 (1/2))) := by
    have hh (j : ℝ) (hj : j∈Icc (0:ℝ) u) :
        HasDerivAt G (δ • (F j 0 (1/2)-F j 1 (1/2))) j := by
      simpa only [hStart,hOut] using hG' j (hI hj)
    have hIn : IntervalIntegrable (fun j => F j 0 (1/2)) volume 0 u := by
      simp_rw [hStart]
      exact intervalIntegrable_const
    have hOuti : IntervalIntegrable (fun j => F j 1 (1/2)) volume 0 u :=
      (hOutc.mono hI).intervalIntegrable_of_Icc hu.1
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1
      (fun j hj => (hh j hj).continuousAt.continuousWithinAt)
      (fun j hj => hh j (Ioo_subset_Icc_self hj)) ((hIn.sub hOuti).smul δ)
    rw [intervalIntegral.integral_smul,intervalIntegral.integral_sub hIn hOuti] at hi
    exact eq_add_of_sub_eq' hi.symm
  have hΘ : |θ|≤e := hTilt z hz
  have hHoriz :=
    horizontal_graded_read p R hS hs hsb A f hA₀ hDt x (W u) (G u) hΘ hv (hHor u θ hΘ)
  have hVert := vertical_graded_read A f hA₀ hDt he.le x (W u) (G u) hz
    (fun y hy => (hRect _ 0 (hTilt y hy) ⟨le_rfl,hs.le⟩).1.1) hVer
  have hV : A θ 0 x (G u)=G u+(r*ψ) •
      ((∫ y in (0:ℝ)..z, F u 0 y)-(∫ y in (0:ℝ)..(1/2), F u 0 y)) := by
    simpa only [ψ,θ,F,Q,time_zero] using hVert
  have hH : orderedRead A r x (W u) (G u) t θ =
      W u-r • (∫ y in (0:ℝ)..v, gradeWeight p R y • F u y z) := hHoriz
  constructor
  · exact signed_row_algebra r t θ δ ψ x (W 0) (G 0) (W u) (G u) (C u)
      (orderedRead A r x (W u) (G u) t θ) (A θ 0 x (G u)) (primitives p R F Fz u v z)
      (hAxis u) hC hG hH hV
  · rfl

end
end ColdStartV13.FreshIdealRow

#print axioms ColdStartV13.FreshIdealRow.ordered_signed_row
