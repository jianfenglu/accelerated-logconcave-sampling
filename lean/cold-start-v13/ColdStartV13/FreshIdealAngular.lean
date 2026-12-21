import ColdStartV13.VisitCoefficients
import ColdStartV13.GainActualForwardClock
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Change of variables from the genuine ungraded angular impulse
to the weighted derivative appearing in the ideal source cube. -/
namespace ColdStartV13.FreshIdealAngular
open MeasureTheory Set Filter
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients
open ColdStartV13.GainAngleFlow ColdStartV13.GainAngleRead
open scoped Topology Interval
noncomputable section

variable {E : Type*} [NormedAddCommGroup E]

section Abstract
variable [NormedSpace ℝ E]

private theorem deriv_impulse {s e : ℝ} (hs : 0≤s) (he : 0<e)
    (Q Q' : ℝ→ℝ→E)
    (hQ : ContinuousOn (Function.uncurry Q) (Icc (-e) e ×ˢ Icc 0 s))
    (hQ' : ContinuousOn (Function.uncurry Q') (Icc (-e) e ×ˢ Icc 0 s))
    (hD : ∀ θ∈Icc (-e) e, ∀ t∈Icc (0:ℝ) s,
      HasDerivAt (fun θ' => Q θ' t) (Q' θ t) θ) :
    HasDerivAt (fun θ => ∫ t in (0:ℝ)..s, Q θ t) (∫ t in (0:ℝ)..s, Q' 0 t) 0 := by
  let I := Icc (-e) e
  let J := Icc (0:ℝ) s
  let μ := volume.restrict (Ioc (0:ℝ) s)
  have h0 : (0:ℝ) ∈ I := ⟨by linarith,he.le⟩
  have hM (θ : ℝ) (hθ : θ∈I) : ContinuousOn (Q θ) J :=
    hQ.comp ((continuous_const.prodMk continuous_id).continuousOn) (fun _ ht => ⟨hθ,ht⟩)
  have hM' : ContinuousOn (Q' 0) J :=
    hQ'.comp ((continuous_const.prodMk continuous_id).continuousOn) (fun _ ht => ⟨h0,ht⟩)
  have hI (θ : ℝ) (hθ : θ∈I) : Integrable (Q θ) μ :=
    ((hM θ hθ).intervalIntegrable_of_Icc hs).1
  have hI' : Integrable (Q' 0) μ := (hM'.intervalIntegrable_of_Icc hs).1
  have hK : IsCompact (I ×ˢ J) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC⟩ := (hK.image_of_continuousOn hQ'.norm).bddAbove
  have hBound : ∀ᵐ t ∂μ, ∀ θ∈I, ‖Q' θ t‖≤C := by
    filter_upwards [self_mem_ae_restrict (μ:=volume) measurableSet_Ioc] with t ht
    exact fun θ hθ => hC ⟨(θ,t),⟨hθ,Ioc_subset_Icc_self ht⟩,rfl⟩
  have hDiff : ∀ᵐ t ∂μ, ∀ θ∈I, HasDerivAt (fun θ' => Q θ' t) (Q' θ t) θ := by
    filter_upwards [self_mem_ae_restrict (μ:=volume) measurableSet_Ioc] with t ht
    exact fun θ hθ => hD θ hθ t (Ioc_subset_Icc_self ht)
  have hNh : I∈𝓝 (0:ℝ) := Icc_mem_nhds (by linarith) he
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hNh
    (eventually_of_mem hNh (fun θ ht => (hI θ ht).aestronglyMeasurable)) (hI 0 h0)
    hI'.aestronglyMeasurable hBound (integrable_const C) hDiff).2
  simpa only [intervalIntegral.integral_of_le hs] using h

private theorem grade_integral {s R : ℝ} {p : ℕ} (_hs : 0 ≤ s)
    (hS : s = ColdStartV13.VisitShift.endpoint R) (g : ℝ→E)
    (hg : ContinuousOn g (Icc (0:ℝ) s)) :
    (∫ y in (0:ℝ)..1, gradeWeight p R y • g (time p R y)) = ∫ t in (0:ℝ)..s, g t := by
  have h := intervalIntegral.integral_deriv_smul_comp'
    (fun (y : ℝ) (_ : y∈uIcc (0:ℝ) 1) => grade_deriv p R y)
    (grade_cont p R).continuousOn
    (show ContinuousOn g (time p R '' uIcc (0:ℝ) 1) from hg.mono (by
      rintro _ ⟨y,hy,rfl⟩
      rw [uIcc_of_le zero_le_one] at hy
      rw [hS]
      exact time_bounds p R hy.1 hy.2))
  simpa only [Function.comp_apply,time_zero,time_one,hS] using h

/-- The derivative of the exact ungraded impulse, integrated in the
first skew row of Equation (forward-clock), becomes exactly the
weighted graded force derivative of Equation (cube). Its coefficient
is `-(δ/ψ)`, not `δ/ψ`. -/
theorem ideal_angular_clock {p : ℕ} {R L r δ s e : ℝ} (hs : 0≤s) (he : 0<e)
    (hS : s=ColdStartV13.VisitShift.endpoint R) (hψ : R^2/L≠0)
    (Q Q' : ℝ→ℝ→ℝ→E)
    (hQ : ∀ u, ContinuousOn (Function.uncurry (Q u)) (Icc (-e) e ×ˢ Icc 0 s))
    (hQ' : ∀ u, ContinuousOn (Function.uncurry (Q' u)) (Icc (-e) e ×ˢ Icc 0 s))
    (hD : ∀ u θ, θ∈Icc (-e) e → ∀ t∈Icc (0:ℝ) s,
      HasDerivAt (fun θ' => Q u θ' t) (Q' u θ t) θ)
    (C W : ℝ→E) {u : ℝ}
    (hCW : C 0=W 0-r • (∫ t in (0:ℝ)..s, Q 0 0 t))
    (hC : C u=C 0+δ • (∫ v in (0:ℝ)..u, deriv (fun θ => ∫ t in (0:ℝ)..s, Q v θ t) 0)) :
    let Fz := fun v y => -(R^2/L) • Q' v 0 (time p R y)
    (∀ v y, y∈Icc (0:ℝ) 1 →
      HasDerivAt (fun z => Q v (tilt R L z) (time p R y)) (Fz v y) (1/2)) ∧
    C u=W 0-r • (∫ y in (0:ℝ)..1, gradeWeight p R y • Q 0 0 (time p R y)) -
      (δ/(R^2/L)) • (∫ v in (0:ℝ)..u, ∫ y in (0:ℝ)..1, gradeWeight p R y • Fz v y) := by
  intro Fz
  let ψ := R^2/L
  have ht (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : time p R y∈Icc (0:ℝ) s := by
    rw [hS]
    exact time_bounds p R hy.1 hy.2
  have h0 : (0:ℝ)∈Icc (-e) e := ⟨by linarith,he.le⟩
  constructor
  · intro v y hy
    have hT : HasDerivAt (tilt R L) (-ψ) (1/2) := by
      unfold tilt ψ
      simpa using ((hasDerivAt_const (1/2:ℝ) (1/2:ℝ)).sub (hasDerivAt_id (1/2:ℝ))).const_mul (R^2/L)
    have hTilt : tilt R L (1/2)=0 := by simp [tilt]
    have hQz : HasDerivAt (fun θ' => Q v θ' (time p R y))
        (Q' v 0 (time p R y)) (tilt R L (1/2)) := by
      simpa only [hTilt] using hD v 0 h0 _ (ht y hy)
    exact hQz.scomp _ hT
  · have hCont (v : ℝ) : ContinuousOn (Q' v 0) (Icc 0 s) :=
      (hQ' v).comp ((continuous_const.prodMk continuous_id).continuousOn) (fun _ hx => ⟨h0,hx⟩)
    have hCont0 : ContinuousOn (Q 0 0) (Icc 0 s) :=
      (hQ 0).comp ((continuous_const.prodMk continuous_id).continuousOn) (fun _ hx => ⟨h0,hx⟩)
    have hGr (v : ℝ) : (∫ y in (0:ℝ)..1, gradeWeight p R y • Fz v y) =
        (-ψ) • deriv (fun θ => ∫ t in (0:ℝ)..s, Q v θ t) 0 := by
      rw [(deriv_impulse hs he (Q v) (Q' v) (hQ v) (hQ' v) (hD v)).deriv,
        ← grade_integral hs hS (p:=p) (Q' v 0) (hCont v), ← intervalIntegral.integral_smul]
      apply intervalIntegral.integral_congr
      intro y _
      change gradeWeight p R y • (-ψ) • Q' v 0 (time p R y) =
        (-ψ) • gradeWeight p R y • Q' v 0 (time p R y)
      exact smul_comm _ _ _
    rw [grade_integral hs hS (Q 0 0) hCont0, hC,hCW]
    simp_rw [hGr]
    rw [intervalIntegral.integral_smul,smul_smul]
    have hh : δ/(R^2/L)*(-ψ)= -δ := by
      change δ/ψ*(-ψ)= -δ
      rw [mul_neg,div_mul_cancel₀ δ hψ]
    rw [hh,neg_smul,sub_neg_eq_add]

end Abstract

section Ordered
variable [InnerProductSpace ℝ E]

/-- The ordered two-leg force itself is jointly C¹ on the open
admissible angle/disk domain. This provides the compact derivative
envelopes used by `ideal_angular_clock` without a separate force
regularity assumption. -/
theorem ordered_joint_contDiff (A : ℝ→ℝ→E→E→E) (f : ℝ→E→E)
    {r b : ℝ} (hr : 0<r) (_hb : 0<b)
    (hA : ContDiffOn ℝ 1 (fun p : AngleState E => A p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Ioo (-b) b ×ˢ (univ : Set (ℝ×(E×E)))))
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set E)))
    (x w g : E) :
    let O := (Ioo (-b) b ×ˢ Ioo (-b) b) ∩ {p : ℝ×ℝ | 0<1-p.2^2-p.1^2}
    IsOpen O ∧ ContDiffOn ℝ 1 (fun p : ℝ×ℝ => orderedForce A f r x w g p.2 p.1) O := by
  intro O
  let Q := fun p : ℝ×ℝ => 1-p.2^2-p.1^2
  have hQ : ContDiff ℝ 1 Q := by dsimp [Q]; fun_prop
  have hO : IsOpen O := (isOpen_Ioo.prod isOpen_Ioo).inter
    (isOpen_lt continuous_const hQ.continuous)
  have hV : ContDiffOn ℝ 1 (fun p => r*Real.sqrt (Q p)) O :=
    contDiffOn_const.mul (hQ.contDiffOn.sqrt (fun p hp => (show 0<Q p from hp.2).ne'))
  have hVert : ContDiffOn ℝ 1 (fun p : ℝ×ℝ => A p.1 0 x g) O :=
    hA.comp (by fun_prop : ContDiffOn ℝ 1 (fun p : ℝ×ℝ => (p.1,(0:ℝ),x,g)) O)
      (fun _ hp => ⟨hp.1.1,mem_univ _⟩)
  have hX : ContDiffOn ℝ 1 (fun p : ℝ×ℝ => shiftedCenter A r x g p.1) O := by
    unfold shiftedCenter
    exact contDiffOn_const.add ((by fun_prop : ContDiffOn ℝ 1 (fun p : ℝ×ℝ => r*p.1) O).smul hVert)
  have hHor : ContDiffOn ℝ 1 (fun p : ℝ×ℝ => orderedRead A r x w g p.2 p.1) O := by
    unfold orderedRead
    exact hA.comp (contDiff_snd.contDiffOn.prodMk
      (contDiff_fst.contDiffOn.prodMk (hX.prodMk contDiffOn_const)))
      (fun _ hp => ⟨hp.1.2,mem_univ _⟩)
  have hY : ContDiffOn ℝ 1 (fun p : ℝ×ℝ =>
      shiftedCenter A r x g p.1+(r*p.2) • orderedRead A r x w g p.2 p.1) O :=
    hX.add ((by fun_prop : ContDiffOn ℝ 1 (fun p : ℝ×ℝ => r*p.2) O).smul hHor)
  exact ⟨hO,hf.comp (hV.prodMk hY) (fun p hp => ⟨mul_pos hr (Real.sqrt_pos.mpr hp.2),mem_univ _⟩)⟩

/-- Source specialization: the mixed chart derivative is the genuine
directional derivative of the ordered force on an open gain set.
The input clock identities are the original ungraded skew ODE. -/
theorem ordered_ideal_angular_clock {p : ℕ} {R L r δ s b e : ℝ}
    (hr : 0<r) (hb : 0<b) (hs : 0≤s) (hsb : s<b) (he : 0<e) (heb : e<b)
    (hdisk : s^2+e^2<1) (hS : s=ColdStartV13.VisitShift.endpoint R) (hψ : R^2/L≠0)
    (A : ℝ→ℝ→E→E→E) (f : ℝ→E→E)
    (hA : ContDiffOn ℝ 1 (fun p : AngleState E => A p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Ioo (-b) b ×ˢ (univ : Set (ℝ×(E×E)))))
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set E)))
    (x : E) (W G : ℝ→E) {u : ℝ} :
    let Q := fun v θ t => orderedForce A f r x (W v) (G v) t θ
    let Fz := fun v y => deriv (fun z => Q v (tilt R L z) (time p R y)) (1/2)
    let C := fun v => A s 0 x (W v)
    C 0=W 0-r • (∫ t in (0:ℝ)..s, Q 0 0 t) →
    C u=C 0+δ • (∫ v in (0:ℝ)..u, deriv (fun θ => ∫ t in (0:ℝ)..s, Q v θ t) 0) →
    C u=W 0-r • (∫ y in (0:ℝ)..1, gradeWeight p R y • Q 0 0 (time p R y)) -
      (δ/(R^2/L)) • (∫ v in (0:ℝ)..u, ∫ y in (0:ℝ)..1, gradeWeight p R y • Fz v y) := by
  intro Q Fz C hCW hC
  let O := (Ioo (-b) b ×ˢ Ioo (-b) b) ∩ {p : ℝ×ℝ | 0<1-p.2^2-p.1^2}
  let Q' := fun v θ t => fderiv ℝ (Function.uncurry (Q v)) (θ,t) ((1:ℝ),(0:ℝ))
  have hOpenQ (v : ℝ) : IsOpen O ∧ ContDiffOn ℝ 1 (Function.uncurry (Q v)) O :=
    ordered_joint_contDiff A f hr hb hA hf x (W v) (G v)
  have hSub : Icc (-e) e ×ˢ Icc 0 s ⊆ O := by
    rintro ⟨θ,t⟩ ⟨hθ,ht⟩
    have hθ2 : θ^2≤e^2 := by
      rw [← sq_abs θ]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hθ) _
    have ht2 : t^2≤s^2 := pow_le_pow_left₀ ht.1 ht.2 _
    exact ⟨⟨⟨by linarith [hθ.1],hθ.2.trans_lt heb⟩,⟨by linarith [ht.1],ht.2.trans_lt hsb⟩⟩,
      by change 0<1-t^2-θ^2; linarith⟩
  have hQ (v : ℝ) : ContinuousOn (Function.uncurry (Q v)) (Icc (-e) e ×ˢ Icc 0 s) :=
    (hOpenQ v).2.continuousOn.mono hSub
  have hQ' (v : ℝ) : ContinuousOn (Function.uncurry (Q' v)) (Icc (-e) e ×ˢ Icc 0 s) :=
    ((((hOpenQ v).2.fderiv_of_isOpen (hOpenQ v).1 (m:=0) (by simp)).continuousOn.clm_apply
      continuousOn_const).mono hSub)
  have hD (v θ : ℝ) (hθ : θ∈Icc (-e) e) (t : ℝ) (ht : t∈Icc (0:ℝ) s) :
      HasDerivAt (fun θ' => Q v θ' t) (Q' v θ t) θ := by
    have hP : (θ,t)∈O := hSub ⟨hθ,ht⟩
    have hF : DifferentiableAt ℝ (Function.uncurry (Q v)) (θ,t) :=
      ((hOpenQ v).2.contDiffAt ((hOpenQ v).1.mem_nhds hP)).differentiableAt one_ne_zero
    exact hF.hasFDerivAt.comp_hasDerivAt θ ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ t))
  obtain ⟨hZ,hResult⟩ := ideal_angular_clock (p:=p) hs he hS hψ Q Q' hQ hQ' hD C W hCW hC
  rw [hResult]
  apply congrArg (fun V : E => W 0-r • (∫ y in (0:ℝ)..1, gradeWeight p R y • Q 0 0 (time p R y)) -
    (δ/(R^2/L)) • V)
  apply intervalIntegral.integral_congr
  intro v _
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le zero_le_one] at hy
  change gradeWeight p R y • (-(R^2/L) • Q' v 0 (time p R y)) =
    gradeWeight p R y • Fz v y
  exact congrArg (fun A : E => gradeWeight p R y • A) (hZ v y hy).deriv.symm

end Ordered
end
end ColdStartV13.FreshIdealAngular

#print axioms ColdStartV13.FreshIdealAngular.ideal_angular_clock
#print axioms ColdStartV13.FreshIdealAngular.ordered_joint_contDiff
#print axioms ColdStartV13.FreshIdealAngular.ordered_ideal_angular_clock
