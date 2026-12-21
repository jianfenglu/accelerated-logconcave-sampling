import ColdStartV13.V13SignedAngularSource
import Mathlib.Analysis.Calculus.Deriv.Mul

open Set MeasureTheory
open scoped Topology ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowVolterra
open ColdStartV13.ImplicitRowGainNorm ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularChart
open ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.V13GainPhysicalRows ColdStartV13.V13GainPhysicalSolution
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.RegSpaceGainAffineBudget

namespace ColdStartV13.SignedAngularMarks
noncomputable section

variable {ι : Type} [Fintype ι]
local notation "Path" => C(UnitInterval,V ι)
local notation "Op" => Path →L[ℝ] Path

private local instance : NormedAddCommGroup (Path →L[ℝ] Path) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance : NormedSpace ℝ (Path →L[ℝ] Path) :=
  ContinuousLinearMap.toNormedSpace

def kernel (r t ψ z : ℝ) : Op := orderedOp r t (signedAngle ψ z)

def firstMark (r ψ z : ℝ) : Op := (-2*ψ*signedAngle ψ z) • orderedOp r 0 1

def secondMark (r ψ : ℝ) : Op := (2*ψ^2) • orderedOp r 0 1

private theorem signedAngle_hasDerivAt (ψ z : ℝ) :
    HasDerivAt (signedAngle ψ) (-ψ) z := by
  have hz := (hasDerivAt_const z (1/2:ℝ)).sub (hasDerivAt_id z)
  change HasDerivAt (fun u : ℝ => ψ*(1/2-u)) (-ψ) z
  simpa only [Pi.sub_apply,id_eq,zero_sub,mul_neg,mul_one] using hz.const_mul ψ

theorem kernel_hasDerivAt (r t ψ z : ℝ) :
    HasDerivAt (kernel (ι:=ι) r t ψ) (firstMark r ψ z) z := by
  have hD := (((signedAngle_hasDerivAt ψ z).pow 2).smul_const (orderedOp (ι:=ι) r 0 1)).const_add
    (orderedOp (ι:=ι) r t 0)
  have hf : kernel (ι:=ι) r t ψ = fun u =>
      orderedOp r t 0 + (signedAngle ψ u)^2 • orderedOp r 0 1 :=
    funext fun u => orderedOp_poly r t (signedAngle ψ u)
  rw [hf]
  convert hD using 1
  unfold firstMark
  congr 1
  ring

theorem firstMark_hasDerivAt (r ψ z : ℝ) :
    HasDerivAt (firstMark (ι:=ι) r ψ) (secondMark r ψ) z := by
  have hD := ((signedAngle_hasDerivAt ψ z).const_mul (-2*ψ)).smul_const (orderedOp (ι:=ι) r 0 1)
  unfold firstMark
  convert hD using 1
  unfold secondMark
  congr 1
  ring

private theorem kernel_norm_le {r : ℝ} (hr : 0<r) (t θ : ℝ) :
    ‖orderedOp (ι:=ι) r t θ‖ ≤ r^2*(t^2+θ^2) :=
  (gainOperator_norm_le _ _ (slope_integrable t θ)).trans (signed_kernel_mass hr t θ)

private theorem vertical_norm_le {r : ℝ} (hr : 0<r) :
    ‖orderedOp (ι:=ι) r 0 1‖ ≤ r^2 := by
  simpa using (kernel_norm_le (ι:=ι) hr 0 1)

theorem firstMark_norm_le {r ψ z : ℝ} (hr : 0<r) (hψ : 0≤ψ)
    (hz : z∈Icc (0:ℝ) 1) :
    ‖firstMark (ι:=ι) r ψ z‖ ≤ r^2*ψ^2 := by
  have hθ : |signedAngle ψ z| ≤ ψ/2 := by
    rw [signedAngle,abs_mul,abs_of_nonneg hψ]
    have ht : |1/2-z|≤(1/2:ℝ) := abs_le.mpr ⟨by linarith [hz.2],by linarith [hz.1]⟩
    nlinarith [mul_le_mul_of_nonneg_left ht hψ]
  unfold firstMark
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonpos (by norm_num : (-2:ℝ)≤0),
    abs_of_nonneg hψ,neg_neg]
  calc
    _ ≤ (2*ψ*(ψ/2))*r^2 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hθ (by positivity))
        (vertical_norm_le (ι:=ι) hr) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem secondMark_norm_le {r : ℝ} (hr : 0<r) (ψ : ℝ) :
    ‖secondMark (ι:=ι) r ψ‖ ≤ 2*r^2*ψ^2 := by
  unfold secondMark
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  calc
    _ ≤ (2*ψ^2)*r^2 := mul_le_mul_of_nonneg_left (vertical_norm_le (ι:=ι) hr) (by positivity)
    _ = _ := by ring

/-- The literal angular derivative on the actual signed center feedback.
This is the force-path derivative before adding the affine center mark. -/
theorem kernel_apply_hasDerivAt (r t ψ z : ℝ) {Q : ℝ→Path} {Q₁ : Path}
    (hQ : HasDerivAt Q Q₁ z) :
    HasDerivAt (fun u => kernel r t ψ u (Q u))
      (firstMark r ψ z (Q z) + kernel r t ψ z Q₁) z :=
  (kernel_hasDerivAt r t ψ z).clm_apply hQ

theorem kernel_apply_jet_two (r t ψ z : ℝ) {Q Q₁ : ℝ→Path} {Q₂ : Path}
    (hQ : HasDerivAt Q (Q₁ z) z) (hQ₁ : HasDerivAt Q₁ Q₂ z) :
    HasDerivAt (fun u => firstMark r ψ u (Q u) + kernel r t ψ u (Q₁ u))
      (secondMark r ψ (Q z) + 2 • firstMark r ψ z (Q₁ z) + kernel r t ψ z Q₂) z := by
  convert ((firstMark_hasDerivAt r ψ z).clm_apply hQ).add
    ((kernel_hasDerivAt r t ψ z).clm_apply hQ₁) using 1
  abel

/-- Sharp chart-scale control of the one-mark source term. -/
theorem first_mark_apply_norm {r ψ z : ℝ} (hr : 0<r) (hψ : 0≤ψ)
    (hz : z∈Icc (0:ℝ) 1) (Q : Path) :
    ‖firstMark r ψ z Q‖ ≤ r^2*ψ^2*‖Q‖ :=
  ((firstMark r ψ z : Op).le_opNorm Q).trans
    (mul_le_mul_of_nonneg_right (firstMark_norm_le hr hψ hz) (norm_nonneg _))

/-- Terms in the second source jet where at least one angular derivative
hits the signed kernel rather than the force path. -/
theorem second_mark_apply_norm {r ψ z : ℝ} (hr : 0<r) (hψ : 0≤ψ)
    (hz : z∈Icc (0:ℝ) 1) (Q Q₁ : Path) :
    ‖secondMark r ψ Q + 2 • firstMark r ψ z Q₁‖ ≤
      2*r^2*ψ^2*(‖Q‖+‖Q₁‖) := by
  have h₂ := ((secondMark r ψ : Op).le_opNorm Q).trans
    (mul_le_mul_of_nonneg_right (secondMark_norm_le hr ψ) (norm_nonneg Q))
  have h₁ := first_mark_apply_norm hr hψ hz Q₁
  calc
    _ ≤ ‖secondMark r ψ Q‖ + ‖2 • firstMark r ψ z Q₁‖ := norm_add_le _ _
    _ ≤ (2*r^2*ψ^2)*‖Q‖ + 2*((r^2*ψ^2)*‖Q₁‖) := by
      apply add_le_add h₂
      rw [two_nsmul]
      exact (norm_add_le _ _).trans (by linarith)
    _ = _ := by ring

/-- On the pure-z axis, the first kernel mark vanishes identically. -/
@[simp] theorem firstMark_half (r ψ : ℝ) :
    (firstMark (ι:=ι) r ψ (1/2)) = 0 := by simp [firstMark,signedAngle]

/-- The actual affine vertical source is exactly a ramp multiplying the
single vertical input block. There is no contribution from the center
or from the horizontal Gaussian observation. -/
theorem affine_vertical_source (r : ℝ) (x : GainInput (J:=Bool) (ι:=ι)) (u : UnitInterval) :
    (affine r 0 1 x - affine r 0 0 x) u =
      (r * vertRamp (u:ℝ)) • projectBlock (some true) x := by
  simp only [affine,ContinuousMap.sub_apply,gainAffinePath_apply]
  apply PiLp.ext
  intro i
  simp [scalarRead_apply,gainAffineCoefficients,Fintype.sum_option,orderedGain,
    PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,projectBlock_apply]

theorem affine_vertical_mark_norm {r ψ : ℝ} (hr : 0≤r) (hψ : 0≤ψ)
    (x : GainInput (J:=Bool) (ι:=ι)) :
    ‖(-ψ) • (affine r 0 1 x - affine r 0 0 x)‖ ≤
      r*ψ*‖projectBlock (some true) x‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro u
  rw [ContinuousMap.smul_apply,affine_vertical_source,norm_smul,norm_smul,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_neg,abs_of_nonneg hψ,abs_of_nonneg (mul_nonneg hr (ramp_bounds u).1)]
  have ht := mul_le_mul_of_nonneg_left (ramp_bounds u).2.1 hr
  calc
    _ ≤ ψ*(r*‖projectBlock (some true) x‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (ht.trans_eq (mul_one _)) (norm_nonneg _)) hψ
    _ = _ := by ring

/-- Both marked kernel contributions have the squared frozen-scale
budget of the literal graded chart, uniformly in the prefix. -/
theorem graded_mark_norms {r R L v z : ℝ} (hr : 0<r)
    (hR : 0<R) (hR1 : R≤1/2) (hL : 2≤L)
    (p : ℕ) (hv : v∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) (Q Q₁ : Path) :
    let ψ := R^2/L
    let ρ := radial (time p R v) (tilt R L z)
    ‖firstMark r ψ z Q‖ ≤ r^2*(2*ρ^2/L)^2*‖Q‖ ∧
      ‖secondMark r ψ Q + 2 • firstMark r ψ z Q₁‖ ≤
        2*r^2*(2*ρ^2/L)^2*(‖Q‖+‖Q₁‖) := by
  intro ψ ρ
  have hl : 0<L := by linarith
  have hρ := (graded_gain_disk p hR hR1 hL hv hz).2
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hRρ : R ≤ ρ*Real.sqrt 2 := (div_le_iff₀ hsqrt).mp hρ
  have hsq := pow_le_pow_left₀ hR.le hRρ 2
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)] at hsq
  have hψ : 0≤ψ := by dsimp [ψ]; positivity
  have hb : ψ ≤ 2*ρ^2/L :=
    div_le_div_of_nonneg_right (by linarith) hl.le
  have hb2 := pow_le_pow_left₀ hψ hb 2
  exact ⟨(first_mark_apply_norm hr hψ hz Q).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb2 (by positivity)) (norm_nonneg _)),
    (second_mark_apply_norm hr hψ hz Q Q₁).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb2 (by positivity))
        (add_nonneg (norm_nonneg _) (norm_nonneg _)))⟩

/-- Differentiate the actual center equation on any exact force path. -/
theorem center_hasDerivAt (r t ψ z : ℝ) (x : GainInput (J:=Bool) (ι:=ι))
    {Q : ℝ→Path} {Q₁ : Path} (hQ : HasDerivAt Q Q₁ z) :
    HasDerivAt (fun u => affine r t (signedAngle ψ u) x + kernel r t ψ u (Q u))
      ((-ψ) • (affine r 0 1 x - affine r 0 0 x) +
        (firstMark r ψ z (Q z) + kernel r t ψ z Q₁)) z := by
  have ha := ((signedAngle_hasDerivAt ψ z).smul_const
    (affine r 0 1 x - affine r 0 0 x)).const_add (affine r t 0 x)
  have hh : HasDerivAt (fun u => affine r t (signedAngle ψ u) x)
      ((-ψ) • (affine r 0 1 x - affine r 0 0 x)) z := by
    rw [show (fun u => affine r t (signedAngle ψ u) x) =
      (fun u => affine r t 0 x + signedAngle ψ u • (affine r 0 1 x - affine r 0 0 x)) from
        funext (fun u => affine_poly r t (signedAngle ψ u) x)]
    exact ha
  exact hh.add (kernel_apply_hasDerivAt r t ψ z hQ)

/-- At zero angle the first center derivative is priced by the vertical
input and the still-unmarked force derivative. -/
theorem half_center_first_norm {r ψ : ℝ} (hr : 0<r) (hψ : 0≤ψ) (t : ℝ)
    (x : GainInput (J:=Bool) (ι:=ι)) (Q₁ : Path) :
    ‖(-ψ) • (affine r 0 1 x - affine r 0 0 x) + kernel r t ψ (1/2) Q₁‖ ≤
      r*ψ*‖projectBlock (some true) x‖+r^2*t^2*‖Q₁‖ := by
  have hK : ‖kernel (ι:=ι) r t ψ (1/2)‖ ≤ r^2*t^2 := by
    simpa [kernel,signedAngle] using (kernel_norm_le (ι:=ι) hr t 0)
  exact (norm_add_le _ _).trans (add_le_add
    (affine_vertical_mark_norm hr.le hψ x) (((kernel r t ψ (1/2) : Op).le_opNorm Q₁).trans
      (mul_le_mul_of_nonneg_right hK (norm_nonneg _))))

set_option maxHeartbeats 650000 in
private theorem close_force_jet {a b : ℝ} (hs : a*b<1) {D K : Op}
    (hD : ‖D‖≤a) (hK : ‖K‖≤b)
    {S M J : Path} (hj : J = S + D (M+K J)) :
    ‖J‖ ≤ (‖S‖+a*‖M‖)/(1-a*b) := by
  have ha : 0≤a := (norm_nonneg _).trans hD
  have hKJ : ‖K J‖ ≤ b*‖J‖ :=
    (K.le_opNorm J).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
  have hM : ‖M+K J‖ ≤ ‖M‖+b*‖J‖ :=
    (norm_add_le M (K J)).trans (add_le_add le_rfl hKJ)
  have h1 : ‖D (M+K J)‖ ≤ a*(‖M‖+b*‖J‖) := by
    calc
      _ ≤ ‖D‖*‖M+K J‖ := D.le_opNorm _
      _ ≤ a*‖M+K J‖ := mul_le_mul_of_nonneg_right hD (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hM ha
  have h2 : ‖J‖ ≤ ‖S‖+a*(‖M‖+b*‖J‖) := by
    calc
      ‖J‖ = ‖S + D (M+K J)‖ := congrArg norm hj
      _ ≤ ‖S‖+‖D (M+K J)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add le_rfl h1
  exact (le_div_iff₀ (sub_pos.mpr hs)).2 (by nlinarith)

/-- Quantitative inversion of the actual one- and two-mark angular source
equations once their unmarked force inputs S₁, S₂ are supplied.
The inversion loses only the physical contraction margin. This does
not bound S₁ or S₂, which contain width and nonlinear force jets. -/
theorem force_jet_norms_of_source_equations {r ψ t z a : ℝ}
    (hr : 0<r) (hψ : 0≤ψ) (hz : z∈Icc (0:ℝ) 1)
    (hdisk : t^2+(signedAngle ψ z)^2≤1) (hsmall : a*r^2<1)
    (x : GainInput (J:=Bool) (ι:=ι)) {D : Op} (hD : ‖D‖≤a)
    {Q Q₁ Q₂ S₁ S₂ : Path}
    (he₁ : Q₁ = S₁ + D
      (((-ψ) • (affine r 0 1 x-affine r 0 0 x) + firstMark r ψ z Q) + kernel r t ψ z Q₁))
    (he₂ : Q₂ = S₂ + D
      ((secondMark r ψ Q + 2 • firstMark r ψ z Q₁) + kernel r t ψ z Q₂)) :
    ‖Q₁‖ ≤ (‖S₁‖ + a*(r*ψ*‖projectBlock (some true) x‖+r^2*ψ^2*‖Q‖))/(1-a*r^2) ∧
      ‖Q₂‖ ≤ (‖S₂‖ + a*(2*r^2*ψ^2*(‖Q‖+‖Q₁‖)))/(1-a*r^2) := by
  have hK : ‖kernel (ι:=ι) r t ψ z‖≤r^2 := (kernel_norm_le hr t (signedAngle ψ z)).trans
    ((mul_le_mul_of_nonneg_left hdisk (sq_nonneg r)).trans_eq (mul_one _))
  have ha : 0≤a := (norm_nonneg _).trans hD
  have hp : 0≤1-a*r^2 := (sub_pos.mpr hsmall).le
  have hm₁ := (norm_add_le ((-ψ) • (affine r 0 1 x-affine r 0 0 x)) (firstMark r ψ z Q)).trans
    (add_le_add (affine_vertical_mark_norm hr.le hψ x) (first_mark_apply_norm hr hψ hz Q))
  have hm₂ := second_mark_apply_norm hr hψ hz Q Q₁
  exact ⟨(close_force_jet hsmall hD hK he₁).trans (div_le_div_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm₁ ha)) hp),
    (close_force_jet hsmall hD hK he₂).trans (div_le_div_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm₂ ha)) hp)⟩

end
end ColdStartV13.SignedAngularMarks

#print axioms ColdStartV13.SignedAngularMarks.kernel_hasDerivAt
#print axioms ColdStartV13.SignedAngularMarks.firstMark_hasDerivAt
#print axioms ColdStartV13.SignedAngularMarks.first_mark_apply_norm
#print axioms ColdStartV13.SignedAngularMarks.second_mark_apply_norm
#print axioms ColdStartV13.SignedAngularMarks.kernel_apply_jet_two

#print axioms ColdStartV13.SignedAngularMarks.affine_vertical_source
#print axioms ColdStartV13.SignedAngularMarks.graded_mark_norms

#print axioms ColdStartV13.SignedAngularMarks.center_hasDerivAt
#print axioms ColdStartV13.SignedAngularMarks.half_center_first_norm

#print axioms ColdStartV13.SignedAngularMarks.force_jet_norms_of_source_equations
