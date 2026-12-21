import ColdStartV13.VisitInitialOutputMarkedEnergy
namespace ColdStartV13.VisitInitialLagMarkedEnergy
open Set Finset MeasureTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.VisitInitialMarkedReadWeights
open ColdStartV13.VisitInitialFibreMarkedEnergy ColdStartV13.VisitInitialOutputMarkedEnergy
open ColdStartV13.VisitClockMarkPolynomial
open scoped ContDiff NNReal
noncomputable section
variable {ι : Type} [Fintype ι] {p : ℕ} {q L : ℝ} {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

structure First (D : E→L[ℝ]E) (H : E→ℝ) (a c : ℝ) : Prop where
  op : ‖D‖≤c*a
  forward : ∀ v,‖D v‖≤c*Real.sqrt (a*H v)
  backward : ∀ w,‖D.adjoint w‖≤c*Real.sqrt (a*H w)

theorem First.grow {D : E→L[ℝ]E} {H : E→ℝ} {a c k : ℝ} (h : First D H a c)
    (ha : 0≤a) (hc : c≤k) : First D H a k :=
  ⟨h.op.trans (mul_le_mul_of_nonneg_right hc ha),
    fun v=>(h.forward v).trans (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)),
    fun w=>(h.backward w).trans (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))⟩

theorem First.add {D T : E→L[ℝ]E} {H : E→ℝ} {a c k : ℝ} (h : First D H a c) (g : First T H a k) :
    First (D+T) H a (c+k) := by
  refine ⟨(norm_add_le _ _).trans ((add_le_add h.op g.op).trans_eq (add_mul ..).symm),?_,?_⟩
  · intro v
    exact (norm_add_le _ _).trans ((add_le_add (h.forward v) (g.forward v)).trans_eq (add_mul ..).symm)
  · intro w
    rw [map_add,add_apply]
    exact (norm_add_le _ _).trans ((add_le_add (h.backward w) (g.backward w)).trans_eq (add_mul ..).symm)

theorem First.contract {D : E→L[ℝ]E} {H : E→ℝ} {a c t : ℝ} (h : First D H a c)
    (ht : |t|≤1) : First (t • D) H a c := by
  have hh (z : E) : ‖t • z‖≤‖z‖ := by rw [norm_smul,Real.norm_eq_abs];exact mul_le_of_le_one_left (norm_nonneg _) ht
  refine ⟨?_,fun v=>(hh _).trans (h.forward v),?_⟩
  · rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans h.op
  · intro w
    rw [map_smulₛₗ,smul_apply]
    exact (hh _).trans (h.backward w)

inductive Field where | position | array | delta

def mark (F : Frame p q L (V ι)) (t : ℝ) (x z : V ι) : Field→V ι
  | .position => Fout F t x z - F.force 1 x
  | .array => B F t x z-z+t • Fout F t x z
  | .delta => deriv (fun s=>B F s x z) t+Fout F t x z

set_option maxHeartbeats 1000000 in
theorem scheduled_initial_mark {A K s d : ℕ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (x z : V (Fin d)) :
    let a := Precision.a A K
    let q := Precision.q A K
    let F := ScheduledComparisonLaw.posteriorFrame hA hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let H := price μ F t x z
    ∀ k, First (fderiv ℝ (fun v=>mark F t x v k) z) H a (2+1792*(q⁻¹)^5) := by
  intro a q F μ H
  let p := s*A
  have ha : 0<a := Precision.a_pos (by omega)
  have hBoth : (∀ u,F.force u=meanForce μ (scaledPotential U a) u) ∧ (F.lip:ℝ)=a ∧
      (F.rootBound:ℝ)=rowBound p q := by
    unfold F ScheduledComparisonLaw.posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hA hK hdy hCut = hData
    rcases hData with ⟨hp,hq,hQ,hL,hα,hM,hcon⟩
    exact ⟨fun _=>rfl,rfl,rfl⟩
  have hRow := LocalZeroGainCoordinates.scheduled_local_residual_constant hA hK hdy hCut
  have hs : a*(F.rootBound:ℝ)≤1/2 := by rw [hBoth.2.2];exact hRow.trans (by norm_num)
  obtain ⟨hp,hq,hq2,_,_,_,_⟩ := scheduled_row_inputs hA hK hdy hCut
  have hq1 : q≤1 := hq2.trans (by norm_num)
  obtain ⟨_,_,hPoly⟩ := actual_velocity_prefactors hA hK hdy hCut
  let W := fun b (v : V (Fin d))=>∑ j,weights p t b j • QF F x v j
  let R := 1792*(q⁻¹)^5
  have hR0 : 0≤R := by change 0≤1792*(q⁻¹)^5;positivity
  have hW (b) : Differentiable ℝ (W b) := signed_Q_diff hk ha hU hsc hLip x₀ hmode F hBoth.1 x _
  have ht0 := ht.1
  let ρ := Real.sqrt (1-t^2)
  have hr : 0<ρ := Real.sqrt_pos.mpr (by nlinarith [ht.2,mul_nonneg ht0 (sub_nonneg.mpr ht.2)])
  have hr1 : ρ≤1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg t])
  have hHV (v) : tableE μ F x z v≤H v := by
    apply le_add_of_nonneg_right
    refine mul_nonneg (sq_nonneg _) ((show 0≤a/(κ+a)*‖v‖^2 by positivity).trans ?_)
    exact ((v13_normalized_posterior_curvature hk ha hr hr1 hsc (hU.differentiable one_ne_zero)
      hLip x₀ hmode).2.1 _ v).1
  have wCap (b) : First (fderiv ℝ (W b) z) H a R := by
    let S := 2*(∑ j,|weights p t b j|)
    have hS : S≤R := by
      have hw := (weights_row hp hq hq1 ht b).trans hPoly
      exact (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ)≤2)).trans_eq (by dsimp [R];ring)
    have h := actual_fibre_first_energy hk ha hU hsc hLip x₀ hmode F hBoth.1 hBoth.2.1.le hs x (weights p t b) z
    have g (v) : S*Real.sqrt (a*tableE μ F x z v)≤R*Real.sqrt (a*H v) :=
      mul_le_mul hS (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hHV v) ha.le)) (Real.sqrt_nonneg _) hR0
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hS ha.le),
      fun v=>(h.2.1 v).trans (g v),fun v=>(h.2.2 v).trans (g v)⟩
  have hF := t_output_first_energy hk ha hU hsc hLip x₀ hmode F hBoth.1 hBoth.2.1.le hs ht x z
  have pref : 1+2*(∑ j,|initialWeight p (2*t) j|)*a≤2 := by
    have hw := weights_row hp hq hq1 ht false
    change ∑ j,|initialWeight p (2*t) j|≤rowBound p q at hw
    nlinarith only [mul_le_mul_of_nonneg_left hw ha.le,hRow]
  let D := fderiv ℝ (Fout F t x) z
  have fc : First D H a 2 := (First.mk hF.1 hF.2.1 hF.2.2).grow ha.le pref
  have bEq (v) : B F t x v=v+W false v := rfl
  have hB : Differentiable ℝ (B F t x) := by
    rw [show B F t x=(fun v=>v+W false v) from funext bEq]
    exact differentiable_id.add (hW false)
  have hf : Differentiable ℝ (Fout F t x) := by
    have hFreg : ContDiff ℝ 1 (F.force ρ) := by rw [hBoth.1]; exact ClockTableHessian.actual_physical_force_smooth hk ha hU hsc hLip x₀ hmode _ hr 1
    exact (hFreg.differentiable one_ne_zero).comp ((hB.const_smul t).const_add x)
  have vel (v) : deriv (fun s=>B F s x v) t=W true v := (initialB_time_derivative F x v t).deriv
  intro k
  cases k with
  | position =>
    have hd : fderiv ℝ (fun v=>mark F t x v .position) z=D :=
      ((hf z).hasFDerivAt.sub_const _).fderiv
    rw [hd]
    exact fc.grow ha.le (by change 2≤2+R;linarith)
  | array =>
    have he : (fun v=>mark F t x v .array) = fun v => W false v+t • Fout F t x v := by
      funext v; change B F t x v-v+_= _;rw [bEq,add_sub_cancel_left]
    rw [he]
    have hd : fderiv ℝ (fun v=>W false v+t • Fout F t x v) z = fderiv ℝ (W false) z + t • D := ((hW false z).hasFDerivAt.add ((hf z).hasFDerivAt.const_smul t)).fderiv
    rw [hd]
    have hh := (wCap false).add (fc.contract (t:=t) (by rw [abs_of_nonneg ht0];linarith [ht.2]))
    exact hh.grow ha.le (by change R+2≤2+R;linarith)
  | delta =>
    have he : (fun v=>mark F t x v .delta)=fun v=>W true v+Fout F t x v := by funext v; exact congrArg (·+_) (vel v)
    rw [he]
    have hd : fderiv ℝ (fun v=>W true v+Fout F t x v) z = fderiv ℝ (W true) z + D := ((hW true z).hasFDerivAt.add (hf z).hasFDerivAt).fderiv
    rw [hd]
    exact ((wCap true).add fc).grow ha.le (by change R+2≤2+R;linarith)
end
end ColdStartV13.VisitInitialLagMarkedEnergy
#print axioms ColdStartV13.VisitInitialLagMarkedEnergy.scheduled_initial_mark
