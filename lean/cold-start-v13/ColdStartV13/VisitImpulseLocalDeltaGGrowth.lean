import ColdStartV13.VisitImpulseLocalDeltaGMeas
import ColdStartV13.VisitImpulseLocalClockIntegrandGrowth

/-! Uniform qualitative growth of the exact physical Δ_G, used only to
commute the native momentum entropy input's tape and time integrals. -/
namespace ColdStartV13.VisitImpulseLocalDeltaGGrowth
open Set Finset
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid
open ColdStartV13.VisitImpulseLocalLeadingClock
open ColdStartV13.VisitImpulseLocalClockIntegrandGrowth
open scoped NNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E
local notation "Y"=>E×Z

theorem row_space (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1):
    ∃L:ℝ≥0,∀j,∀x:E,∀w v:Z,
      ‖row C hr hr1 x j w‖≤(‖row C hr hr1 (0:E) j (0:Z)‖+(L:ℝ))*(1+‖(x,w)‖) ∧
      ‖fderiv ℝ (row C hr hr1 x j) w v‖≤(L:ℝ)*‖v‖ :=by
  obtain ⟨L,hL⟩:=rows_lip C hr hr1
  refine ⟨L,?_⟩
  intro j x w v
  have h:= (hL j).dist_le_mul (x,w) (0:Y)
  rw [dist_eq_norm,dist_zero_right] at h
  change ‖row C hr hr1 x j w-row C hr hr1 (0:E) j (0:Z)‖≤_ at h
  have htri:=norm_sub_le (row C hr hr1 x j w-row C hr hr1 (0:E) j (0:Z))
    (-row C hr hr1 (0:E) j (0:Z))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at htri
  have hi:LipschitzWith 1 (fun z:Z=>(x,z)):=LipschitzWith.prodMk_left x
  have hl:LipschitzWith L (row C hr hr1 x j):=by
    simpa only [mul_one,Function.comp_def] using (hL j).comp hi
  refine ⟨?_,((fderiv ℝ (row C hr hr1 x j) w).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hl) (norm_nonneg _))⟩
  let b:=‖row C hr hr1 (0:E) j (0:Z)‖
  let a:=‖(x,w)‖
  calc
    _≤(L:ℝ)*a+b:=htri.trans (add_le_add h le_rfl)
    _≤(b+(L:ℝ))*(1+a):=by
      rw [show (b+(L:ℝ))*(1+a)=(L:ℝ)*a+b+((L:ℝ)+b*a) by ring]
      exact le_add_of_nonneg_right (by unfold a b; positivity)

theorem actual (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1):
    ∃K:ℝ,0≤K ∧ ∀t∈Icc (0:ℝ) 1,∀x:E,∀w v:Z,
      ‖delta C hr hr1 x true t w v‖≤K*(1+‖(x,w)‖+‖v‖):=by
  obtain ⟨L,hL⟩:=row_space C hr hr1
  have hW(b:Bool)(j:Cube C.p):Continuous (fun u=>wgt C b u j):=by
    cases b
    · exact (show Differentiable ℝ (fun u=>wgt C false u j) from
        fun u=>(wgt_dot C u j).differentiableAt).continuous
    · exact wgt_cont C j
  have hb(b:Bool)(j:Cube C.p):∃m:ℝ,∀t∈Icc (0:ℝ) 1,‖wgt C b t j‖≤m:=
    isCompact_Icc.exists_bound_of_continuousOn (hW b j).continuousOn
  let B:=fun b j=>max 0 (hb b j).choose
  let Q:=fun j=>‖row C hr hr1 (0:E) j (0:Z)‖+(L:ℝ)
  let K₁:=∑j,B true j*Q j
  let K₂:=1+∑j,B false j*(L:ℝ)
  have hK₁:0≤K₁:=Finset.sum_nonneg (fun j _=>mul_nonneg (le_max_left _ _) (by positivity))
  have hK₂:0≤K₂:=add_nonneg zero_le_one (Finset.sum_nonneg (fun j _=>mul_nonneg (le_max_left _ _) (by positivity)))
  refine ⟨K₁+K₂,add_nonneg hK₁ hK₂,?_⟩
  intro t ht x w v
  have hDot:‖dotRow C hr hr1 x true t w‖≤K₁*(1+‖(x,w)‖):=by
    rw [dot_spare C hr hr1,Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _=>?_)
    rw [norm_smul]
    simpa only [mul_assoc] using
      mul_le_mul (((hb true j).choose_spec t ht).trans (le_max_right _ _))
        (hL j x w v).1 (norm_nonneg _) (le_max_left _ _)
  have hSpace:‖fderiv ℝ (clockRow C hr hr1 x true t) w v‖≤K₂*‖v‖:=by
    rw [value_space C hr hr1,add_mul,one_mul,Finset.sum_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _=>?_)))
    · exact norm_snd_le v
    · rw [norm_smul]
      simpa only [mul_assoc] using
        mul_le_mul (((hb false j).choose_spec t ht).trans (le_max_right _ _))
          (hL j x w v).2 (norm_nonneg _) (le_max_left _ _)
  unfold delta
  refine (norm_sub_le _ _).trans ((add_le_add hDot hSpace).trans ?_)
  let M:ℝ:=1+‖(x,w)‖+‖v‖
  have h₁:1+‖(x,w)‖≤M:=le_add_of_nonneg_right (norm_nonneg _)
  have h₂:‖v‖≤M:=by
    unfold M
    linarith only [norm_nonneg (x,w)]
  calc
    _≤K₁*M+K₂*M:=add_le_add (mul_le_mul_of_nonneg_left h₁ hK₁)
      (mul_le_mul_of_nonneg_left h₂ hK₂)
    _=_:=(add_mul K₁ K₂ M).symm

end
end ColdStartV13.VisitImpulseLocalDeltaGGrowth
#print axioms ColdStartV13.VisitImpulseLocalDeltaGGrowth.row_space
#print axioms ColdStartV13.VisitImpulseLocalDeltaGGrowth.actual
