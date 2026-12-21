import ColdStartV13.VisitImpulseLocalClockIntegrandForm

/-! Uniform qualitative growth for signed Fubini on each actual tape
fibre. This is NOT the numerical estimate: it is only an integrable
dominator for the original pre-IBP pathwise clock integral. -/
namespace ColdStartV13.VisitImpulseLocalClockIntegrandGrowth
open Set Finset Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableTree.Frame ColdStartV13.ComparisonImpulseGrowth
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.VisitCoefficients
open ColdStartV13.VisitContinuousReadoutGrowth ColdStartV13.ComparisonMomentStep
open ColdStartV13.VisitImpulseLocalLeadingClock ColdStartV13.VisitImpulseLocalClockJointRows
open ColdStartV13.VisitImpulseLocalClockCoefficients ColdStartV13.VisitLocalPositionClockEnergy
open ColdStartV13.ForceMixing ColdStartV13.GibbsCurvature ColdStartV13.GainSkewScalar ColdStartV13.LocalResidualNodes
open scoped NNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E
local notation "Y"=>E×Z

theorem rows_lip (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) :
    ∃L:ℝ≥0,∀j,LipschitzWith L (fun y:Y=>row C hr hr1 y.1 j y.2):=by
  let x:Y→E:=Prod.fst
  let w:Y→E:=fun a=>a.2.1
  let g:Y→E:=fun a=>a.2.2
  have hX:LipschitzWith 1 x:=LipschitzWith.prod_fst
  have hP:LipschitzWith 1 (Prod.snd:Y→Z):=LipschitzWith.prod_snd
  have hW₀:LipschitzWith 1 (Prod.fst:Z→E):=LipschitzWith.prod_fst
  have hG₀:LipschitzWith 1 (Prod.snd:Z→E):=LipschitzWith.prod_snd
  have hW:LipschitzWith 1 w:=by
    change LipschitzWith 1 (Prod.fst ∘ (Prod.snd:Y→Z))
    simpa only [one_mul] using hW₀.comp hP
  have hG:LipschitzWith 1 g:=by
    change LipschitzWith 1 (Prod.snd ∘ (Prod.snd:Y→Z))
    simpa only [one_mul] using hG₀.comp hP
  obtain ⟨K,hK⟩:=localRight_lipschitz C.p C.q C.L r hX hW hG
  have hS:=solve_lipschitz _ _ (C.frame.local_force_lip hr hr1)
    (C.frame.local_row r hr hr1) C.frame.local_contract
  let Krow:=C.frame.lip*(1*((1-C.frame.lip*C.frame.localBound)⁻¹*K))
  exact ⟨Krow,fun j=>(C.frame.local_force_lip hr hr1 j).comp
    ((pi_eval_lipschitz j).comp (hS.comp hK))⟩

theorem out_norm (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) :
    ∃K:ℝ≥0,∀x y:E,‖fderiv ℝ (out C r x) y‖≤↑K:=by
  have hq:0<C.q:=C.frame.q_pos
  have hqq:=C.frame.q_ceil
  have haux:0≤1-(C.q^2)^2:=by nlinarith [sq_nonneg C.q,mul_self_le_mul_self (sq_nonneg C.q) hqq]
  have hs:sqrt (1-(endpoint (C.q^2))^2)=C.q^2:=by
    rw [endpoint,sq_sqrt haux,sub_sub_cancel,sqrt_sq (sq_nonneg C.q)]
  have hp:0<r*C.q^2:=mul_pos hr (sq_pos_of_pos hq)
  have hl:r*C.q^2≤1:=(mul_le_of_le_one_right hr.le (hqq.trans (by norm_num))).trans hr1
  let L:ℝ≥0:=C.frame.lip*‖r*endpoint (C.q^2)‖₊
  refine ⟨L,fun x y=>norm_fderiv_le_of_lipschitz ℝ ?_⟩
  unfold out axisForce
  rw [hs,←force_eq C]
  let q:=r*endpoint (C.q^2)
  have hConst:LipschitzWith 0 (fun _ :E=>x):=LipschitzWith.const _
  have hId:LipschitzWith 1 (id:E→E):=LipschitzWith.id
  have hAffine:LipschitzWith ‖q‖₊ (fun y:E=>x+q • y):=by
    simpa using hConst.add (smul_lipschitz hId q)
  exact (C.frame.force_lip hp hl).comp hAffine

theorem degree_growth (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1):
    ∃K:ℝ,0≤K ∧ ∀t∈Icc (0:ℝ) 1,∀(x:E) (w v:Z),
      ‖VisitImpulseLocalClockIntegrandForm.raw C hr hr1 x t w v‖≤K*(1+‖(x,w)‖+‖v‖) :=by
  obtain ⟨L,hL⟩:=rows_lip C hr hr1
  obtain ⟨F,hF⟩:=out_norm C hr hr1
  let b:=fun j t=>wClockRate true C.p C.q C.L r t j
  let c:=fun j t=>wgt C true t j
  have B(j:Cube C.p):∃K:ℝ,∀t∈Icc (0:ℝ) 1,‖b j t‖≤K:=
    isCompact_Icc.exists_bound_of_continuousOn (position_rate C.p C.q C.L r j).continuousOn
  have D(j:Cube C.p):∃K:ℝ,∀t∈Icc (0:ℝ) 1,‖c j t‖≤K:=
    isCompact_Icc.exists_bound_of_continuousOn (wgt_cont C j).continuousOn
  let B₀:=fun j=>max 0 (B j).choose
  let D₀:=fun j=>max 0 (D j).choose
  let Q:=fun j=>‖row C hr hr1 (0:E) j (0:Z)‖+(L:ℝ)
  let K₁:=∑j,B₀ j*Q j
  let K₂:=∑j,D₀ j*(L:ℝ)
  have hK₁:0≤K₁:=Finset.sum_nonneg (fun j _=>mul_nonneg (le_max_left _ _) (by positivity))
  have hK₂:0≤K₂:=Finset.sum_nonneg (fun j _=>mul_nonneg (le_max_left _ _) (by positivity))
  refine ⟨(F:ℝ)*K₁+K₂,by positivity,?_⟩
  intro t ht x w v
  have hRow(j:Cube C.p):‖row C hr hr1 x j w‖≤Q j*(1+‖(x,w)‖):=by
    have h:= (hL j).dist_le_mul (x,w) (0:Y)
    rw [dist_eq_norm,dist_zero_right] at h
    have htri:=norm_sub_le (row C hr hr1 x j w-row C hr hr1 (0:E) j (0:Z))
      (-row C hr hr1 (0:E) j (0:Z))
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at htri
    change ‖row C hr hr1 x j w-row C hr hr1 (0:E) j (0:Z)‖≤_ at h
    let a:=‖row C hr hr1 (0:E) j (0:Z)‖
    let b₀:=‖(x,w)‖
    calc
      _≤(L:ℝ)*b₀+a:=htri.trans (add_le_add h le_rfl)
      _≤(a+(L:ℝ))*(1+b₀):=by
        rw [show (a+(L:ℝ))*(1+b₀)=(L:ℝ)*b₀+a+((L:ℝ)+a*b₀) by ring]
        exact le_add_of_nonneg_right (add_nonneg (by positivity)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hRowD(j:Cube C.p):‖fderiv ℝ (row C hr hr1 x j) w v‖≤(L:ℝ)*‖v‖:=by
    have hi:LipschitzWith 1 (fun z:Z=>(x,z)):=LipschitzWith.prodMk_left x
    have h:LipschitzWith L (row C hr hr1 x j):=by
      simpa only [mul_one,Function.comp_def] using (hL j).comp hi
    exact ((fderiv ℝ (row C hr hr1 x j) w).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ h) (norm_nonneg _))
  have hC:‖dotRow C hr hr1 x false t w‖≤K₁*(1+‖(x,w)‖):=by
    rw [position_rate_eq C hr hr1,Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _=>?_ )
    rw [norm_smul]
    simpa only [b,mul_assoc] using
      mul_le_mul (((B j).choose_spec t ht).trans (le_max_right _ _)) (hRow j) (norm_nonneg _) (le_max_left _ _)
  have hG:‖fderiv ℝ (dotRow C hr hr1 x true t) w v‖≤K₂*‖v‖:=by
    rw [dot_space C hr hr1,Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _=>?_ )
    rw [norm_smul]
    simpa only [c,mul_assoc] using
      mul_le_mul (((D j).choose_spec t ht).trans (le_max_right _ _)) (hRowD j) (norm_nonneg _) (le_max_left _ _)
  have hf:‖fderiv ℝ (out C r x) (clockRow C hr hr1 x false t w) (dotRow C hr hr1 x false t w)‖≤
      (F:ℝ)*(K₁*(1+‖(x,w)‖)):=
    ((fderiv ℝ (out C r x) (clockRow C hr hr1 x false t w)).le_opNorm _).trans
      (mul_le_mul (hF x _) hC (norm_nonneg _) (by positivity))
  unfold VisitImpulseLocalClockIntegrandForm.raw
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,show ‖-(1/2:ℝ)‖=1/2 by norm_num]
  refine (add_le_add (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ)≤1/2)) hG).trans ?_
  rw [add_mul]
  have hA:0≤(F:ℝ)*K₁:=mul_nonneg (by positivity) hK₁
  have hB:0≤(F:ℝ)*(K₁*(1+‖(x,w)‖)):=mul_nonneg (by positivity)
    (mul_nonneg hK₁ (by positivity))
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hK₂)
  · calc
      _≤(F:ℝ)*(K₁*(1+‖(x,w)‖)):=mul_le_of_le_one_left hB (by norm_num)
      _=(F:ℝ)*K₁*(1+‖(x,w)‖):=by ring
      _≤_:=mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hA
  · linarith only [norm_nonneg (x,w)]
end
end ColdStartV13.VisitImpulseLocalClockIntegrandGrowth
#print axioms ColdStartV13.VisitImpulseLocalClockIntegrandGrowth.rows_lip
#print axioms ColdStartV13.VisitImpulseLocalClockIntegrandGrowth.out_norm
#print axioms ColdStartV13.VisitImpulseLocalClockIntegrandGrowth.degree_growth
