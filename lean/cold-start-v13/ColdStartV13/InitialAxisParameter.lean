import ColdStartV13.InitialAxisOriginalProfile
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Appendix A initial-axis parameter seeds: the exact half-time chain,
collinear first variation, and all normalized scalar coefficient jets.
These are not a bound on the high-order derivative of the force. -/
namespace ColdStartV13.InitialAxisParameter
open Set Function MeasureTheory
open ColdStartV13.InitialAxisL2Fit ColdStartV13.InitialAxisOriginalProfile
open ColdStartV13.GainActualForwardClock ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open scoped Topology
noncomputable section

theorem radius_exact {v : ℝ} (hv : v∈Icc (0:ℝ) 1) :
    Real.sqrt (3/4)≤rad v ∧
    HasDerivAt rad (-(v/(4*rad v))) v ∧
    |-(v/(4*rad v))|≤1/2 := by
  have hn : 3/4≤1-(v/2)^2 := by
    nlinarith [mul_nonneg hv.1 (sub_nonneg.mpr hv.2)]
  have hp : 0<1-(v/2)^2 := by linarith
  have hr : 0<rad v := Real.sqrt_pos.mpr hp
  have hh : (1/2:ℝ)≤rad v := by
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hs : HasDerivAt (fun w : ℝ=>1-(w/2)^2) (-(v/2)) v := by
    convert (((hasDerivAt_id v).div_const 2).pow 2).const_sub 1 using 1
    · funext w
      simp only [id_eq,Pi.pow_apply]
    · norm_num [id_eq]
      ring
  refine ⟨Real.sqrt_le_sqrt hn,?_,?_⟩
  · have h := hs.sqrt hp.ne'
    convert h using 1
    · rfl
    · rw [show Real.sqrt (1-(v/2)^2)=rad v from rfl]
      field_simp [hr.ne']
      ring
  · rw [abs_neg,abs_of_nonneg (div_nonneg hv.1 (by positivity))]
    exact (div_le_iff₀ (by positivity)).2 (by linarith [hv.2])

private def inverseJet (c : ℝ) (j : ℕ) (v : ℝ) : ℝ :=
  ((j.factorial:ℕ):ℝ)*c^j/(1-c*v)^(j+1)

private theorem inverseJet_deriv (c : ℝ) (j : ℕ) {v : ℝ} (h : 1-c*v≠0) :
    HasDerivAt (inverseJet c j) (inverseJet c (j+1) v) v := by
  have h₀ := ((hasDerivAt_id v).const_mul c).const_sub 1
  have h₁ := (h₀.inv h).pow (j+1)
  have h₂ := h₁.const_mul (((j.factorial:ℕ):ℝ)*c^j)
  convert h₂ using 1
  · funext x
    simp [inverseJet,div_eq_mul_inv,inv_pow]
  · simp only [inverseJet,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      Nat.add_sub_cancel, id_eq,neg_neg,Pi.inv_apply]
    rw [pow_succ c j,show j+1+1=j+2 by omega,pow_add _ j 2,inv_pow]
    field_simp [h,pow_ne_zero _ h]

/-- Coefficients of the source normalized h/ρ², with no hidden
mixed-angle channel: h=u/2 and ρ²=1-v²/4. -/
def normalizedTangentJet (u : ℝ) (j : ℕ) (v : ℝ) : ℝ :=
  (u/4)*(inverseJet (1/2) j v+inverseJet (-1/2) j v)

theorem normalizedTangent_value (u : ℝ) {v : ℝ} (hv : v∈Ioo (-2:ℝ) 2) :
    normalizedTangentJet u 0 v=(u/2)/(rad v)^2 := by
  have h : 0<1-(v/2)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hv.2) (show 0<2+v by linarith [hv.1])]
  have h₁ : (1-(1/2:ℝ)*v)≠0 := by linarith [hv.2]
  have h₂ : (1-(-1/2:ℝ)*v)≠0 := by linarith [hv.1]
  unfold normalizedTangentJet inverseJet rad
  rw [Real.sq_sqrt h.le]
  norm_num only [Nat.factorial_zero,Nat.cast_one,pow_zero,one_mul,zero_add,pow_one]
  have p : 2-v≠0 := by linarith [hv.2]
  have q : 2+v≠0 := by linarith [hv.1]
  have rq : 4-v^2≠0 := by nlinarith only [h]
  field_simp [h.ne',h₁,h₂,p,q,rq]
  ring_nf
  field_simp [rq]
  ring

theorem normalizedTangent_hasDerivAt (u : ℝ) (j : ℕ) {v : ℝ}
    (hv : v∈Icc (0:ℝ) 1) :
    HasDerivAt (normalizedTangentJet u j) (normalizedTangentJet u (j+1) v) v := by
  exact ((inverseJet_deriv (1/2) j (by linarith [hv.2])).add
    (inverseJet_deriv (-1/2) j (by linarith [hv.1]))).const_mul (u/4)

theorem normalizedTangent_deriv_open (u : ℝ) (j : ℕ) {v : ℝ}
    (hv : v∈Ioo (-2:ℝ) 2) :
    HasDerivAt (normalizedTangentJet u j) (normalizedTangentJet u (j+1) v) v := by
  exact ((inverseJet_deriv (1/2) j (by linarith [hv.2])).add
    (inverseJet_deriv (-1/2) j (by linarith [hv.1]))).const_mul (u/4)

theorem normalizedTangent_iteratedDeriv (u : ℝ) (j : ℕ) {v : ℝ}
    (hv : v∈Ioo (-2:ℝ) 2) :
    iteratedDeriv j (normalizedTangentJet u 0) v=normalizedTangentJet u j v := by
  induction j generalizing v with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have h : iteratedDeriv j (normalizedTangentJet u 0)=ᶠ[𝓝 v] normalizedTangentJet u j := by
      filter_upwards [isOpen_Ioo.mem_nhds hv] with w hw
      exact ih hw
    exact h.deriv_eq.trans (normalizedTangent_deriv_open u j hv).deriv

theorem normalizedTangent_actual_iteratedDeriv (u : ℝ) (j : ℕ) {v : ℝ}
    (hv : v∈Ioo (-2:ℝ) 2) :
    iteratedDeriv j (fun w => (u/2)/(rad w)^2) v=normalizedTangentJet u j v := by
  have hEq : (fun w => (u/2)/(rad w)^2)=ᶠ[𝓝 v] normalizedTangentJet u 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hv] with w hw
    exact (normalizedTangent_value u hw).symm
  exact (hEq.iteratedDeriv_eq j).trans (normalizedTangent_iteratedDeriv u j hv)

private theorem inverseJet_bound {c : ℝ} (hc : |c|=1/2) (j : ℕ)
    {v : ℝ} (hv : v∈Icc (0:ℝ) 1) : |inverseJet c j v|≤2*(j.factorial:ℝ) := by
  have hcv : c*v≤1/2 := by
    calc
      _ ≤ |c*v| := le_abs_self _
      _ = (1/2)*v := by rw [abs_mul,hc,abs_of_nonneg hv.1]
      _ ≤ _ := by linarith [hv.2]
  have hq : (1/2:ℝ)≤1-c*v := by linarith
  have hp : 0<1-c*v := by linarith
  unfold inverseJet
  rw [abs_div,abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg _),hc,abs_pow,abs_of_pos hp]
  calc
    _ ≤ ((j.factorial:ℝ)*(1/2:ℝ)^j)/(1/2:ℝ)^(j+1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by norm_num) hq _)
    _ = _ := by rw [pow_succ]; field_simp [pow_ne_zero _ (by norm_num : (1/2:ℝ)≠0)]

/-- The complete literal pure parameter coefficient tower; in
particular j!≤L^j when j≤L, the needed Appendix A budget. -/
theorem normalizedTangent_jet_bound {u v : ℝ} (hu : u∈Icc (0:ℝ) 1)
    (hv : v∈Icc (0:ℝ) 1) (j : ℕ) :
    |normalizedTangentJet u j v|≤(j.factorial:ℝ) := by
  have h₁ := inverseJet_bound (c:=1/2) (by norm_num) j hv
  have h₂ := inverseJet_bound (c:=-1/2) (by norm_num) j hv
  unfold normalizedTangentJet
  rw [abs_mul,abs_of_nonneg (by linarith [hu.1])]
  calc
    _ ≤ (u/4)*(|inverseJet (1/2) j v|+|inverseJet (-1/2) j v|) :=
      mul_le_mul_of_nonneg_left (abs_add_le ..) (by linarith [hu.1])
    _ ≤ (1/4)*(2*(j.factorial:ℝ)+2*(j.factorial:ℝ)) :=
      mul_le_mul (by linarith [hu.2]) (add_le_add h₁ h₂) (by positivity) (by positivity)
    _ = _ := by ring

theorem normalizedTangent_scheduled_bound {u v : ℝ} (hu : u∈Icc (0:ℝ) 1)
    (hv : v∈Icc (0:ℝ) 1) {j L : ℕ} (hj : j≤L) :
    |normalizedTangentJet u j v|≤(L:ℝ)^j := by
  have h := j.factorial_le_pow.trans (Nat.pow_le_pow_left hj j)
  exact (normalizedTangent_jet_bound hu hv j).trans (by exact_mod_cast h)

theorem initial_gain_actual_scalar_budget {u v : ℝ} (hu : u∈Icc (0:ℝ) 1)
    (hv : v∈Icc (0:ℝ) 1) {j L : ℕ} (hj : j≤L) :
    |iteratedDeriv j (fun w => (u/2)/(rad w)^2) v|≤(L:ℝ)^j := by
  rw [normalizedTangent_actual_iteratedDeriv u j
    (show v∈Ioo (-2:ℝ) 2 from ⟨by linarith [hv.1],by linarith [hv.2]⟩)]
  exact normalizedTangent_scheduled_bound hu hv hj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The exact initial normalized time derivative, including the radius
term on the actual moving center. -/
theorem actual_initial_force_hasDerivAt {U : E→ℝ} {κ a b e : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hU : ContDiff ℝ 1 U)
    (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) (hb : 1/2<b) (he : 0<e)
    (A : ℝ→ℝ→E→E→E)
    (hDt : ∀ t∈Ioo (-b) b,∀ θ,|θ|≤e → ∀ y w,
      HasDerivAt (fun v=>A v θ y w)
       (-(1:ℝ) • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (1*Real.sqrt (1-t^2-θ^2)) (y+(1*t) • A t θ y w)) t)
    (p : E×E) {v : ℝ} (hv : v∈Icc (0:ℝ) 1) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F
    let Q := fun w => axisForceRead U a A Prod.fst Prod.snd w p
    let Y := fun w => axisCenter A Prod.fst Prod.snd w p
    HasDerivAt (fun w=>A (w/2) 0 p.1 p.2) (-(1/2:ℝ) • Q v) v ∧
    HasDerivAt Y ((1/2:ℝ) • A (v/2) 0 p.1 p.2-(v/4) • Q v) v ∧
    HasDerivAt Q ((fderiv ℝ (uncurry f) (rad v,Y v))
      (-(v/(4*rad v)), (1/2:ℝ) • A (v/2) 0 p.1 p.2-(v/4) • Q v)) v := by
  intro F f Q Y
  have hvb : v/2∈Ioo (-b) b := ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hRaw := hDt (v/2) hvb 0 (by simpa using he.le) p.1 p.2
  have hT := (hasDerivAt_id v).div_const 2
  have hAp : HasDerivAt (fun w=>A (w/2) 0 p.1 p.2) (-(1/2:ℝ) • Q v) v := by
    have h := hRaw.scomp v hT
    simp only [one_mul,zero_pow (by decide : (2:ℕ)≠0),sub_zero,
      smul_smul,mul_neg,mul_one,id_eq] at h
    exact h
  have hY : HasDerivAt Y ((1/2:ℝ) • A (v/2) 0 p.1 p.2-(v/4) • Q v) v := by
    have h := (hT.smul hAp).const_add p.1
    change HasDerivAt Y _ v at h
    convert h using 1
    rw [id_eq,smul_smul,show v/2 * -(1/2:ℝ)= -(v/4) by ring,neg_smul]
    abel
  have hrad : 0<rad v := (by
    have h := (radius_exact hv).1
    exact (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3/4)).trans_le h)
  have hPt : (rad v,Y v)∈Ioi (0:ℝ) ×ˢ (univ : Set E) := ⟨hrad,mem_univ _⟩
  have hDiff := actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 1
  have hD := ((hDiff (rad v,Y v) hPt).contDiffAt
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds hPt)).differentiableAt one_ne_zero
  refine ⟨hAp,hY,?_⟩
  change HasDerivAt ((uncurry f) ∘ fun w => (rad w,Y w)) _ v
  exact hD.hasFDerivAt.comp_hasDerivAt v ((radius_exact hv).2.1.prodMk hY)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Exact absence of S on the initial scalar ray: h and the prefix
velocity are collinear in the one Gaussian input coordinate. -/
theorem collinear_source_S_zero (u v : ℝ) (H : E→L[ℝ]E) :
    (u/2) • ((v/2) • H) - (v/2) • ((u/2) • H) = 0 := by
  rw [smul_smul,smul_smul,mul_comm (u/2),sub_self]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Rescaling the exact normalized gain ODE to any prefix leaves the
center/Gaussian variation correction V identically zero before
taking any spatial or Gaussian derivatives. -/
theorem zero_initial_prefix_correction (B Q : ℝ→E) (x : E) {u v : ℝ}
    (hB : HasDerivAt B (-(1/2:ℝ) • Q (u*v)) (u*v))
    (J : E×E→L[ℝ](E×E)) :
    let Y := fun w => (x,B (u*w))
    J (deriv Y v+(0,(u/2) • Q (u*v)))=0 := by
  intro Y
  have hRead : HasDerivAt (fun w=>B (u*w)) (-(u/2) • Q (u*v)) v := by
    have h := hB.scomp v ((hasDerivAt_id v).const_mul u)
    simpa only [Function.comp_def,id_eq,smul_smul,mul_one,show u* -(1/2:ℝ)= -(u/2) by ring] using h
  have hY : HasDerivAt Y (0,-(u/2) • Q (u*v)) v := (hasDerivAt_const v x).prodMk hRead
  rw [hY.deriv,neg_smul]
  have h0 : ((0:E),(0:E))=(0:E×E) := by ext <;> simp
  rw [Prod.mk_add_mk,zero_add,neg_add_cancel,h0,map_zero]

end
end ColdStartV13.InitialAxisParameter

#print axioms ColdStartV13.InitialAxisParameter.normalizedTangent_hasDerivAt
#print axioms ColdStartV13.InitialAxisParameter.normalizedTangent_scheduled_bound
#print axioms ColdStartV13.InitialAxisParameter.actual_initial_force_hasDerivAt
#print axioms ColdStartV13.InitialAxisParameter.collinear_source_S_zero
#print axioms ColdStartV13.InitialAxisParameter.normalizedTangent_iteratedDeriv
#print axioms ColdStartV13.InitialAxisParameter.normalizedTangent_actual_iteratedDeriv
#print axioms ColdStartV13.InitialAxisParameter.zero_initial_prefix_correction
#print axioms ColdStartV13.InitialAxisParameter.radius_exact
#print axioms ColdStartV13.InitialAxisParameter.initial_gain_actual_scalar_budget
