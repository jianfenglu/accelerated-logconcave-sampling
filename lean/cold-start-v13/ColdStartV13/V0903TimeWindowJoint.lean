import ColdStartV13.V0903TimeWindow
import ColdStartV13.VisitTerminalBetaGaussianCoercive
import ColdStartV13.SourceGaussianTails

namespace ColdStartV13.V0903TimeWindowJoint
open Real Set Filter MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.V0903TimeWindow (window clockScore window_derivative)
open ColdStartV13.VisitTerminalBetaGaussianCoercive (decay decay_pos upper_energy lower_energy)
open scoped Topology
noncomputable section
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] {d : ℕ}
local notation "X" => Space d

private theorem clock_bound {u du K : ℝ} (hu : 0<u) (hK : 1≤K) (hi : u⁻¹≤K) (hd : |du|≤K)
    (A V : S→L[ℝ]X) (hA : ‖A‖≤K) (hV : ‖V‖≤K) (z : S×X) :
    |clockScore u du (A z.1) (V z.1) z.2|≤
      ((K+1)*K*K+(K+1)^2*K^3+(Module.finrank ℝ X:ℝ)*K^2)*(1+‖z‖)^2 := by
  let r := 1+‖z‖
  have hK₀ : 0≤K := by linarith
  have hr : 1≤r := le_add_of_nonneg_right (norm_nonneg _)
  have h₁ : ‖z.1‖≤r := (norm_fst_le z).trans (le_add_of_nonneg_left zero_le_one)
  have h₂ : ‖z.2‖≤r := (norm_snd_le z).trans (le_add_of_nonneg_left zero_le_one)
  have ha : ‖A z.1-z.2‖≤(K+1)*r := by
    have h := (A.le_opNorm z.1).trans (mul_le_mul hA h₁ (norm_nonneg _) hK₀)
    simpa only [add_mul,one_mul] using (norm_sub_le (A z.1) z.2).trans (add_le_add h h₂)
  have hv : ‖V z.1‖≤K*r := (V.le_opNorm _).trans (mul_le_mul hV h₁ (norm_nonneg _) hK₀)
  let q : ℝ := Module.finrank ℝ X
  have hq : 0≤q := Nat.cast_nonneg _
  have e₁ : |-inner ℝ (A z.1-z.2) (V z.1)/u|≤((K+1)*r)*(K*r)*K := by
    rw [abs_div,abs_neg,abs_of_pos hu,div_eq_mul_inv]
    exact mul_le_mul ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul ha hv (norm_nonneg _) (by positivity))) hi (inv_nonneg.mpr hu.le) (by positivity)
  have e₂ : |‖A z.1-z.2‖^2*du/(2*u^2)|≤((K+1)*r)^2*K*K^2 := by
    rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_pos (by positivity : 0<2*u^2)]
    have h : ‖A z.1-z.2‖^2*|du|≤((K+1)*r)^2*K := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha 2) hd
      (abs_nonneg _) (sq_nonneg _)
    have h' : (2*u^2)⁻¹≤K^2 := (by
      rw [inv_pow]
      exact inv_anti₀ (sq_pos_of_pos hu) (by linarith [sq_nonneg u]) : (2*u^2)⁻¹≤(u⁻¹)^2).trans
        (pow_le_pow_left₀ (inv_nonneg.mpr hu.le) hi 2)
    rw [div_eq_mul_inv];exact mul_le_mul h h' (by positivity) (by positivity)
  have e₃ : |(-q/2)*du/u|≤q*K^2*r^2 := by
    rw [abs_div,abs_mul,abs_div,abs_neg,abs_of_nonneg hq,abs_of_pos hu,abs_of_pos (by norm_num : (0:ℝ)<2),div_eq_mul_inv]
    have h : q/2 * |du| * u⁻¹≤q*K*K := mul_le_mul
      (mul_le_mul (by linarith : q/2≤q) hd (abs_nonneg _) hq) hi (by positivity) (by positivity)
    exact h.trans ((le_of_eq (by ring : q*K*K=q*K^2)).trans
      (le_mul_of_one_le_right (mul_nonneg hq (sq_nonneg K)) (one_le_pow₀ hr)))
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add e₁ e₂)) e₃)).trans
    (le_of_eq (by change _=((K+1)*K*K+(K+1)^2*K^3+q*K^2)*r^2;ring))

/-- Attach one of the two actual physical Gaussian windows to the old Haar
density and its signed time derivative. The result is closed under a second
application, so the two changing old rows are never treated as independent
of the old bank. -/
theorem append (f j : ℝ→S→ℝ) (A : ℝ→S→L[ℝ]X) (u : ℝ→ℝ) {s : ℝ}
    (hA : ContDiffAt ℝ 1 A s) (hu : ContDiffAt ℝ 1 u s) (hp : 0<u s)
    {L U H a b : ℝ} (hL : 0<L) (hU : 0<U) (hH : 0≤H) (ha : 0<a) (hb : 0<b)
    (hOld : ∀ᶠ t in 𝓝 s,Continuous (f t) ∧ Continuous (j t) ∧ ∀z,HasDerivAt (fun v=>f v z) (j t z) t ∧
      L*exp (-b*‖z‖^2)≤f t z ∧ f t z≤U*exp (-a*‖z‖^2) ∧ ‖j t z‖≤H*exp (-a*‖z‖^2)) :
    let F := fun t (w:S×X)=>f t w.1*window (u t) (A t w.1) w.2
    let J := fun t (w:S×X)=>(j t w.1+f t w.1*clockScore (u t) (deriv u t) (A t w.1) (deriv A t w.1) w.2)*
      window (u t) (A t w.1) w.2
    ∃ L'>0,∃ U'>0,∃ H'≥0,∃ a'>0,∃ b'>0,∀ᶠ t in 𝓝 s,Continuous (F t) ∧ Continuous (J t) ∧
      ∀w,HasDerivAt (fun v=>F v w) (J t w) t ∧
      L'*exp (-b'*‖w‖^2)≤F t w ∧ F t w≤U'*exp (-a'*‖w‖^2) ∧ ‖J t w‖≤H'*exp (-a'*‖w‖^2) := by
  intro F J
  let C := (((sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ X)
  let N := fun t=>C*(u t)^(-(Module.finrank ℝ X:ℝ)/2)
  have nP : 0<N s := mul_pos (by dsimp [C];positivity) (rpow_pos_of_pos hp _)
  have nC : ContinuousAt N s := continuousAt_const.mul (hu.continuousAt.rpow_const (Or.inl hp.ne'))
  let D := u s/2
  let V := u s+1
  have hD : 0<D := half_pos hp
  have hV : 0<V := by dsimp [V];linarith
  let bound := fun t=>1+‖A t‖+‖deriv A t‖+|deriv u t|+D⁻¹
  let K := bound s+1
  have K1 : 1≤K := by dsimp [K,bound];linarith [norm_nonneg (A s),norm_nonneg (deriv A s),abs_nonneg (deriv u s),inv_nonneg.mpr hD.le]
  have hK := zero_le_one.trans K1
  have cB : ContinuousAt bound s := (((continuousAt_const.add hA.continuousAt.norm).add
    ((hA.derivWithin (m:=0) (by norm_num)).continuousAt.norm)).add
    ((hu.derivWithin (m:=0) (by norm_num)).continuousAt.abs)).add continuousAt_const
  let d₀ := min (decay a K V) (a/2)
  have hd₀ : 0<d₀ := lt_min (decay_pos ha hV) (half_pos ha)
  let b₀ := (b+K^2/D)+1/D
  have hb₀ : 0<b₀ := by dsimp [b₀];positivity
  let P := N s/2
  let Q := 2*N s
  have hP : 0<P := half_pos nP
  have hQ : 0<Q := by dsimp [Q];positivity
  let G := (K+1)*K*K+(K+1)^2*K^3+(Module.finrank ℝ X:ℝ)*K^2
  have hG : 0≤G := by dsimp [G]; positivity
  obtain ⟨Z,hZ,absorb⟩ := SourceGaussianTails.polynomial_absorbed_in_gaussian hd₀ 2
  refine ⟨L*P,mul_pos hL hP,U*Q,mul_pos hU hQ,(H+U*G)*Q*Z,by positivity,d₀/2,half_pos hd₀,b₀,hb₀,?_⟩
  filter_upwards [hOld,hA.eventually (by simp),hu.eventually (by simp),
    cB.eventually_lt continuousAt_const (lt_add_one (bound s)),
    continuousAt_const.eventually_lt hu.continuousAt (half_lt_self hp),
    hu.continuousAt.eventually_lt continuousAt_const (lt_add_one (u s)),
    continuousAt_const.eventually_lt nC (half_lt_self nP),
    nC.eventually_lt continuousAt_const (by dsimp [Q];linarith : N s<Q)] with t ht at' ut kB lo hi pN qN
  have utP := hD.trans lo
  have hAb : ‖A t‖≤K := by dsimp only [bound] at kB;linarith [norm_nonneg (deriv A t),abs_nonneg (deriv u t),inv_nonneg.mpr hD.le]
  have hVb : ‖deriv A t‖≤K := by dsimp only [bound] at kB;linarith [norm_nonneg (A t),abs_nonneg (deriv u t),inv_nonneg.mpr hD.le]
  have hub : |deriv u t|≤K := by dsimp only [bound] at kB;linarith [norm_nonneg (A t),norm_nonneg (deriv A t),inv_nonneg.mpr hD.le]
  have hib : (u t)⁻¹≤K := (inv_anti₀ hD lo.le).trans (by dsimp only [bound] at kB;linarith [norm_nonneg (A t),norm_nonneg (deriv A t),abs_nonneg (deriv u t)])
  have cW : Continuous (fun w:S×X=>window (u t) (A t w.1) w.2) := by unfold window;fun_prop
  have cS : Continuous (fun w:S×X=>clockScore (u t) (deriv u t) (A t w.1) (deriv A t w.1) w.2) := by unfold clockScore;fun_prop
  refine ⟨(ht.1.comp continuous_fst).mul cW,((ht.2.1.comp continuous_fst).add ((ht.1.comp continuous_fst).mul cS)).mul cW,?_⟩
  intro w
  have dW : HasDerivAt (fun t=>window (u t) (A t w.1) w.2)
      (window (u t) (A t w.1) w.2*clockScore (u t) (deriv u t) (A t w.1) (deriv A t w.1) w.2) t := window_derivative (ut.differentiableAt one_ne_zero).hasDerivAt
    ((apply ℝ X w.1).hasFDerivAt.comp_hasDerivAt t (at'.differentiableAt one_ne_zero).hasDerivAt) utP w.2
  have hj := ht.2.2 w.1
  refine ⟨(hj.1.mul dW).congr_deriv (by dsimp only [J];ring),?_⟩
  let z := w.1
  let y := w.2
  let E := ‖A t z-y‖^2/(2*u t)
  let W := window (u t) (A t z) y
  have wEq : W=N t*exp (-E) := by dsimp only [W,window,N,E,C];simp only [neg_div]
  have wp : 0<W := wEq ▸ mul_pos (hP.trans pN) (exp_pos _)
  have hm : ‖A t z‖≤K*‖z‖ := (A t |>.le_opNorm z).trans (mul_le_mul_of_nonneg_right hAb (norm_nonneg _))
  have hhi := upper_energy ha hK utP hi.le (norm_nonneg z) (A t z) y hm
  have hlow := lower_energy hK hD lo.le (norm_nonneg z) (A t z) y hm
  have whi : d₀*‖w‖^2≤a*‖z‖^2+E := by
    have e : ‖A t z-y‖^2/(4*u t)≤E := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have hh : d₀*‖w‖^2≤decay a K V*‖y‖^2+(a/2)*‖z‖^2 := by
      rw [Prod.norm_def];change d₀*(max ‖z‖ ‖y‖)^2≤_
      rcases le_total ‖z‖ ‖y‖ with h|h
      · rw [max_eq_right h];exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
          (le_add_of_nonneg_right (mul_nonneg (half_pos ha).le (sq_nonneg _)))
      · rw [max_eq_left h];exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
          (le_add_of_nonneg_left (mul_nonneg (decay_pos ha hV).le (sq_nonneg _)))
    linarith only [hhi,e,hh]
  have wlo : b*‖z‖^2+E≤b₀*‖w‖^2 := by
    have hZ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_fst_le w)
    have hY := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_snd_le w)
    change ‖z‖^2≤‖w‖^2 at hZ
    change ‖y‖^2≤‖w‖^2 at hY
    change E≤K^2/D*‖z‖^2+‖y‖^2/D at hlow
    have hr := mul_le_mul_of_nonneg_left hZ (by positivity : 0≤b+K^2/D)
    have hy := div_le_div_of_nonneg_right hY hD.le
    dsimp only [b₀];simp only [div_eq_mul_inv] at hr hy hlow ⊢;nlinarith only [hr,hy,hlow]
  have upper : exp (-a*‖z‖^2)*W≤Q*exp (-d₀*‖w‖^2) := by
    rw [wEq,mul_left_comm,←exp_add]; exact mul_le_mul qN.le (exp_le_exp.mpr (by linarith only [whi])) (exp_pos _).le hQ.le
  have lower : P*exp (-b₀*‖w‖^2)≤exp (-b*‖z‖^2)*W := by
    rw [wEq,mul_left_comm,←exp_add]; exact mul_le_mul pN.le (exp_le_exp.mpr (by linarith only [wlo])) (exp_pos _).le (hP.trans pN).le
  have pf : 0≤f t z := (mul_pos hL (exp_pos _)).le.trans hj.2.1
  have du : ‖j t z‖≤H*exp (-a*‖z‖^2) := hj.2.2.2
  have hrate : |clockScore (u t) (deriv u t) (A t z) (deriv A t z) y|≤G*(1+‖w‖)^2 := clock_bound utP K1 hib hub _ _ hAb hVb w
  let rad := (1+‖w‖)^2
  have hr : 1≤rad := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg w))
  refine ⟨?_,?_,?_⟩
  · change _≤f t z*W;rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left lower hL.le).trans (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right hj.2.1 wp.le)
  · change f t z*W≤_
    calc
      _ ≤ U*(exp (-a*‖z‖^2)*W) := by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right hj.2.2.1 wp.le
      _ ≤ U*(Q*exp (-d₀*‖w‖^2)) := mul_le_mul_of_nonneg_left upper hU.le
      _ ≤ _ := by rw [←mul_assoc];apply mul_le_mul_of_nonneg_left _ (mul_pos hU hQ).le;apply exp_le_exp.mpr;nlinarith only [mul_nonneg hd₀.le (sq_nonneg ‖w‖)]
  · change ‖(j t z+f t z*_) * W‖≤_
    rw [norm_mul,norm_of_nonneg wp.le]
    apply le_trans (mul_le_mul_of_nonneg_right (norm_add_le _ _) wp.le)
    rw [norm_mul,norm_of_nonneg pf,Real.norm_eq_abs]
    have hjR : H≤H*rad := le_mul_of_one_le_right hH hr
    have ha₀ : 0≤(H+U*G)*rad := by positivity
    calc
      _ ≤ ((H*rad)*exp (-a*‖z‖^2)+(U*exp (-a*‖z‖^2))*(G*rad))*W :=
        mul_le_mul_of_nonneg_right (add_le_add (du.trans (mul_le_mul_of_nonneg_right hjR (exp_pos _).le))
          (mul_le_mul hj.2.2.1 hrate (abs_nonneg _) (by positivity))) wp.le
      _ = ((H+U*G)*rad)*(exp (-a*‖z‖^2)*W) := by ring
      _ ≤ ((H+U*G)*rad)*(Q*exp (-d₀*‖w‖^2)) := mul_le_mul_of_nonneg_left upper ha₀
      _ = ((H+U*G)*Q)*(rad*exp (-d₀*‖w‖^2)) := by ring
      _ ≤ ((H+U*G)*Q)*(Z*exp (-(d₀/2)*‖w‖^2)) :=
        mul_le_mul_of_nonneg_left (absorb ‖w‖ (norm_nonneg _)) (by positivity)
      _ = _ := by ring

end
end ColdStartV13.V0903TimeWindowJoint
#print axioms ColdStartV13.V0903TimeWindowJoint.append
