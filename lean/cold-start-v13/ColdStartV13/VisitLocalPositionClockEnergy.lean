import ColdStartV13.VisitLocalMomentumTableEnergy
import ColdStartV13.LocalZeroGainClock

/-! The W velocities of both actual fitted local clock endpoints.
All rates are literal readouts of the one signed implicit cube, with
the same tested physical Hessian sum used for the G velocity. -/

open private ColdStartV13.VisitCoefficients.tensor_le ColdStartV13.VisitCoefficients.prim
  from ColdStartV13.VisitCoefficients
open private ColdStartV13.LocalResidualNodes.prim_hasDerivAt from ColdStartV13.LocalResidualNodes

namespace ColdStartV13.VisitLocalPositionClockEnergy

open Set Finset MeasureTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.VisitCoefficients
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitLocalMomentumTableEnergy ColdStartV13.QuadratureTail
open scoped ContDiff InnerProduct NNReal

noncomputable section

def timeSlope (n : ℕ) (u : ℝ) := readRow n (fun j=>modeSlope j u)

theorem value_hasDerivAt_timeSlope (n : ℕ) (u : ℝ) (i : Index n) :
    HasDerivAt (fun t=>value n t i) (timeSlope n u i) u := by
  unfold value timeSlope readRow datumWeight
  exact HasDerivAt.fun_sum fun j _ => (mode_hasDerivAt j u).mul_const _

set_option maxHeartbeats 600000 in
theorem timeSlope_norm {n : ℕ} (hn : 0<n) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    normRow (timeSlope n u)≤4*(n:ℝ)^2 := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hn₁ : (1:ℝ)≤n := by exact_mod_cast hn
  apply (sq_le_sq₀ (normRow_nn _) (by positivity)).mp
  refine (readRow_sq n hn _).trans ?_
  have hAbs (j : ℕ) (hj : j∈range (n+1)) : (modeSlope j u)^2≤(2*(n:ℝ)^2)^2 := by
    have hj₀ : j≤n := by have := mem_range.mp hj; omega
    have h := (abs_modeSlope_le j hu).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg j)
        (show (j:ℝ)≤n by exact_mod_cast hj₀) 2) (by norm_num : (0:ℝ)≤2))
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr h
  have hh' : (∑ j ∈ range (n+1), (modeSlope j u)^2)≤((n:ℝ)+1)*(2*(n:ℝ)^2)^2 := by
    exact (Finset.sum_le_sum hAbs).trans_eq (by simp)
  refine (mul_le_mul_of_nonneg_left hh' (by positivity)).trans ?_
  have hF : (2/(n:ℝ))*((n:ℝ)+1)≤4 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hn']
    linarith
  calc
    _ = ((2/(n:ℝ))*((n:ℝ)+1))*(2*(n:ℝ)^2)^2 := by ring
    _ ≤ 4*(2*(n:ℝ)^2)^2 := mul_le_mul_of_nonneg_right hF (sq_nonneg _)
    _ = _ := by ring

def gainTimeStripe (p : ℕ) (R u : ℝ) : Cube p→ℝ :=
  tensor p (timeSlope ((2^p)^2) u) (integ (2^p) (gradeWeight p R) 1) (value (2^p) (1/2))

def angleTimeStripe (p : ℕ) (R u : ℝ) : Cube p→ℝ :=
  tensor p (value ((2^p)^2) u) (integ (2^p) (gradeWeight p R) 1) (slopeMid (2^p))

def wClockRate (terminal : Bool) (p : ℕ) (q L r u : ℝ) (j : Cube p) : ℝ :=
  (if terminal then 0 else r*gainTimeStripe p (q^2) u j) -
    ((1/2)/((q^2)^2/L))*angleTimeStripe p (q^2) u j

theorem dRow_hasDerivAt_time (p : ℕ) (R u : ℝ) (j : Cube p) :
    HasDerivAt (fun t=>dRow p R t 1 (1/2) j) (gainTimeStripe p R u j) u := by
  unfold dRow gainTimeStripe tensor
  exact ((value_hasDerivAt_timeSlope ((2^p)^2) u j.1).mul_const _).mul_const _

theorem zdRow_hasDerivAt_time (p : ℕ) (R u : ℝ) (j : Cube p) :
    HasDerivAt (fun t=>zdRow p R t j) (angleTimeStripe p R u j) u := by
  unfold zdRow angleTimeStripe tensor
  exact ((ColdStartV13.LocalResidualNodes.prim_hasDerivAt ((2^p)^2) j.1 u).mul_const _).mul_const _

theorem zeroRowW_hasDerivAt_time (p : ℕ) (q L r u : ℝ) (j : Cube p) :
    HasDerivAt (fun t=>zeroRowW p q L r t j) (wClockRate false p q L r u j) u := by
  unfold zeroRowW wClockRate
  simp only [Bool.false_eq_true,ite_false,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  exact (((dRow_hasDerivAt_time p (q^2) u j).sub_const _).const_mul r).sub
    ((zdRow_hasDerivAt_time p (q^2) u j).const_mul _)

theorem pureRowW_hasDerivAt_time (p : ℕ) (q L r u : ℝ) (j : Cube p) :
    HasDerivAt (fun t=>thetaW p r (1/2) (q^2) L t 1 (1/2) j)
      (wClockRate true p q L r u j) u := by
  unfold thetaW wClockRate
  simp only [ite_true,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  have he : (fun t=>r*(dRow p (q^2) t 1 (1/2) j-dRow p (q^2) 0 1 (1/2) j-
      dRow p (q^2) t 1 (1/2) j)) = fun _=>(-r)*(dRow p (q^2) 0 1 (1/2) j) := by
    funext t
    ring
  change HasDerivAt ((fun t=>r*(dRow p (q^2) t 1 (1/2) j-dRow p (q^2) 0 1 (1/2) j-
      dRow p (q^2) t 1 (1/2) j)) - fun t=>_ * zdRow p (q^2) t j) _ u
  rw [he]
  exact (hasDerivAt_const u _).sub ((zdRow_hasDerivAt_time p (q^2) u j).const_mul _)

variable {ι : Type} [Fintype ι]
variable {p : ℕ} {q L r : ℝ}

def wClock (terminal : Bool) (F : Frame p q L (V ι)) (hr : 0<r) (hr1 : r≤1)
    (x : V ι) (u : ℝ) (A : Marks (V ι)) : V ι :=
  if terminal then fittedC F hr hr1 u (x,WithLp.ofLp A)
  else (phi0 F hr hr1 u (x,WithLp.ofLp A)).1

theorem actual_wClock_hasDerivAt (terminal : Bool) (F : Frame p q L (V ι)) (hr : 0<r)
    (hr1 : r≤1) (x : V ι) (u : ℝ) (A : Marks (V ι)) :
    HasDerivAt (fun t=>wClock terminal F hr hr1 x t A)
      (∑ j,wClockRate terminal p q L r u j • localFibreQ F hr hr1 x A j) u := by
  cases terminal
  · have he : (fun t=>wClock false F hr hr1 x t A)=fun t=>A.fst+
        ∑ j,zeroRowW p q L r t j • localFibreQ F hr hr1 x A j := by
      funext t
      unfold wClock
      simp only [Bool.false_eq_true,ite_false]
      rw [phi0_eq]
      rfl
    rw [he]
    exact (HasDerivAt.fun_sum (fun j _=>(zeroRowW_hasDerivAt_time p q L r u j).smul_const _)).const_add _
  · unfold wClock
    simp only [ite_true]
    exact (HasDerivAt.fun_sum (fun j _=>(pureRowW_hasDerivAt_time p q L r u j).smul_const _)).const_add _

theorem actual_wClock_first_energy {U : V ι→ℝ} {κ a : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x)
    (F : Frame p q L (V ι))
    (hForce : ∀ t,F.force t=meanForce (gibbs (scaledPotential U a)) (scaledPotential U a) t)
    (hLipA : (F.lip:ℝ)≤a) (hSmall : a*(F.localBound:ℝ)≤1/2)
    (terminal : Bool) (x : V ι) (u : ℝ) (A : Marks (V ι)) :
    let μ := gibbs (scaledPotential U a)
    let H := fun w => ∑ j,smoothHessian μ (r*scale p (q^2) L j) (localFibreY F hr hr1 x A j) w w
    let D := fderiv ℝ (fun B : Marks (V ι)=>deriv (fun t=>wClock terminal F hr hr1 x t B) u) A
    let C := 4*r*(∑ j,|wClockRate terminal p q L r u j|)
    ‖D‖≤C*a ∧
      (∀ v : Marks (V ι), ‖D v‖≤ C*Real.sqrt (a*(H v.fst+H v.snd))) ∧
      (∀ w : V ι, ‖D.adjoint w‖≤ C*Real.sqrt (a*H w)) := by
  intro μ H D C
  have he : (fun B : Marks (V ι)=>deriv (fun t=>wClock terminal F hr hr1 x t B) u) =
      fun B=>∑ j,wClockRate terminal p q L r u j • localFibreQ F hr hr1 x B j :=
    funext fun B=>(actual_wClock_hasDerivAt terminal F hr hr1 x u B).deriv
  have hD : D=fderiv ℝ (fun B=>∑ j,wClockRate terminal p q L r u j • localFibreQ F hr hr1 x B j) A := by
    dsimp only [D]
    rw [he]
  rw [hD]
  exact physical_local_read_first_energy hk ha hr hr1 hU hsc hLip x₀ hmode
    F hForce hLipA hSmall x _ A


set_option maxHeartbeats 1000000 in
theorem wClockRate_l1_le (terminal : Bool) (p : ℕ) {q L r u : ℝ}
    (hq : 0<q) (hL : 0≤L) (hr : 0≤r) (hr1 : r≤1)
    (hα : (↑(2^p:ℕ):ℝ)*alpha p (q^2)≤L) (hu : u∈Icc (0:ℝ) 1) :
    let M := (↑(2^p:ℕ):ℝ)
    ∑ j : Cube p, |wClockRate terminal p q L r u j| ≤
      (Fintype.card (Cube p):ℝ)*(16*L*M^4+8*L^2*M/q^4) := by
  intro M
  have hM : 1≤M := by
    change (1:ℝ)≤(↑(2^p:ℕ):ℝ)
    exact_mod_cast (Nat.one_le_pow p 2 (by decide))
  have h₁ : (1:ℝ)∈Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hm : (1/2:ℝ)∈Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hs : normRow (timeSlope ((2^p)^2) u)≤4*M^4 := by
    have hh := timeSlope_norm (n:=(2^p)^2) (by positivity) hu
    refine hh.trans_eq ?_
    rw [Nat.cast_pow]
    change 4*(M^2)^2=4*M^4
    ring
  have hi : normRow (integ (2^p) (gradeWeight p (q^2)) 1)≤2*L := by
    have hh := integ_bound (2^p) (by positivity) h₁ (grade_cont p (q^2))
      (fun _ hw=>grade_bound hα hw) hL
    refine hh.trans ?_
    exact div_le_self (by positivity) (Real.one_le_sqrt.mpr hM)
  have hv := VisitCoefficients.value_bound ((2^p)^2) (by positivity) hu
  have hz := VisitCoefficients.value_bound (2^p) (by positivity) hm
  have hd := slopeMid_bound (2^p) (by positivity)
  have hG : normRow (gainTimeStripe p (q^2) u)≤16*L*M^4 :=
    (ColdStartV13.VisitCoefficients.tensor_le p hs hi hz).trans_eq (by ring)
  have hZ : normRow (angleTimeStripe p (q^2) u)≤16*L*M :=
    (ColdStartV13.VisitCoefficients.tensor_le p hv hi hd).trans_eq (by change 2*(2*L)*(4*M)=_; ring)
  let c := (1/2:ℝ)/((q^2)^2/L)
  have hc : 0≤c := by dsimp only [c]; positivity
  have hrG : normRow (r • gainTimeStripe p (q^2) u)≤16*L*M^4 := by
    rw [normRow_smul,abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left hG hr).trans (mul_le_of_le_one_left (by positivity) hr1)
  have hcZ : normRow (c • angleTimeStripe p (q^2) u)≤8*L^2*M/q^4 := by
    rw [normRow_smul,abs_of_nonneg hc]
    refine (mul_le_mul_of_nonneg_left hZ hc).trans_eq ?_
    dsimp only [c]
    rw [div_div_eq_mul_div,← pow_mul]
    ring
  have hR : normRow (wClockRate terminal p q L r u)≤16*L*M^4+8*L^2*M/q^4 := by
    let V := if terminal then (0 : Cube p→ℝ) else r • gainTimeStripe p (q^2) u
    have he : wClockRate terminal p q L r u=V-c • angleTimeStripe p (q^2) u := by
      funext j
      cases terminal <;> rfl
    have hV : normRow V≤16*L*M^4 := by
      cases terminal
      · exact hrG
      · change normRow (0 : Cube p→ℝ)≤_
        unfold normRow
        simp only [Pi.zero_apply,zero_pow (by decide : (2:ℕ)≠0),sum_const_zero,Real.sqrt_zero]
        positivity
    rw [he]
    exact (normRow_sub _ _).trans (add_le_add hV hcZ)
  exact (Finset.sum_le_sum (fun j _=>(abs_coordinate_le_row _ j).trans hR)).trans_eq (by simp; ring)

set_option maxHeartbeats 1800000 in
/-- Actual scheduled W velocity of either source clock. The checked
radius and grid scales absorb the full polynomial readout in q⁻⁸. -/
theorem scheduled_wClock_first_energy {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (terminal : Bool) (x : V (Fin d)) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) (Z : Marks (V (Fin d))) :
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let L := (Precision.bits B K s:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let H := fun w => ∑ j,smoothHessian μ (r*scale p (q^2) L j) (localFibreY F hr hr1 x Z j) w w
    let D := fderiv ℝ (fun Y : Marks (V (Fin d))=>deriv (fun t=>wClock terminal F hr hr1 x t Y) u) Z
    let C := 768*r*(q⁻¹)^8
    ‖D‖≤C*a ∧
      (∀ v : Marks (V (Fin d)), ‖D v‖≤ C*Real.sqrt (a*(H v.fst+H v.snd))) ∧
      (∀ w : V (Fin d), ‖D.adjoint w‖≤ C*Real.sqrt (a*H w)) := by
  intro p a q L F μ H D C
  have ha : 0<a := Precision.a_pos (by omega)
  let f := fun t=>meanForce μ (scaledPotential U a) t
  have hBoth : F.force=f ∧ (F.lip:ℝ)=a ∧ (F.localBound:ℝ)=rowBound p q := by
    unfold F ScheduledComparisonLaw.posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hB hK hdy hCut = hData
    rcases hData with ⟨hp,hq,hQ,hL,hα,hM,hcon⟩
    exact ⟨rfl,rfl,rfl⟩
  have hSmall : a*(F.localBound:ℝ)≤1/2 := by
    rw [hBoth.2.2]
    exact (LocalZeroGainCoordinates.scheduled_local_residual_constant hB hK hdy hCut).trans (by norm_num)
  have h := actual_wClock_first_energy hk ha hr hr1 hU hsc hLip x₀ hmode
    F (congrFun hBoth.1) hBoth.2.1.le hSmall terminal x u Z
  dsimp only at h
  obtain ⟨_,hq,hq2,hL,hα,hs,_⟩ := scheduled_row_inputs hB hK hdy hCut
  let M := (↑(2^p:ℕ):ℝ)
  have hL₀ : 0≤L := by linarith
  have hM₁ : 1≤M := by
    change (1:ℝ)≤(↑(2^p:ℕ):ℝ)
    exact_mod_cast (Nat.one_le_pow p 2 (by decide))
  have hLM : L≤M := by
    calc
      L = L^1 := (pow_one _).symm
      _ ≤ L^6 := pow_le_pow_right₀ (by linarith : 1≤L) (by decide)
      _ = (L^3)^2 := by rw [← pow_mul]
      _ ≤ (Real.sqrt M)^2 := pow_le_pow_left₀ (by positivity) hs _
      _ = M := Real.sq_sqrt (by linarith)
  have hnq : (Precision.n B K:ℝ) ≤ q⁻¹ := by
    change (Precision.n B K:ℝ) ≤ (((Precision.n B K:ℝ)^K)⁻¹)⁻¹
    rw [inv_inv]
    have hn : 1≤Precision.n B K := by
      unfold Precision.n Precision.M₀
      exact Nat.one_le_pow 4 _ (Nat.one_le_pow B K (by omega))
    simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ)≤Precision.n B K by exact_mod_cast hn)
      (show 1≤K by omega)
  have hPow : M^4=(Precision.n B K:ℝ) := by
    have e : (2^p:ℕ)^4=Precision.n B K := by unfold p Precision.n; rw [Precision.M₀_dyadic hdy]
    unfold M
    exact_mod_cast e
  have hM4 : M^4≤q⁻¹ := by rw [hPow]; exact hnq
  have hMqi : M≤q⁻¹ := (show M≤M^4 by
    simpa only [pow_one] using pow_le_pow_right₀ hM₁ (by decide : 1≤4)).trans hM4
  have hi : 1≤q⁻¹ := hM₁.trans hMqi
  have hCard : (Fintype.card (Cube p):ℝ)≤8*q⁻¹ := by
    have hh : (Fintype.card (Cube p):ℝ)≤8*M^4 := by
      unfold M
      exact_mod_cast card_cube_le p
    exact hh.trans (mul_le_mul_of_nonneg_left hM4 (by norm_num))
  have hRate := wClockRate_l1_le terminal p hq hL₀ hr.le hr1 hα hu
  dsimp only at hRate
  have hA : 16*L*M^4≤16*(q⁻¹)^7 := by
    calc
      _ ≤ 16*q⁻¹*q⁻¹ := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hLM.trans hMqi) (by norm_num))
          hM4 (by positivity) (by positivity)
      _ = 16*(q⁻¹)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hi (by decide : 2≤7)) (by norm_num)
  have hZ : 8*L^2*M/q^4≤8*(q⁻¹)^7 := by
    rw [div_eq_mul_inv,← inv_pow]
    calc
      _ ≤ 8*(q⁻¹)^2*q⁻¹*(q⁻¹)^4 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL₀ (hLM.trans hMqi) 2)
            (by norm_num)) hMqi (by positivity) (by positivity)) (by positivity)
      _ = _ := by ring
  have hX : (∑ j,|wClockRate terminal p q L r u j|)≤192*(q⁻¹)^8 := by
    have he := (add_le_add hA hZ).trans_eq (show 16*(q⁻¹)^7+8*(q⁻¹)^7=24*(q⁻¹)^7 by ring)
    have hh := hRate.trans (mul_le_mul hCard he (by positivity) (by positivity))
    exact hh.trans_eq (by ring)
  have hC : 4*r*(∑ j,|wClockRate terminal p q L r u j|)≤C :=
    (mul_le_mul_of_nonneg_left hX (by positivity : 0≤4*r)).trans_eq (by dsimp only [C]; ring)
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hC ha.le),
    fun v=>(h.2.1 v).trans (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)),
    fun w=>(h.2.2 w).trans (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))⟩


def localClock (terminal : Bool) (F : Frame p q L (V ι)) (hr : 0<r) (hr1 : r≤1)
    (x : V ι) (u : ℝ) (A : Marks (V ι)) : Marks (V ι) :=
  WithLp.toLp 2 (wClock terminal F hr hr1 x u A,fittedG F hr hr1 u (x,WithLp.ofLp A))

theorem localClock_zeroGain_eq (F : Frame p q L (V ι)) (hr : 0<r) (hr1 : r≤1)
    (x : V ι) (u : ℝ) (A : Marks (V ι)) :
    localClock false F hr hr1 x u A=WithLp.toLp 2 (phi0 F hr hr1 u (x,WithLp.ofLp A)) := rfl

theorem localClock_pureOutput_eq (F : Frame p q L (V ι)) (hr : 0<r) (hr1 : r≤1)
    (x : V ι) (u : ℝ) (A : Marks (V ι)) :
    localClock true F hr hr1 x u A=WithLp.toLp 2
      (fittedC F hr hr1 u (x,WithLp.ofLp A),fittedG F hr hr1 u (x,WithLp.ofLp A)) := rfl

private theorem norm_pair_bound (v w : V ι) : ‖WithLp.toLp 2 (v,w)‖≤‖v‖+‖w‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖v‖^2+‖w‖^2≤(‖v‖+‖w‖)^2
  nlinarith only [mul_nonneg (norm_nonneg v) (norm_nonneg w)]

set_option maxHeartbeats 1800000 in
/-- The B coefficient of Δ is the full actual two-component clock
velocity. Both marked cuts of its first derivative are controlled
without materializing a dimension-dependent Hilbert-Schmidt norm. -/
theorem scheduled_localClock_velocity_first_energy {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (terminal : Bool) (x : V (Fin d)) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) (Z : Marks (V (Fin d))) :
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let L := (Precision.bits B K s:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let H := fun w => ∑ j,smoothHessian μ (r*scale p (q^2) L j) (localFibreY F hr hr1 x Z j) w w
    let D := fderiv ℝ (fun Y : Marks (V (Fin d))=>deriv (fun t=>localClock terminal F hr hr1 x t Y) u) Z
    let C := 1024*r*(q⁻¹)^8
    ‖D‖≤C*a ∧
      (∀ v : Marks (V (Fin d)), ‖D v‖≤ C*Real.sqrt (a*(H v.fst+H v.snd))) ∧
      (∀ w : Marks (V (Fin d)), ‖D.adjoint w‖≤ C*Real.sqrt (a*(H w.fst+H w.snd))) := by
  intro p a q L F μ H D C
  let E := V (Fin d)
  let M := Marks E
  let P := (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm
  let W := fun Y : M=>deriv (fun t=>wClock terminal F hr hr1 x t Y) u
  let G := fun Y : M=>deriv (fun t=>fittedG F hr hr1 t (x,WithLp.ofLp Y)) u
  let DW := fderiv ℝ W Z
  let DG := fderiv ℝ G Z
  let C₁ := 768*r*(q⁻¹)^8
  let C₂ := 256*r*q⁻¹
  have hE : (fun Y : M=>deriv (fun t=>localClock terminal F hr hr1 x t Y) u) =
      fun Y=>P (W Y,G Y) := by
    funext Y
    have hW := actual_wClock_hasDerivAt terminal F hr hr1 x u Y
    have hG := fittedG_hasDerivAt F hr hr1 u (x,WithLp.ofLp Y)
    exact (P.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u (hW.prodMk hG)).deriv.trans
      (congrArg₂ (fun w g : E=>P (w,g)) hW.deriv.symm hG.deriv.symm)
  have ha : 0<a := Precision.a_pos (by omega)
  have hF (t : ℝ) (ht : 0<t) (_ : t≤1) : ContDiff ℝ 1 (F.force t) := by
    have hh : F.force=fun t=>meanForce μ (scaledPotential U a) t := by
      unfold F ScheduledComparisonLaw.posteriorFrame scheduledFrame
      generalize scheduled_row_inputs hB hK hdy hCut = hData
      rcases hData with ⟨hp,hq,hQ,hL,hα,hM,hcon⟩
      rfl
    rw [hh]
    exact ClockTableHessian.actual_physical_force_smooth hk ha hU hsc hLip x₀ hmode t ht 1
  have hQ (j : Cube p) : ContDiff ℝ 1 (fun Y : M=>localFibreQ F hr hr1 x Y j) :=
    (actualForce_contDiff F hr hr1 hF one_ne_zero j).comp
      (contDiff_const.prodMk (WithLp.prodContinuousLinearEquiv 2 ℝ E E).contDiff)
  have hW : HasFDerivAt W DW Z := by
    have he : W=fun Y=>∑ j,wClockRate terminal p q L r u j • localFibreQ F hr hr1 x Y j :=
      funext fun Y=>(actual_wClock_hasDerivAt terminal F hr hr1 x u Y).deriv
    have h₁ : ContDiff ℝ 1 W := he.symm ▸ (ContDiff.sum fun j _ => (hQ j).const_smul _)
    exact (h₁.differentiable one_ne_zero Z).hasFDerivAt
  have hG : HasFDerivAt G DG Z := by
    have he : G=fun Y=>(1/2:ℝ) • ∑ j,gRate p u j • localFibreQ F hr hr1 x Y j :=
      funext fun Y=>(fittedG_hasDerivAt F hr hr1 u (x,WithLp.ofLp Y)).deriv
    have h₁ : ContDiff ℝ 1 G := he.symm ▸ ((ContDiff.sum fun j _ => (hQ j).const_smul _).const_smul _)
    exact (h₁.differentiable one_ne_zero Z).hasFDerivAt
  have hD : D=P.toContinuousLinearMap.comp (DW.prod DG) := by
    unfold D
    rw [hE]
    exact (P.toContinuousLinearMap.hasFDerivAt.comp Z (hW.prodMk hG)).fderiv
  have hd (v : M) : D v=WithLp.toLp 2 (DW v,DG v) := by rw [hD]; rfl
  have hda (w : M) : D.adjoint w=DW.adjoint w.fst+DG.adjoint w.snd := by
    apply ext_inner_left ℝ
    intro v
    rw [adjoint_inner_right,hd,WithLp.prod_inner_apply,inner_add_right,adjoint_inner_right,adjoint_inner_right]
    rfl
  have hw := scheduled_wClock_first_energy hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode terminal x hu Z
  have hg := scheduled_fitted_momentum_first_energy hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode x hu Z
  have hq : 0<q := Precision.q_pos (by omega)
  have hqi : 1≤q⁻¹ := (one_le_inv₀ hq).mpr (by nlinarith [F.q_ceil])
  have hC : C₁+C₂≤C := by
    have hi : q⁻¹≤(q⁻¹)^8 := by
      simpa only [pow_one] using pow_le_pow_right₀ hqi (by decide : 1≤8)
    have hh := mul_le_mul_of_nonneg_left hi (show 0≤256*r by positivity)
    dsimp only [C₁,C₂,C]
    linarith only [hh]
  have hC₁ : 0≤C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0≤C₂ := by dsimp only [C₂]; positivity
  have hH (w : E) : 0≤H w := by
    apply Finset.sum_nonneg
    intro j _
    have hs := scale_bounds (p:=p) (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor j
    have hi : r*scale p (q^2) L j≤1 := (mul_le_of_le_one_right hr.le hs.2).trans hr1
    exact (show 0≤a/(κ+a)*‖w‖^2 by positivity).trans
      ((SmoothGibbsCurvature.v13_normalized_posterior_curvature hk ha (mul_pos hr hs.1) hi hsc
        (hU.differentiable one_ne_zero) hLip x₀ hmode).2.1 (localFibreY F hr hr1 x Z j) w).1
  refine ⟨?_,?_,?_⟩
  · apply opNorm_le_bound _ (mul_nonneg ((add_nonneg hC₁ hC₂).trans hC) ha.le)
    intro v
    have hw' : ‖DW‖≤C₁*a := hw.1
    have hg' : ‖DG‖≤C₂*a := hg.1
    rw [hd]
    calc
      _ ≤ ‖DW v‖+‖DG v‖ := norm_pair_bound _ _
      _ ≤ (C₁*a)*‖v‖+(C₂*a)*‖v‖ := add_le_add
        ((DW.le_opNorm v).trans (mul_le_mul_of_nonneg_right hw' (norm_nonneg _)))
        ((DG.le_opNorm v).trans (mul_le_mul_of_nonneg_right hg' (norm_nonneg _)))
      _ = ((C₁+C₂)*a)*‖v‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC ha.le) (norm_nonneg _)
  · intro v
    let e := Real.sqrt (a*(H v.fst+H v.snd))
    have hw' : ‖DW v‖≤C₁*e := hw.2.1 v
    have hg' : ‖DG v‖≤C₂*e := hg.2.1 v
    rw [hd]
    exact (norm_pair_bound _ _).trans ((add_le_add hw' hg').trans
      ((show C₁*e+C₂*e=(C₁+C₂)*e by ring).le.trans (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))))
  · intro w
    let e := Real.sqrt (a*(H w.fst+H w.snd))
    have hw' : ‖DW.adjoint w.fst‖≤C₁*Real.sqrt (a*H w.fst) := hw.2.2 w.fst
    have hg' : ‖DG.adjoint w.snd‖≤C₂*Real.sqrt (a*H w.snd) := hg.2.2 w.snd
    have hw₂ : Real.sqrt (a*H w.fst)≤e := Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hH w.snd)) ha.le)
    have hg₂ : Real.sqrt (a*H w.snd)≤e := Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hH w.fst)) ha.le)
    rw [hda]
    exact (norm_add_le _ _).trans ((add_le_add
      (hw'.trans (mul_le_mul_of_nonneg_left hw₂ hC₁))
      (hg'.trans (mul_le_mul_of_nonneg_left hg₂ hC₂))).trans
        ((show C₁*e+C₂*e=(C₁+C₂)*e by ring).le.trans (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))))

end
end ColdStartV13.VisitLocalPositionClockEnergy

#print axioms ColdStartV13.VisitLocalPositionClockEnergy.timeSlope_norm
#print axioms ColdStartV13.VisitLocalPositionClockEnergy.actual_wClock_hasDerivAt
#print axioms ColdStartV13.VisitLocalPositionClockEnergy.actual_wClock_first_energy

#print axioms ColdStartV13.VisitLocalPositionClockEnergy.wClockRate_l1_le
#print axioms ColdStartV13.VisitLocalPositionClockEnergy.scheduled_wClock_first_energy

#print axioms ColdStartV13.VisitLocalPositionClockEnergy.localClock_zeroGain_eq
#print axioms ColdStartV13.VisitLocalPositionClockEnergy.localClock_pureOutput_eq
#print axioms ColdStartV13.VisitLocalPositionClockEnergy.scheduled_localClock_velocity_first_energy
