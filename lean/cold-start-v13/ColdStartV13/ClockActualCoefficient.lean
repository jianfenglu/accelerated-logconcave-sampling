import ColdStartV13.ClockActualAxisEndpoints
import ColdStartV13.ClockAxisInverseMatrix
import ColdStartV13.ClockCoefficientAssembly
import ColdStartV13.GainAxisInverseOperator
import ColdStartV13.GainFirstBounds

/-! The manuscript's actual inverse-times-center clock coefficient
M, before only the finite two-noise block relabelling. -/
namespace ColdStartV13.ClockActualCoefficient
open Set MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.GainAxisNativeJacobian ColdStartV13.GainAxisPhysicalTests
open ColdStartV13.GainSkewScalar ColdStartV13.GainFirstBounds ColdStartV13.GainAxisInverseOperator
open ColdStartV13.ClockMatrixEndpoint ColdStartV13.ClockMatrixInverse ColdStartV13.ClockAxisEndpoint
open ColdStartV13.ClockActualAxisEndpoints ColdStartV13.ClockAxisInverseMatrix
open ColdStartV13.ClockCoefficientAssembly
open scoped ContDiff
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem factorial_bound {n N : ℕ} (hn : n≤N) :
    ((n+1).factorial:ℝ)≤(2*(N:ℝ))^n := by
  have h₂ (n : ℕ) : n+1≤2^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      omega
  have hF : n.factorial≤N^n :=
    (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left hn n)
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_pow]
  exact mul_le_mul (by exact_mod_cast h₂ n) (by exact_mod_cast hF) (by positivity) (by positivity)

set_option maxHeartbeats 800000 in
/-- Exact native coefficient jet budget, with no assumed higher
derivatives of the inverse or of M. The actual smooth terminal
equivalence supplies both inverse identities and the zeroth
operator norm follows from the actual axis. -/
theorem actual_M_endpoint_caps {U : V ι→ℝ} {κ a r s b e : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (hb : s<b) (he : 0<e) (hSmall : a*(r*s)^2≤1/8)
    (A : ℝ→ℝ→V ι→V ι→V ι)
    (hA₀ : ∀ θ y w,A 0 θ y w=w)
    (hDt : ∀ t∈Ioo (-b) b,∀ θ,|θ|≤e → ∀ y w,
      HasDerivAt (fun v=>A v θ y w)
        (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
          (r*Real.sqrt (1-t^2-θ^2)) (y+(r*t) • A t θ y w)) t)
    (x w : V ι) (φ : V ι≃V ι) (hφ : ∀ w,φ w=A s 0 x w)
    (hφS : ContDiff ℝ ∞ φ) (hφI : ContDiff ℝ ∞ φ.symm)
    (N : ℕ) (hN : 0<N) :
    let R := Real.sqrt (1-s^2)
    let ρ := R/2
    let G := Real.exp (a*r^2*s)
    let u := 16*(N:ℝ)
    let C := 16*a*r*s
    let H := 16*a*r^2*s
    let L := 2*u*((N:ℝ)+1)*(1+G*H)
    let M := fun w => -((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun y=>A s 0 y w) x))
    Smooth (ofOp M) ∧ ∀ n≤N, Both (jetMatrix ρ w (ofOp M) n) (G*C*(2*L)^n) := by
  intro R ρ G u C H L M
  let J := jacMat (A s 0) (some ()) x
  let D := jacMat (A s 0) none x
  let B := ofOp (fun w=>fderiv ℝ φ.symm (φ w))
  have hR : 0<R := Real.sqrt_pos.mpr (by nlinarith [mul_pos (sub_pos.mpr hs1) hs])
  have hρ : 0≤ρ := by dsimp [ρ]; positivity
  have hG : 0≤G := (Real.exp_pos _).le
  have hu : 0<u := by dsimp [u]; positivity
  have hC : 0≤C := by dsimp [C]; positivity
  have hH : 0≤H := by dsimp [H]; positivity
  let Az := fun t y w=>A t 0 y w
  have hAxis (t : ℝ) (ht : t∈Icc 0 s) (y w : V ι) :
      HasDerivWithinAt (fun v=>Az v y w)
        (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r y t (Az t y w))
        (Icc 0 s) t := by
    have h := hDt t ⟨by linarith [ht.1,hs,hb],ht.2.trans_lt hb⟩ 0 (by simpa using he.le) y w
    simpa [Az,axisForce] using h.hasDerivWithinAt (s:=Icc 0 s)
  have hP : ContDiff ℝ ω (padded (A s 0) (some ())) :=
    (actual_axis_physical_tests hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hb he hSmall A hA₀ hDt (some ())).1
  have hJ : Smooth J :=
    fun i j=>(jacMat_smooth (A s 0) (some ()) (some ()) x hP i j).of_le (by simp)
  have hD : Smooth D :=
    fun i j=>(jacMat_smooth (A s 0) (some ()) none x hP i j).of_le (by simp)
  obtain ⟨hB,hJB,hBJ⟩ := actual_inverse_pair φ hφS hφI (A s 0) x hφ
  have hb0 : Both (jetMatrix ρ w B 0) G := by
    apply ofOp_zeroth
    exact actual_axis_inverse_operator hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 x
      (fun p t=>Az t p.1 p.2) (fun p=>⟨hA₀ 0 p.1 p.2,fun t ht=>hAxis t ht p.1 p.2⟩) φ hφ w
  have hPos (q : Option Unit) (n : ℕ) (hn : 0<n) (hn' : n≤N) :
      Both (jetMatrix ρ w (jacMat (A s 0) q x) n) (units q r*H*u^n) := by
    have h := actual_axis_endpoints hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hb he hSmall A hA₀ hDt x w q hn
    exact h.mono (by
      calc
        _ ≤ units q r*(16*a*r^2*s)*(2*(N:ℝ))^n*8^n := by
          have hp : 0≤units q r*(16*a*r^2*s) := by unfold units; split <;> positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (factorial_bound hn') hp) (by positivity)
        _ = _ := by
          dsimp [u,H]
          have he' : (2*(N:ℝ))^n*8^n=(16*(N:ℝ))^n := by rw [← mul_pow]; congr 1; ring
          rw [mul_assoc,he'])
  have hJjets (j : ℕ) (hj : 0<j) (hjn : j≤N) :
      Both (jetMatrix ρ w J j) (H*u^j) := by
    simpa only [J,units,Option.some_ne_none,ite_false,one_mul] using hPos (some ()) j hj hjn
  have hDjets (n : ℕ) (hn : n≤N) : Both (jetMatrix ρ w D n) (C*u^n) := by
    by_cases hz : n=0
    · subst n
      apply ofOp_zeroth
      have h := v13_center_read_norm_bound hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1
        Az (hA₀ 0) hAxis s (right_mem_Icc.mpr hs.le) x w
      change ‖fderiv ℝ (fun y=>A s 0 y w) x‖≤_
      have hc : 0≤r*a*s := by positivity
      exact h.trans (by dsimp [C]; simp only [pow_zero,mul_one]; nlinarith only [hc])
    · have h := hPos none n (Nat.pos_iff_ne_zero.mpr hz) hn
      have he' : units none r*H=C := by
        simp only [units,ite_true]
        dsimp [H,C]
        field_simp
      rw [he'] at h
      exact h
  have heM : ofOp M = matNeg (matProduct B D) := by
    have hD' : D=ofOp (fun w=>fderiv ℝ (fun y=>A s 0 y w) x) := rfl
    rw [hD',ofOp_mul]
    rfl
  rw [heM]
  refine ⟨fun i j => (ContDiff.sum (fun k _ => (hB i k).mul (hD k j))).neg,?_⟩
  exact inverse_center_product ρ w J B D hJ hB hD hJB hBJ hH hG hu hC hb0 hJjets hDjets

end
end ColdStartV13.ClockActualCoefficient
#print axioms ColdStartV13.ClockActualCoefficient.actual_M_endpoint_caps
