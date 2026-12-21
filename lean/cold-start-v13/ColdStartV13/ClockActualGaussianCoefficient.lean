import ColdStartV13.ClockActualCoefficient
import ColdStartV13.ClockGaussianSupport
import ColdStartV13.ClockAxisInverseSmooth

/-! The complete static, dimension-free tested spatial cap for
the actual frozen pure-time clock symbol K/ρ². -/
namespace ColdStartV13.ClockActualGaussianCoefficient
open Set
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.GainSkewScalar ColdStartV13.GainAxisNativeJacobian
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.GainAxisPhysicalTests
open ColdStartV13.ClockMatrixInverse ColdStartV13.ClockMatrixEndpoint
open ColdStartV13.ClockActualCoefficient ColdStartV13.ClockGaussianSupport
open ColdStartV13.ClockAxisInverseSmooth ColdStartV13.ClockAxisInverseMatrix
open ColdStartV13.ClockSkewCoefficient
open scoped ContDiff
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 700000 in
/-- The same actual horizontal terminal inverse as the manuscript
gives the exact off-diagonal matrix in the W,G Gaussian coordinates.
Only the physical all-order force envelope, not any assumed
clock-field or inverse regularity, enters this static bound. -/
theorem actual_gaussian_clock_symbol_caps {U : V ι→ℝ} {κ a r s b e δ : ℝ}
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
    (x : V ι) (φ : V ι≃V ι) (hφ : ∀ w,φ w=A s 0 x w)
    (N : ℕ) (hN : 0<N) :
    let R := Real.sqrt (1-s^2)
    let ρ := R/2
    let G := Real.exp (a*r^2*s)
    let u := 16*(N:ℝ)
    let C := 16*a*r*s
    let H := 16*a*r^2*s
    let L := 2*u*((N:ℝ)+1)*(1+G*H)
    let M := fun w => -((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun y=>A s 0 y w) x))
    let K := fun i j z => (δ/ρ^2)*liftSkew (ofOp M) i j z
    Smooth K ∧
    (∀ i j z, K i j z = -K j i z) ∧
    ∀ (z : V (ι⊕ι)) n, n≤N →
      Both (jetMatrix ρ z K n) (|δ/ρ^2| * (G*C*(2*L)^n)) := by
  intro R ρ G u C H L M K
  let Az := fun t y w=>A t 0 y w
  have hAxis (t : ℝ) (ht : t∈Icc 0 s) (y w : V ι) :
      HasDerivWithinAt (fun v=>Az v y w)
        (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r y t (Az t y w))
        (Icc 0 s) t := by
    have h := hDt t ⟨by linarith [ht.1,hs,hb],ht.2.trans_lt hb⟩ 0 (by simpa using he.le) y w
    simpa [Az,axisForce] using h.hasDerivWithinAt (s:=Icc 0 s)
  have hP : ContDiff ℝ ω (padded (A s 0) (some ())) :=
    (actual_axis_physical_tests hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hb he hSmall A hA₀ hDt (some ())).1
  let ac := fun w : V ι => includeBlock none x + includeBlock (some ()) w
  have hAc : ContDiff ℝ ∞ ac := contDiff_const.add (includeBlock (ι:=ι) (some ())).contDiff
  have hAe (w : V ι) : projectBlock none (ac w)=x ∧ projectBlock (some ()) (ac w)=w := by
    constructor <;> apply PiLp.ext <;> intro j <;> simp [ac,projectBlock_apply,includeBlock_apply]
  have hφC : ContDiff ℝ ∞ φ := by
    have hEq : (⇑φ : V ι→V ι) = (projectBlock (some ())) ∘ padded (A s 0) (some ()) ∘ ac := by
      funext w
      rw [hφ]
      change _=projectBlock (some ()) (includeBlock (some ()) (A s 0
        (projectBlock none (ac w)) (projectBlock (some ()) (ac w))))
      rw [project_includeBlock,(hAe w).1,(hAe w).2]
    rw [hEq]
    exact (projectBlock (ι:=ι) (some ())).contDiff.comp ((hP.of_le (by simp)).comp hAc)
  have hφI := actual_axis_inverse_smooth hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1
    (fun p t=>Az t p.1 p.2) (fun p=>⟨hA₀ 0 p.1 p.2,fun t ht=>hAxis t ht p.1 p.2⟩)
    x φ hφ hφC
  have hM (w : V ι) := actual_M_endpoint_caps hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1
    hb he hSmall A hA₀ hDt x w φ hφ hφC hφI N hN
  refine ⟨fun i j=>contDiff_const.mul (liftSkew_smooth (hM 0).1 i j),?_,?_⟩
  · intro i j z
    have H := skewBlock_antisymm (fun (_ : Unit) i j=>ofOp M i j (projectLeft z)) () i j
    change liftSkew (ofOp M) i j z = -liftSkew (ofOp M) j i z at H
    change (δ/ρ^2)*liftSkew (ofOp M) i j z = -((δ/ρ^2)*liftSkew (ofOp M) j i z)
    rw [H,mul_neg]
  · intro z n hn
    exact liftSkew_scaled_endpoint ρ (δ/ρ^2) z (ofOp M) n (by dsimp [G,C,L,u,H]; positivity)
      (hM (projectLeft z)).1 ((hM (projectLeft z)).2 n hn)

end
end ColdStartV13.ClockActualGaussianCoefficient
#print axioms ColdStartV13.ClockActualGaussianCoefficient.actual_gaussian_clock_symbol_caps
