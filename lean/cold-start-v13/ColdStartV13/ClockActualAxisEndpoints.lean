import ColdStartV13.ClockAxisEndpoint
import ColdStartV13.GainAxisPhysicalTests

/-! Actual normalized horizontal terminal Jacobians supplied to the
matrix inverse lemma. Center and Gaussian slots use their different
physical units. -/
namespace ColdStartV13.ClockActualAxisEndpoints
open Set Finset
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.GainAxisNativeJacobian ColdStartV13.GainAxisPhysicalTests
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ClockMatrixEndpoint
open ColdStartV13.ClockMatrixInverse ColdStartV13.ClockAxisEndpoint
open scoped ContDiff
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def units (q : Option Unit) (r : ℝ) : ℝ := if q=none then r⁻¹ else 1

private theorem units_pos (q : Option Unit) {r : ℝ} (hr : 0<r) : 0<units q r := by
  unfold units
  split <;> positivity

private theorem units_prod (o q : Option Unit) (r : ℝ) (n : ℕ) :
    (∏ j : Fin (n+1), if jacBlocks o q n (.inr j)=none then r⁻¹ else 1) = units q r := by
  rw [Fin.prod_univ_castSucc]
  simp [jacBlocks,units]

/-- Both tested Gaussian derivatives of the two native Jacobians.
For n≥1 the affine part of the terminal axis was already removed
by the source theorem. ρ=R/2 cancels the entire source width cost. -/
theorem actual_axis_endpoints {U : V ι→ℝ} {κ a r s b e : ℝ}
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
    (x w : V ι) (q : Option Unit) {n : ℕ} (hn : 0<n) :
    let R := Real.sqrt (1-s^2)
    let ρ := R/2
    Both (jetMatrix ρ w (jacMat (A s 0) q x) n)
      (units q r*(16*a*r^2*s)*((n+1).factorial:ℝ)*8^n) := by
  intro R ρ
  let o : Option Unit := some ()
  let h := r*R
  let c := ((n+1).factorial:ℝ)*(a*(r*s)*(16*r)^(n+1)*h/h^(n+1))
  have hR : 0<R := Real.sqrt_pos.mpr (by nlinarith [mul_pos (sub_pos.mpr hs1) hs])
  have hρ : 0≤ρ := by dsimp [ρ]; positivity
  have hh : 0<h := mul_pos hr hR
  have cpos : 0≤units q r*c := mul_nonneg (units_pos q hr).le (by dsimp [c]; positivity)
  let z := includeBlock none x+includeBlock (some ()) w
  have hS := actual_axis_physical_tests hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hb he hSmall A hA₀ hDt o
  have hT := hS.2 z (n+1) (jacBlocks o q n) (by omega)
  rw [units_prod] at hT
  have H := native_endpoint_bound hρ (A s 0) o q x w hS.1 n cpos hT
  refine H.mono ?_
  have hcalc : ρ^n*(units q r*c)=units q r*(16*a*r^2*s)*((n+1).factorial:ℝ)*8^n := by
    have hrat : (ρ*(16*r))/h=8 := by
      dsimp [ρ,h]
      field_simp [hr.ne',hR.ne']
      ring
    have hpow : ρ^n*(16*r)^(n+1)*h/h^(n+1)=16*r*8^n := by
      rw [pow_succ (16*r),pow_succ h]
      change (ρ^n*((16*r)^n*(16*r)))*h/(h^n*h)=_
      rw [mul_div_mul_right _ _ hh.ne']
      have hp : ((ρ*(16*r))/h)^n = (ρ^n*(16*r)^n)/h^n := by simp only [div_pow,mul_pow]
      have hcomb : (ρ^n*((16*r)^n*(16*r)))/h^n =
          (16*r)*((ρ*(16*r))/h)^n := by rw [hp]; ring
      rw [hcomb,hrat]
    dsimp only [c]
    calc
      _ = units q r*((n+1).factorial:ℝ)*(a*(r*s))*(ρ^n*(16*r)^(n+1)*h/h^(n+1)) := by ring
      _ = _ := by rw [hpow]; ring
  exact hcalc.le

end
end ColdStartV13.ClockActualAxisEndpoints
#print axioms ColdStartV13.ClockActualAxisEndpoints.actual_axis_endpoints
