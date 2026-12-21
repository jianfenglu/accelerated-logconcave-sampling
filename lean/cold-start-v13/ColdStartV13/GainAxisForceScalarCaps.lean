import ColdStartV13.GainAxisForceJets
import ColdStartV13.GainForceScalarRead
import ColdStartV13.GainClockForceGradient

/-! The actual tested scalar pure-horizontal force satisfies the
gradient and Hessian energies required by the second-clock bound. -/
open Set InnerProductSpace Finset
open scoped ContDiff
namespace ColdStartV13.GainAxisForceScalarCaps

open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.GibbsCurvature ColdStartV13.GainSkewScalar
open ColdStartV13.V13GainPhysicalRows ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.GainAxisForceJets ColdStartV13.GainForceScalarRead
open ColdStartV13.GainClockForceGradient ColdStartV13.ImplicitRowLinearSplit

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "W" => V ι
local notation "X" => GainInput (J:=Unit) (ι:=ι)

set_option maxHeartbeats 1700000 in
theorem actual_axis_tested_scalar_force {U : W→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : W) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (hSmall : a*(r*s)^2≤1/8)
    (S : W×W→ℝ→W)
    (hS : ∀ p,S p 0=p.2 ∧ ∀ t∈Icc 0 s,HasDerivWithinAt (S p)
      (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r p.1 t (S p t))
      (Icc 0 s) t)
    (x v : W) (t : ℝ) (ht : t∈Icc 0 s) :
    let R := Real.sqrt (1-s^2)
    let F := scaledPotential U a
    let q := fun w : W=>inner ℝ v (axisForce (gibbs F) F r x t (S (x,w) t))
    ContDiff ℝ ω q ∧
    (∀ w n,0<n → Real.sqrt (energy fun e : Fin n→ι =>
        iteratedFDeriv ℝ n q w (fun j=>basisDir (e j))) ≤
      ((n.factorial:ℝ)*(a*(32*r)^n*(r*R)/(r*R)^n))*‖v‖) ∧
    (∀ w, ‖gradient q w‖≤32*a*r*‖v‖) ∧
    (∀ w, (∑ l,‖fderiv ℝ (gradient q) w (basisDir l)‖^2)≤(2048*a*r/R*‖v‖)^2) := by
  intro R F q
  let P := fun y : X=>includeBlock (none : Option Unit) (axisForce (gibbs F) F r
    (r • projectBlock none y) t (S (r • projectBlock none y,projectBlock (some ()) y) t))
  obtain ⟨hPC,hJets⟩ := actual_axis_force_spatial_jets hk ha hr hr1 hU hsc hLip x₀ hmode
    hs hs1 hSmall S hS (none : Option Unit) t ht
  let c : X := includeBlock none (r⁻¹ • x)
  have hZero (b b' : Option Unit) (hb : b≠b') (z : W) :
      projectBlock b (includeBlock b' z)=0 := by
    apply PiLp.ext
    intro j
    simp [hb]
  have hEq : q=fun w : W=>inner ℝ v (projectBlock none (P (c+includeBlock (some ()) w))) := by
    funext w
    simp [q,P,c,project_includeBlock,hZero,smul_smul,hr.ne']
  have hq : ContDiff ℝ ω q := by
    rw [hEq]
    let L : X→L[ℝ]ℝ := (innerSL ℝ v).comp (projectBlock none)
    let E : W→L[ℝ]X := includeBlock (some ())
    have hA : ContDiff ℝ ω (fun w : W=>c+E w) := contDiff_const.add E.contDiff
    change ContDiff ℝ ω (L ∘ P ∘ fun w=>c+E w)
    exact L.contDiff.comp (hPC.comp hA)
  have hJ (w : W) (n : ℕ) (hn : 0<n) :
      Real.sqrt (energy fun e : Fin n→ι => iteratedFDeriv ℝ n q w (fun j=>basisDir (e j))) ≤
        ((n.factorial:ℝ)*(a*(32*r)^n*(r*R)/(r*R)^n))*‖v‖ := by
    rw [hEq]
    exact tested_scalar_affine_block_jets P (hPC.of_le (by simp)) c none (some ()) w v
      (hJets (c+includeBlock (some ()) w) n hn).2.2
  have hR : 0<R := Real.sqrt_pos.mpr (by
    nlinarith [mul_pos (sub_pos.mpr hs1) (show 0<1+s by linarith)])
  refine ⟨hq,hJ,fun w=>?_,fun w=>?_⟩
  · have hs₁ := hJ w 1 (by decide)
    have he : (Nat.factorial 1:ℝ)*(a*(32*r)^1*(r*R)/(r*R)^1) = 32*a*r := by
      norm_num [Nat.factorial]
      field_simp
    rw [he] at hs₁
    have hGrad : ‖gradient q w‖ =
        Real.sqrt (energy fun e : Fin 1→ι=>iteratedFDeriv ℝ 1 q w (fun j=>basisDir (e j))) := by
      let E : ι ≃ (Fin 1→ι) := (Equiv.funUnique (Fin 1) ι).symm
      rw [← energy_reindex E,← sqrt_energy_eq_norm (gradient q w)]
      apply congrArg Real.sqrt
      apply congrArg energy
      funext i
      change gradient q w i = iteratedFDeriv ℝ 1 q w (fun _=>basisDir i)
      rw [iteratedFDeriv_one_apply]
      have hh := congrArg (fun A : W→L[ℝ]ℝ => A (basisDir i))
        (toDual_gradient (𝕜:=ℝ) (f:=q) (x:=w))
      change inner ℝ (gradient q w) (basisDir i) = _ at hh
      calc
        _ = inner ℝ (gradient q w) (basisDir i) := by
          simp only [basisDir,EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial,one_mul]
        _ = _ := hh
    rwa [hGrad]
  · have hV := hJ w 2 (by decide)
    have he : (Nat.factorial 2:ℝ)*(a*(32*r)^2*(r*R)/(r*R)^2) = 2048*a*r/R := by
      norm_num [Nat.factorial]
      field_simp
      ring
    rw [he] at hV
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hV 2
    rw [Real.sq_sqrt (energy_nonneg _)] at hsq
    rw [gradient_derivative_hs_eq q (hq.of_le (by simp))]
    exact hsq

end
end ColdStartV13.GainAxisForceScalarCaps
