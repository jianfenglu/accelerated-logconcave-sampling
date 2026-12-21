import ColdStartV13.GainAxisPhysicalWitness
import ColdStartV13.GainAxisNativeAdjoint

/-! Exact output-tested second-derivative energy of native DC and DJ along the
same actual clock terminal solution. -/
open Set Finset
open scoped ContDiff
namespace ColdStartV13.GainAxisNativeAdjointCaps

open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.GainAxisPhysicalWitness ColdStartV13.GainAxisNativeJacobian
open ColdStartV13.GainAxisNativeAdjoint
open ColdStartV13.GainAxisJacobianEnergy ColdStartV13.GainAxisRemoveAffine
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.GainAxisTestedRestriction
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "W" => V ι
local notation "X" => V (Option Unit×ι)

set_option maxHeartbeats 1100000 in
theorem actual_native_axis_adjoint_caps {U : V ι→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (hSmall : a*(r*s)^2≤1/8)
    (S : (V ι×V ι)→ℝ→V ι)
    (hS : ∀ p, S p 0=p.2 ∧ ∀ t∈Icc 0 s, HasDerivWithinAt (S p)
      (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2)) (p.1+(r*t) • S p t)) (Icc 0 s) t)
    (x w z : W) :
    let G := fun p v : W => S (p,v) s
    let R := Real.sqrt (1-s^2)
    (∑ l,∑ j,(∑ i,z i*(fderiv ℝ (nativeJac G none x) w (basisDir l) (basisDir j) i))^2) ≤
      (512*a*r*s/R)^2*energy (fun i=>z i) ∧
    (∑ l,∑ j,(∑ i,z i*(fderiv ℝ (nativeJac G (some ()) x) w (basisDir l) (basisDir j) i))^2) ≤
      (512*a*r^2*s/R)^2*energy (fun i=>z i) := by
  intro G R
  let p : X := includeBlock none x + includeBlock (some ()) w
  have hR : 0<R := Real.sqrt_pos.mpr (by
    nlinarith [mul_pos (sub_pos.mpr hs1) (show 0<1+s by linarith)])
  obtain ⟨hC,hT⟩ := actual_axis_solution_tests hk ha hr hr1 hU hsc hLip x₀ hmode
    hs hs1 hSmall S hS (none : Option Unit)
  have hh : ∀ q : Option Unit, allTests (restrictSlots (coeffTensor
      (iteratedFDeriv ℝ 2 (padded G none) p)) (blockSlots none (some ()) q))
      (fun _ v=>Real.sqrt (energy v))
      ((if q=none then r⁻¹ else 1)*(512*a*r^2*s/R)) := by
    intro q
    have h := hT p 2 (blockSlots none (some ()) q) (by norm_num)
    change allTests (restrictSlots (coeffTensor (iteratedFDeriv ℝ 2 (padded G none) p))
      (blockSlots none (some ()) q)) (fun _ v=>Real.sqrt (energy v))
      ((∏ j : Fin 2, if (blockSlots none (some ()) q) (.inr j)=none then r⁻¹ else 1)*
        ((Nat.factorial 2:ℝ)*(a*(r*s)*(16*r)^2*(r*R)/(r*R)^2))) at h
    rwa [(axis_raw_second_third_constant (a:=a) (s:=s) hr hR).1,Fin.prod_univ_two,
      show blockSlots none (some ()) q (.inr 0)=some () from rfl,
      show blockSlots none (some ()) q (.inr 1)=q from rfl,
      ite_eq_right (Option.some_ne_none ()),one_mul] at h
  have h₁ := native_jacobian_adjoint_hs G none none x w z (hC.of_le (by simp)) (hh none)
  have h₂ := native_jacobian_adjoint_hs G none (some ()) x w z (hC.of_le (by simp)) (hh (some ()))
  have heq : r⁻¹*(512*a*r^2*s/R) = 512*a*r*s/R := by
    field_simp
  constructor
  · simpa [heq] using h₁
  · simpa using h₂

end
end ColdStartV13.GainAxisNativeAdjointCaps
