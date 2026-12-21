import ColdStartV13.ClockForceTest
import ColdStartV13.ClockScalarEnergyBridge
import ColdStartV13.GainAxisForceJets
import Mathlib.Analysis.Calculus.MeanValue

/-! Exact dimension-free stationary clock force test at the
positive-width horizontal physical prefix, without a C² prior. -/
namespace ColdStartV13.ClockActualForceEnergy
open MeasureTheory InnerProductSpace Set Finset
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.GainSkewScalar
open ColdStartV13.ClockGaussianSupport ColdStartV13.ClockForceTest
open ColdStartV13.ClockScalarEnergyBridge ColdStartV13.ClockPureSobolev
open ColdStartV13.ClockDivergenceSobolev ColdStartV13.ClockProductRows
open ColdStartV13.GainAxisForceJets ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.V13GainPhysicalRows
open scoped ContDiff NNReal
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "W" => V ι
local notation "X" => V (ι⊕ι)
local notation "E" => GainInput (J:=Unit) (ι:=ι)

set_option maxHeartbeats 1100000 in
theorem actual_force_sobolev_energy {U : W→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : W) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (hSmall : a*(r*s)^2≤1/8)
    (A : W×W→ℝ→W) (hA : ∀ p,A p 0=p.2 ∧ ∀ t∈Icc 0 s,HasDerivWithinAt (A p)
      (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r p.1 t (A p t))
      (Icc 0 s) t)
    (x h : W) (t : ℝ) (ht : t∈Icc 0 s) :
    let R := Real.sqrt (1-s^2)
    let ρ := R/2
    let F := scaledPotential U a
    let q := fun w : W=> innerSL ℝ h (axisForce (gibbs F) F r x t (A (x,w) t))
    let B := a*r*R*‖h‖
    smoothGrowth ρ (q ∘ projectLeft) ∧
      ∀ n,0<n → scalarEnergy ρ n (q ∘ projectLeft) ≤ (B*(n.factorial:ℝ)*16^n)^2 := by
  intro R ρ F q B
  have hR : 0<R := by
    dsimp [R]
    apply Real.sqrt_pos.mpr
    nlinarith [mul_pos (sub_pos.mpr hs1) (show 0<1+s by linarith)]
  let b : Option Unit := some ()
  let c : E := includeBlock none (r⁻¹ • x)
  let P := fun y : E=>includeBlock b (axisForce (gibbs F) F r
    (r • projectBlock none y) t (A (r • projectBlock none y,projectBlock b y) t))
  have hPG := actual_axis_force_spatial_jets hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall
    A hA b t ht
  have hP : ContDiff ℝ ∞ P := hPG.1.of_le (by simp)
  have hP₀ (w : W) : r • projectBlock none (c+includeBlock b w)=x := by
    rw [map_add,project_includeBlock,
      show projectBlock none (includeBlock b w)=0 by
        apply PiLp.ext; intro i; simp [b,projectBlock_apply,includeBlock_apply]]
    rw [add_zero,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have hP₁ (w : W) : projectBlock b (c+includeBlock b w)=w := by
    rw [map_add,project_includeBlock,
      show projectBlock b c=0 by
        apply PiLp.ext; intro i; simp [b,c,projectBlock_apply,includeBlock_apply],zero_add]
  have hEq : (fun w : W=>innerSL ℝ h (projectBlock b (P (c+includeBlock b w))))=q := by
    funext w
    dsimp only [P,q]
    rw [project_includeBlock,hP₀,hP₁]
  let L := fun w : X=>q (projectLeft w)
  have hLc : ContDiff ℝ ∞ L := by
    dsimp only [L]
    rw [← hEq]
    exact (innerSL ℝ h).contDiff.comp ((projectBlock b : E→L[ℝ]W).contDiff.comp
      (hP.comp (contDiff_const.add ((includeBlock b : W→L[ℝ]E).contDiff.comp
        (projectLeft (ι:=ι)).contDiff))))
  have hpoint (n : ℕ) (hn : 0<n) (w : X) :
      (∑ d : Fin n→ι⊕ι,(jet ρ d L w)^2) ≤ (B*(n.factorial:ℝ)*16^n)^2 := by
    let C := (n.factorial:ℝ)*(a*(32*r)^n*(r*R)/(r*R)^n)
    have hS := (hPG.2 (c+includeBlock b (projectLeft w)) n hn).2.2
    have H := physical_force_test_energy P hP b b c h w n (ρ:=ρ) (C:=C) hS
    dsimp only at H
    rw [hEq] at H
    have he : ρ^n*C*‖h‖=B*(n.factorial:ℝ)*16^n := by
      dsimp [ρ,C,B]
      rw [show (32*r:ℝ)=16*2*r by ring,div_pow,mul_pow (16*2 : ℝ) r,mul_pow (16:ℝ) 2,
        mul_pow r R]
      have hh : (R^n:ℝ)≠0 := pow_ne_zero _ hR.ne'
      have hrr : (r^n:ℝ)≠0 := pow_ne_zero _ hr.ne'
      have hp : (2^n:ℝ)≠0 := pow_ne_zero _ (by norm_num)
      field_simp
    change (∑ d : Fin n→ι⊕ι,(jet ρ d L w)^2) ≤ _
    refine H.trans_eq ?_
    calc
      _ = (ρ^n)^2*C^2*‖h‖^2 := by rw [← pow_mul,Nat.mul_comm n 2]
      _ = (ρ^n*C*‖h‖)^2 := by simp only [mul_pow]
      _ = _ := congrArg (fun z : ℝ=>z^2) he
  have hB : 0≤B := by dsimp [B]; positivity
  have hLgrowth : smoothGrowth ρ L := by
    refine ⟨hLc,fun n d=>?_⟩
    by_cases hn : n=0
    · subst n
      have hcP : ∀ y,‖fderiv ℝ P y‖≤32*a*r := by
        intro y
        have H := (hPG.2 y 1 (by decide)).1
        rw [norm_iteratedFDeriv_one] at H
        change ‖fderiv ℝ P y‖≤(↑(Nat.factorial 1):ℝ)*(a*(32*r)^1*(r*R)/(r*R)^1) at H
        rw [Nat.factorial_one,Nat.cast_one,one_mul,pow_one,pow_one,
          mul_div_cancel_right₀ _ (by positivity : r*R≠0)] at H
        exact H.trans_eq (by ring)
      let cP : ℝ≥0 := ⟨32*a*r,by positivity⟩
      have hPL : LipschitzWith cP P :=
        lipschitzWith_of_nnnorm_fderiv_le (hP.differentiable (by simp))
          (fun y=>NNReal.coe_le_coe.mp (hcP y))
      have hLL : ∃ k : ℝ≥0,LipschitzWith k L := by
        have ht : LipschitzWith 1 (fun y : E=>c+y) := by
          apply LipschitzWith.of_dist_le_mul
          intro y z
          simp [dist_add_left]
        have haff := ht.comp ((includeBlock b : W→L[ℝ]E).lipschitzWith.comp
          (projectLeft (ι:=ι)).lipschitzWith)
        have hh := (innerSL ℝ h).lipschitzWith.comp ((projectBlock b : E→L[ℝ]W).lipschitzWith.comp
          (hPL.comp haff))
        change ∃ k : ℝ≥0,LipschitzWith k (q ∘ projectLeft)
        rw [← hEq]
        exact ⟨_,hh⟩
      obtain ⟨k,hLL⟩ := hLL
      simpa [jet,scaledDerivatives] using growth_lipschitz hLL
    · have hc : 0≤B*(n.factorial:ℝ)*16^n := by positivity
      refine growth_of_bound hc (fun w=>?_ )
      have hy := hpoint n (Nat.pos_of_ne_zero hn) w
      have hdd : (jet ρ d L w)^2 ≤ (B*(n.factorial:ℝ)*16^n)^2 :=
        (single_le_sum (fun v _=>sq_nonneg (jet ρ v L w)) (mem_univ d)).trans hy
      have hv := sq_le_sq.mp hdd
      simpa [abs_of_nonneg hc] using hv
  refine ⟨hLgrowth,fun n hn=>?_⟩
  exact scalar_energy_from_pointwise ρ n L hLgrowth (hpoint n hn)

end
end ColdStartV13.ClockActualForceEnergy
#print axioms ColdStartV13.ClockActualForceEnergy.actual_force_sobolev_energy
