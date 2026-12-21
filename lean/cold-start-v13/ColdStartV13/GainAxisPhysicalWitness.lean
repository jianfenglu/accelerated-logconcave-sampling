import ColdStartV13.GainAxisPhysicalTests
import ColdStartV13.GainActualForwardClock

/-! The actual physical terminal A field, with heterogeneous x and W
derivative slots, retains the sharp single-axis tested HS budget. -/
open Set MeasureTheory Finset
open scoped ContDiff NNReal
namespace ColdStartV13.GainAxisPhysicalWitness

noncomputable section

open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.V13GainPhysicalRows ColdStartV13.ImplicitRowVolterra
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowTensorSlots
open ColdStartV13.ImplicitRowTestedSlots ColdStartV13.CumulantMajorant
open ColdStartV13.GainAxisTerminalJets ColdStartV13.GainAxisFactorialBudget
open ColdStartV13.GainAxisRemoveAffine ColdStartV13.GainAxisBlockUnits
open ColdStartV13.GainAxisTestedRestriction ColdStartV13.GainAxisPhysicalTests
open ColdStartV13.GainActualForwardClock ColdStartV13.GainForwardClock ColdStartV13.GainAngleFlow

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "X" => GainInput (J:=Unit) (ι:=ι)

set_option maxHeartbeats 1300000 in
/-- The sharp physical tested Hessian/third derivative works for any
actual compact-interval axis solution, including the one used by the
Gaussian-invariant clock. No smoothness of the given witness is assumed. -/
theorem actual_axis_solution_tests {U : V ι→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (hSmall : a*(r*s)^2≤1/8)
    (S : (V ι×V ι)→ℝ→V ι)
    (hS : ∀ p, S p 0=p.2 ∧ ∀ t∈Icc 0 s, HasDerivWithinAt (S p)
      (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2)) (p.1+(r*t) • S p t)) (Icc 0 s) t)
    (out : Option Unit) :
    let h := r*Real.sqrt (1-s^2)
    let P := fun y : X => includeBlock out (S (projectBlock none y,
      projectBlock (some ()) y) s)
    ContDiff ℝ ω P ∧
    ∀ (z : X) (n : ℕ) (blocks : PUnit.{1}⊕Fin n→Option Unit), 1<n →
      allTests (restrictSlots (coeffTensor (iteratedFDeriv ℝ n P z)) blocks)
        (fun _ w => Real.sqrt (energy w))
        ((∏ j : Fin n, if blocks (.inr j)=none then r⁻¹ else 1)*
          ((n.factorial:ℝ)*(a*(r*s)*(16*r)^n*h/h^n))) := by
  intro h P
  let F := scaledPotential U a
  let f := meanForce (gibbs F) F
  let K : ℝ≥0 := ⟨a,ha.le⟩
  have hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set (V ι))) :=
    actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 1
  have hK (q : ℝ) (hq : 0<q) (hqr : q≤r) : LipschitzWith K (f q) :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode q hq (hqr.trans hr1)
  obtain ⟨e,b,he,hb,A,_,hA₀,_,_,hDt⟩ := smooth_even_angle_flow hr hs hs1 f hf K hK
  let A₀ := fun (p : V ι×V ι) (t : ℝ) => A t 0 p.1 p.2
  have hA (p : V ι×V ι) : A₀ p 0=p.2 ∧ ∀ t∈Icc 0 s, HasDerivWithinAt (A₀ p)
      (-r • f (r*Real.sqrt (1-t^2)) (p.1+(r*t) • A₀ p t)) (Icc 0 s) t := by
    refine ⟨hA₀ 0 p.1 p.2,fun t ht=>?_⟩
    have hh := hDt t ⟨by linarith [ht.1,hs.trans hb],ht.2.trans_lt hb⟩ 0
      (show |(0:ℝ)|≤e by simpa using he.le) p.1 p.2
    simpa [A₀] using hh.hasDerivWithinAt (s:=Icc 0 s)
  have hEq (p : V ι×V ι) : S p s=A₀ p s :=
    axis_paths_agree S A₀ f hr hs hs1 K hK hS hA p s (right_mem_Icc.mpr hs.le)
  have hPa : P=fun y : X => includeBlock out (A s 0 (projectBlock none y)
      (projectBlock (some ()) y)) := by
    funext y
    exact congrArg (includeBlock (ι:=ι) out) (hEq (projectBlock none y,projectBlock (some ()) y))
  rw [hPa]
  exact actual_axis_physical_tests hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hb he hSmall A hA₀ hDt out

end
end ColdStartV13.GainAxisPhysicalWitness
