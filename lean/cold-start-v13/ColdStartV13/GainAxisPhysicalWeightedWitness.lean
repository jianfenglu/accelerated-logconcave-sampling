import ColdStartV13.GainAxisPhysicalWeightedTests
import ColdStartV13.GainActualForwardClock

/-! The actual physical terminal A field, with heterogeneous x and W
derivative slots, retains the sharp single-axis tested HS budget. -/
open Set MeasureTheory Finset
open scoped ContDiff NNReal
namespace ColdStartV13.GainAxisPhysicalWeightedWitness

noncomputable section

open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.V13GainPhysicalRows ColdStartV13.ImplicitRowVolterra
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowTensorSlots
open ColdStartV13.ImplicitRowTestedSlots ColdStartV13.CumulantMajorant
open ColdStartV13.GainAxisTerminalJets ColdStartV13.GainAxisTerminalAnisotropic
open ColdStartV13.GainAxisBlockUnits ColdStartV13.GainAxisSharpGeometry
open ColdStartV13.ImplicitRowKernelExact ColdStartV13.V13PosteriorForce
open ColdStartV13.GainAxisTestedRestriction ColdStartV13.GainAxisPhysicalWeightedTests
open ColdStartV13.GainActualForwardClock ColdStartV13.GainForwardClock ColdStartV13.GainAngleFlow

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "X" => GainInput (J:=Unit) (ι:=ι)

set_option maxHeartbeats 1300000 in
/-- The sharp physical tested Hessian/third derivative works for any
actual compact-interval axis solution, including the one used by the
Gaussian-invariant clock. No smoothness of the given witness is assumed. -/
theorem actual_axis_solution_weighted_tests {U : V ι→ℝ} {κ a r s : ℝ}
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
    let F := scaledPotential U a
    let h := r*Real.sqrt (1-s^2)
    let P := fun y : X => includeBlock out (S (projectBlock none y,
      projectBlock (some ()) y) s-projectBlock (some ()) y)
    ∃ Y : X→C(UnitInterval,V ι),
      (∀ y u, Y y u=(r • projectBlock none y) +
        (r*s*(u:ℝ)) • S (r • projectBlock none y,projectBlock (some ()) y) (s*(u:ℝ))) ∧
      ContDiff ℝ ω P ∧
      ∀ (z : X) (n : ℕ) (blocks : PUnit.{1}⊕Fin n→Option Unit), 0<n →
        let H := fun w=>∫ t,observationHessian F (extend (radius r s) t)
          (extend (Y (axisUnits r z)) t) (WithLp.toLp 2 w)/a ∂pathMeasure
        let K := (∏ j : Fin n, if blocks (.inr j)=none then r⁻¹ else 1)*
          ((n.factorial:ℝ)*(a*(r*s)*(16*r)^n*h/h^n))
        let D := restrictSlots (coeffTensor (iteratedFDeriv ℝ n P z)) blocks
        allSplits D K ∧ allTests D (fun _ w=>Real.sqrt (H w)) K := by
  intro F h P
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
  have hEq (p : V ι×V ι) (t : ℝ) (ht : t∈Icc 0 s) : S p t=A₀ p t :=
    axis_paths_agree S A₀ f hr hs hs1 K hK hS hA p t ht
  have hPa : P=fun y : X => includeBlock out (A s 0 (projectBlock none y)
      (projectBlock (some ()) y)-projectBlock (some ()) y) := by
    funext y
    exact congrArg (fun z=>includeBlock out (z-projectBlock (some ()) y))
      (hEq (projectBlock none y,projectBlock (some ()) y) s (right_mem_Icc.mpr hs.le))
  obtain ⟨Y,hY,hP,hB⟩ := actual_axis_physical_weighted_tests hk ha hr hr1 hU hsc hLip x₀ hmode
    hs hs1 hb he hSmall A hA₀ hDt out
  refine ⟨Y,fun y u=>?_,?_,?_⟩
  · rw [hY]
    rw [hEq (r • projectBlock none y,projectBlock (some ()) y) (s*(u:ℝ))
      ⟨mul_nonneg hs.le u.2.1,mul_le_of_le_one_right hs.le u.2.2⟩]
  · rwa [hPa]
  · rw [hPa]
    exact hB

end
end ColdStartV13.GainAxisPhysicalWeightedWitness
#print axioms ColdStartV13.GainAxisPhysicalWeightedWitness.actual_axis_solution_weighted_tests
