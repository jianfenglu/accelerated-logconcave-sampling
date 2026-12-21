import ColdStartV13.GainAxisTerminalAnisotropic
import ColdStartV13.GainAxisWeightedBlockUnits

/-! The actual physical terminal A field, with heterogeneous x and W
derivative slots, retains the sharp single-axis tested HS budget. -/
open Set MeasureTheory Finset
open scoped ContDiff
namespace ColdStartV13.GainAxisPhysicalWeightedTests

noncomputable section

open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.V13GainPhysicalRows ColdStartV13.ImplicitRowVolterra
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowTensorSlots
open ColdStartV13.ImplicitRowTestedSlots ColdStartV13.CumulantMajorant
open ColdStartV13.GainAxisTerminalJets ColdStartV13.GainAxisTerminalAnisotropic
open ColdStartV13.GainAxisWeightedBlockUnits ColdStartV13.GainAxisBlockUnits
open ColdStartV13.GainAxisSharpGeometry
open ColdStartV13.V13PosteriorForce ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.ImplicitRowContinuumScale ColdStartV13.ImplicitRowKernelExact
open ColdStartV13.GainAxisIntegratedHessian
open ColdStartV13.GainAxisTestedRestriction

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "X" => GainInput (J:=Unit) (ι:=ι)

set_option maxHeartbeats 1500000 in
/-- An exact matrix/tensor tested energy for actual terminal A in
physical (x,W) coordinates. Use n=2 in the inverse-variation formula
and n=3 for the next spatial derivative, choosing blocks as needed.
No bound on a vector-valued HS tensor without a test is claimed. -/
theorem actual_axis_physical_weighted_tests {U : V ι→ℝ} {κ a r s b e : ℝ}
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
    (out : Option Unit) :
    let F := scaledPotential U a
    let h := r*Real.sqrt (1-s^2)
    let P := fun y : X => includeBlock out (A s 0 (projectBlock none y)
      (projectBlock (some ()) y) - projectBlock (some ()) y)
    ∃ Y : X→C(UnitInterval,V ι),
      (∀ y u, Y y u = (r • projectBlock none y) +
        (r*s*(u:ℝ)) • A (s*(u:ℝ)) 0 (r • projectBlock none y) (projectBlock (some ()) y)) ∧
      ContDiff ℝ ω P ∧
      ∀ (z : X) (n : ℕ) (blocks : PUnit.{1}⊕Fin n→Option Unit), 0<n →
        let H := fun w=>∫ t,observationHessian F (extend (radius r s) t)
          (extend (Y (axisUnits r z)) t) (WithLp.toLp 2 w)/a ∂pathMeasure
        let K := (∏ j : Fin n, if blocks (.inr j)=none then r⁻¹ else 1)*
          ((n.factorial:ℝ)*(a*(r*s)*(16*r)^n*h/h^n))
        let D := restrictSlots (coeffTensor (iteratedFDeriv ℝ n P z)) blocks
        allSplits D K ∧ allTests D (fun _ w => Real.sqrt (H w)) K := by
  intro F h P
  let x := fun y : X => r • projectBlock none y
  let W : X→L[ℝ]V ι := projectBlock (some ())
  let E := fun y : X => A s 0 (x y) (W y)
  let D := fun y : X => includeBlock out (E y-W y)
  obtain ⟨Y,Q,hY,hQ,hYE,hQE,hDer,hC⟩ := actual_terminal_axis_anisotropic hk ha hr hr1 hU hsc hLip x₀ hmode
    hs hs1 hb he hSmall A hA₀ hDt
  have hInt (y : X) : E y-W y=(-r*s) • ∫ u in Icc (0:ℝ) 1, extend (Q y) u := by
    simpa only [iteratedFDeriv_zero_apply] using hDer 0 y (Fin.elim0 : Fin 0→X)
  let t : UnitInterval := ⟨1,by norm_num⟩
  have hi : IntegrableOn (fun _ : ℝ => -r*s) (Icc 0 1) volume :=
    integrableOn_const (hs:=by simp [Real.volume_Icc])
  let L := (ContinuousMap.evalCLM ℝ t).comp (prefixCLM _ hi (E:=V ι))
  have hI : (fun y => E y-W y) = L ∘ Q := by
    funext y
    rw [hInt]
    change _=prefixCLM (fun _ : ℝ => -r*s) hi (Q y) t
    rw [prefixCLM_apply,integral_smul]
  have hD : ContDiff ℝ ω D := by
    change ContDiff ℝ ω ((includeBlock (ι:=ι) out) ∘ fun y=>E y-W y)
    rw [hI]
    exact (includeBlock (ι:=ι) out).contDiff.comp (L.contDiff.comp hQ)
  have hP : P=D ∘ axisUnits r := by
    funext y
    change includeBlock out (A s 0 (projectBlock none y) (projectBlock (some ()) y)
      -projectBlock (some ()) y) =
      includeBlock out (A s 0 (r • projectBlock none (axisUnits r y))
        (projectBlock (some ()) (axisUnits r y))-projectBlock (some ()) (axisUnits r y))
    rw [axisUnits_center hr,axisUnits_normal]
  have hUnits : ContDiff ℝ ω (axisUnits r : X→L[ℝ]X) := (axisUnits r : X→L[ℝ]X).contDiff
  refine ⟨Y,hYE,by rw [hP]; exact hD.comp hUnits,fun z n blocks hn=>?_⟩
  let q := fun j : Option Unit => if j=none then r⁻¹ else 1
  have hq (j : Option Unit) : 0≤q j := by
    unfold q
    split <;> positivity
  let H := fun w => ∫ t, observationHessian F (extend (radius r s) t)
    (extend (Y (axisUnits r z)) t) (WithLp.toLp 2 w)/a ∂pathMeasure
  have h₀ : H 0=0 := by simp [H,observationHessian]
  have hData := hC out (axisUnits r z) n hn
  change allSplits (coeffTensor (jet D (axisUnits r z) n)) (a*(r*s)*(16*r)^n*h/h^n) ∧
    allTests (coeffTensor (jet D (axisUnits r z) n))
      (fun _ w => Real.sqrt (blockReference H w)) (a*(r*s)*(16*r)^n*h/h^n) at hData
  dsimp only
  rw [hP]
  exact ⟨splits_blockScaled_taylor D (hD.of_le (by simp)) q hq z blocks H hData.1 hData.2,
    tested_blockScaled_taylor_hessian D (hD.of_le (by simp)) q hq z blocks H h₀ hData.1 hData.2⟩

end
end ColdStartV13.GainAxisPhysicalWeightedTests
#print axioms ColdStartV13.GainAxisPhysicalWeightedTests.actual_axis_physical_weighted_tests
