import ColdStartV13.V0808MixedHeldScheduledJetEnvelope
import ColdStartV13.V0808MixedHeldScheduledOU
import ColdStartV13.V0808InitialHeldSideDerived

/-! The earned x-jet envelope after normalizing by the actual retained
Haar slice mass. The carrier is the literal erased array under the
original pushed tape; the selected chart density is not replaced. -/
namespace ColdStartV13.V0808MixedHeldNormalizedScheduledJet
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped MeasureTheory Topology
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift lift_isometry)
open ColdStartV13.VisitSparePhysical (basis basis_unit basis_adjoint)
open ColdStartV13.ComparisonPhysicalDraws (readBlock readBlock_apply)
open ColdStartV13.VisitNativeAncestralDensity (State rawLaw vol)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitFullArrayChart (replaceRow)
open ColdStartV13.VisitRootMomentumInverse (initialMomentumAt)
open ColdStartV13.VisitController (Edge)
open ColdStartV13.VisitReducedInitialRow (paddedRows)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0808InitialHeldSideHaar (face restore rootLift face_meas)
open ColdStartV13.VisitRankOneGaussian (remainder read_remainder_zero)
open ColdStartV13.V0808InitialHeldScheduledUpper (NativeFactor)
open ColdStartV13.V0808MixedHeldNativeOUPositionDerivative (positionJet)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => X×X
local notation "Y" => State d n
local notation "V" => (volume : Measure X)

def sideMass (j : Fin n) (f : Y→ℝ) (a : A) : ℝ :=
  ∫ z : S,f (restore j (a,z)) ∂((V).prod V)

def normalized (j : Fin n) (f : Y→ℝ) (a : A) (z : S) : ℝ :=
  f (restore j (a,z))/sideMass j f a

theorem carrier (j : Fin n) (Γ : Measure Y) :
    ∀ᵐ a ∂Γ.map (fun y=>(face j y).1),peek j ((0:X),a)=0 := by
  let L := rootLift (d:=d) j
  have hL : L.adjoint.comp L=ContinuousLinearMap.id ℝ X := lift_isometry _ (basis_unit j)
  have hR (a : A) : L.adjoint a=readBlock j a := by
    ext k
    change (lift (VisitSparePhysical.basis j)).adjoint a k=(readBlock j a) k
    rw [basis_adjoint,readBlock_apply]
  have hM : Measurable (fun y : Y=>(face j y).1) := measurable_fst.comp (face_meas j)
  have hS : MeasurableSet {a : A|peek j ((0:X),a)=0} :=
    measurableSet_eq_fun ((readBlock j).continuous.measurable) measurable_const
  apply (ae_map_iff hM.aemeasurable hS).mpr
  exact ae_of_all _ (fun y=>by
    change readBlock j (remainder L y.2)=0
    rw [←hR]
    exact read_remainder_zero L hL y.2)

theorem scale_dom (F : S→ℝ) (hF : ContDiff ℝ 1 F) {b : ℝ} (hb : 0<b)
    (x₀ : X) (B : X→ℝ) (hB : Integrable B V)
    (hDom : ∀ x∈Metric.closedBall x₀ 1,∀ o : X,‖positionJet F x o‖≤B o) :
    ∃ B' : X→ℝ,Integrable B' V ∧ ∀ x∈Metric.closedBall x₀ 1,∀ o : X,
      ‖positionJet (fun z : S=>F z/b) x o‖≤B' o := by
  refine ⟨fun o=>b⁻¹*B o,hB.const_mul _,?_⟩
  intro x hx o
  have hPair : Differentiable ℝ (fun u : X=>(u,o)) :=
    differentiable_id.prodMk (differentiable_const o)
  have hD : Differentiable ℝ (fun u : X=>F (u,o)) := hF.differentiable_one.comp hPair
  have hS : positionJet (fun z : S=>F z/b) x o=b⁻¹ • positionJet F x o := by
    exact (by simpa only [positionJet,div_eq_inv_mul] using
      ((hD x).hasFDerivAt.const_mul b⁻¹).fderiv)
  rw [hS,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hb.le)]
  exact mul_le_mul_of_nonneg_left (hDom x hx o) (inv_nonneg.mpr hb.le)

theorem actual (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (hist : ℕ→ℝ×ℝ) (step H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge C.p)) (hpaths : Function.Injective paths)
    {t p : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p) :
    let n := (paddedRows C.p H nw g₁ g₂).length
    ∀ ζ : Fin n→ℝ, (∀i,0≤ζ i) → (∀i,ζ i≤1) →
    let M := State d (n+1)
    let i : Fin (n+1) := 0
    let j := Fin.last n
    ∀ E : M≃M, (∀y,E y=replaceRow (lift (basis i))
      (fun x z=>initialMomentumAt C.frame C.p1 ((2*t,x),z)) y) →
    let Γ := (rawLaw C.frame depth ξ hist step H nw time g₁ g₂ paths ζ p).map E
    ∀ {β : ℝ} {Γ₁ : Measure M} (rf : NativeFactor j β Γ₁ Γ),
      ∀ᵐ a ∂Γ.map (fun y=>(face j y).1),∀x₀ : X,
        ∃ B : X→ℝ,Integrable B V ∧ ∀x∈Metric.closedBall x₀ 1,∀o : X,
          ‖positionJet (normalized j rf.fullDensity a) x o‖≤B o := by
  intro n ζ hζ₀ hζ₁ M i j E he Γ β Γ₁ rf
  obtain ⟨f,hLaw,hSmooth,hPos,hDom⟩ :=
    V0808MixedHeldScheduledJetEnvelope.actual C depth hξ hist step H nw time g₁ g₂
      paths hpaths ht hp ζ hζ₀ hζ₁ E he
  have hEq := V0808MixedHeldScheduledOU.density_unique f rf.fullDensity hSmooth.continuous
    rf.fullSmooth.continuous (fun z=>(hPos z).le) (fun z=>(rf.fullPos z).le)
    (hLaw.symm.trans rf.fullLaw)
  have hLocal : ∀ a : ArraySpace (n+1) d,peek j ((0:X),a)=0 → ∀ x₀ : X,
      ∃ B : X→ℝ,Integrable B V ∧ ∀ x∈Metric.closedBall x₀ 1,∀ o : X,
        ‖positionJet (fun z : S=>rf.fullDensity (restore j (a,z))) x o‖≤B o := hEq ▸ hDom
  filter_upwards [carrier j Γ] with a ha
  intro x₀
  obtain ⟨B,hB,hBound⟩ := hLocal a ha x₀
  let F : S→ℝ := fun z=>rf.fullDensity (restore j (a,z))
  have hRest : ContDiff ℝ 1 (fun z : S=>restore j (a,z)) := by
    change ContDiff ℝ 1 (fun z : S=>(z.1,a+rootLift j z.2))
    exact contDiff_fst.prodMk (contDiff_const.add ((rootLift j).contDiff.comp contDiff_snd))
  have hF : ContDiff ℝ 1 F := (rf.fullSmooth.of_le (by norm_num)).comp hRest
  exact scale_dom F hF (rf.sideMassPos a) x₀ B hB hBound

end
end ColdStartV13.V0808MixedHeldNormalizedScheduledJet
#assert_standard_axioms ColdStartV13.V0808MixedHeldNormalizedScheduledJet.actual
#print axioms ColdStartV13.V0808MixedHeldNormalizedScheduledJet.actual
