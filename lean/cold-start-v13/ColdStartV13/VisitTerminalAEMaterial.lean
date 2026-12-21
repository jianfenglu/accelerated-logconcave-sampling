import ColdStartV13.VisitTerminalAEMoving
import ColdStartV13.VisitCoefficientResidualMotion
import ColdStartV13.VisitCoefficientVelocityMoment
/-! The literal finite-KL array endpoint for a physical coefficient path.
Requires only the initial row and the restricted material cost under that
same path. No time differentiability, global domination, velocity moment,
or assumed energy estimate on the target row. -/
namespace ColdStartV13.VisitTerminalAEMaterial
open MeasureTheory ProbabilityTheory Filter Set Finset InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientScoreMotion ColdStartV13.VisitCoefficientLieDivergence
open ColdStartV13.VisitCoefficientMaterialAdjoint ColdStartV13.VisitCoefficientResidualMotion
open ColdStartV13.VisitTerminalAEMoving ColdStartV13.VisitCoefficientVelocityMoment
open ColdStartV13.VisitCoefficientArrayCurvature ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.RetainedWarmLikelihood
open scoped Topology
noncomputable section
variable {m d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "γ" => stdGaussian X
local notation "res" => VisitCoefficientMaterialAdjoint.residual
set_option maxHeartbeats 600000 in
theorem material_endpoint (μ : Measure X) [IsProbabilityMeasure μ] {β a b : ℝ}
    (hb : 0<β) (hβ : β^2<1) (hkl : klDiv μ γ≠⊤) (hab : a≤b) (e h : ℝ→Fin m→ℝ)
    {J : Set ℝ} (hc : IsCompact J) (hJ : ∀ t∈Icc a b,J∈𝓝 t)
    (he : ∀ s∈J,∀ k,HasDerivAt (fun r => e r k) (h s k) s)
    (hh : ∀ k,ContinuousOn (fun s=>h s k) J) (hlen : ∀ s∈J,(∑ k,e s k^2)=β^2)
    (B : Y→ℝ) (hB : ContDiff ℝ 1 B) (N : Y→Y) (hN : ContDiff ℝ 2 N) (P : ℝ→ℝ)
    (hiP : IntegrableOn P (Ioc a b)) :
    let law := fun s=>(sourceRetainedJoint μ (axis β (e s)) β).fst
    let E := fun s=>res μ β (e s) B N
    let w := fun s=>velocity μ β (e s) (h s)
    let U := fun s y=> fderiv ℝ B y (w s y)-rowAdjoint (arrayV μ β (e s)) (correctedRow μ β (e s) (h s) N) y
    Integrable (fun y=>(E a y)^2) (law a) →
    (∀ᵐ s ∂volume.restrict (Ioc a b),Integrable (fun y=>(U s y)^2) (law s) ∧ (∫ y,(U s y)^2 ∂law s)≤P s) →
    Integrable (fun y=>(E b y)^2) (law b) ∧
      (∫ y,(E b y)^2 ∂law b)≤2*(∫ y,(E a y)^2 ∂law a)+4*(b-a)*(∫ t in Ioc a b,P t) := by
  intro law E w U hA hC
  let D := fun t=>motion μ β (e t) (h t) N
  have hec (k) : ContinuousOn (fun s=>e s k) J := fun s hs => (he s hs k).continuousAt.continuousWithinAt
  obtain ⟨hE',hD'⟩ := joint μ hβ e h hec hh B hB N hN
  let Z := ∫ x,‖z μ β x‖^2 ∂retainedLaw μ β
  let V := fun s=> (∑ k,h s k^2)*Z
  have hsub : Icc a b ⊆ J := fun s hs=>mem_of_mem_nhds (hJ s hs)
  have hvc : ContinuousOn V (Icc a b) :=
    ((continuousOn_finsetSum _ (fun k _ => (hh k).pow 2)).mul continuousOn_const).mono hsub
  have hiV : IntegrableOn V (Ioc a b) := (hvc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  apply unbounded_endpoint μ hb hβ hab e h hc hJ he hh hlen E D
      (fun s hs y=>time μ hβ e (h s) (he s hs) B N y)
      (fun s _ => smooth μ hβ (e s) B hB N hN) hE' hD' P V hiP hiV hA
  · filter_upwards [hC,ae_restrict_mem measurableSet_Ioc (μ:=volume)] with s hCs hss
    have hs : s∈Icc a b := ⟨hss.1.le,hss.2⟩
    have heq (y : Y) : D s y+fderiv ℝ (E s) y (w s y)=U s y := by
      have hmEq := actual_material_adjoint μ hβ e (h s) (he s (hsub hs))
        (Filter.mem_of_superset (hJ s hs) (fun r hr=>hlen r hr)) B (hB.differentiable one_ne_zero) N hN y
      change deriv (fun r=>E r y) s+_=_ at hmEq
      have ht : HasDerivAt (fun r=>E r y) (D s y) s := time μ hβ e (h s) (he s (hsub hs)) B N y
      rwa [ht.deriv] at hmEq
    have hex : (fun y => (D s y + fderiv ℝ (E s) y (w s y))^2) = (fun y => (U s y)^2) :=
      funext (fun y => congrArg (fun r : ℝ=>r^2) (heq y))
    change Integrable (fun y => (D s y+fderiv ℝ (E s) y (w s y))^2) (law s) ∧
      (∫ y,(D s y+fderiv ℝ (E s) y (w s y))^2 ∂law s)≤P s
    rw [hex];exact hCs
  · intro s hs
    obtain ⟨hi, hv⟩ := velocity_energy μ hb hβ hkl (e s) (h s) (hlen s (hsub hs))
    exact ⟨hi,hv.le⟩
end
end ColdStartV13.VisitTerminalAEMaterial
#print axioms ColdStartV13.VisitTerminalAEMaterial.material_endpoint

