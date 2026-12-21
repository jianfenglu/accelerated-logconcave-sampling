import ColdStartV13.VisitImpulseNativeDeltaCurrent
import ColdStartV13.VisitImpulseNativeDeltaEnergy
import ColdStartV13.VisitImpulseNativeDeltaFibre

namespace ColdStartV13.VisitImpulseNativeDeltaPhi
open Set MeasureTheory ProbabilityTheory Filter ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitFreshFittedClock ColdStartV13.VisitCoefficientLocalPiolaChart
open ColdStartV13.VisitCoefficientLocalZeroVelocity ColdStartV13.VisitCoefficientZeroSkewOrbit
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainLag
open ColdStartV13.VisitImpulseScheduledFibrePrice ColdStartV13.VisitImpulseNativeDeltaCurrent
open ColdStartV13.VisitImpulseClockWeightedSkew ColdStartV13.VisitImpulseNativeDeltaColumn
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientArrayCurvature
open ColdStartV13.VisitCoefficientActiveBudget ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitProjectionWeights ColdStartV13.VisitImpulseNativeNonzeroAdjoint
open scoped Topology ContDiff RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X

theorem canonical_clock {p : ℕ} {q L r : ℝ} (F : Frame p q L X) (hr : 0<r) (hr₁ : r≤1)
    (x : X) (w : B) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    phi0 F hr hr₁ u (x,w)=(clock false false F hr hr₁ x u w,clock true false F hr hr₁ x u w) := by
  have ha := add_chart false F hr hr₁ ⟨u,hu⟩ (x,w)
  have hb : phi0 F hr hr₁ u (x,w)=
      w+VisitFreshLiteralPair.correction F hr hr₁ (times false ⟨u,hu⟩) x w := by
    change w-correction F hr hr₁ u (x,w)=_
    rw [signed_correction F hr hr₁ hu x w,sub_neg_eq_add]
    rfl
  have hc : clk false F hr hr₁ u (x,w)=
      (clock false false F hr hr₁ x u w,clock true false F hr hr₁ x u w) := rfl
  exact (hb.trans ha.symm).trans hc

theorem exact_current_velocity (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1)
    (x : X) (w : B) {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) (v : X) (U : B→ℝ)
    (hU : fderiv ℝ U w=referenceCovector w-(innerSL ℝ v).comp (ContinuousLinearMap.snd ℝ X X)) :
    let Θ := fun w=>phi0 C.frame hr hr₁ u (x,w)
    let Φ := fun b=>clock b false C.frame hr hr₁ x
    let V := VisitCoefficientZeroSkewOrbit.velocity C x hr hr₁
    let L := fun b=>(deriv (fun t=>Φ b t w) u)-
      (fderiv ℝ (Φ b u) w) (V w) + (fderiv ℝ (Φ b u) w) (skewScore C hr hr₁ x w v)
    (deriv (fun t=>phi0 C.frame hr hr₁ t (x,w)) u)-
      (fderiv ℝ Θ w) (VisitImpulseClockWeightedSkew.velocity pairBasis U (K C hr hr₁ x) w) =
      (L false,L true) := by
  intro Θ Φ V L
  have hA : 90≤C.A := by have := C.hA; omega
  have hu' : u∈Icc (0:ℝ) 1 := ⟨hu.1.le,hu.2.le⟩
  have hΦ (b : Bool) := VisitFreshFittedClock.rows hA C.k16 rfl C.cut C.hk hr hr₁
    C.hU C.hsc C.hlip C.x₀ C.hmode b false x hu'
  have hΘ : Θ=fun w=>(Φ false u w,Φ true u w) :=
    funext (fun z=>canonical_clock C.frame hr hr₁ x z hu')
  have htime : (fun t=>phi0 C.frame hr hr₁ t (x,w)) =ᶠ[𝓝 u]
      (fun t=>(Φ false t w,Φ true t w)) := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
    exact canonical_clock C.frame hr hr₁ x w ⟨ht.1.le,ht.2.le⟩
  have hW : deriv (fun t=>phi0 C.frame hr hr₁ t (x,w)) u =
      (deriv (fun t=>Φ false t w) u,deriv (fun t=>Φ true t w) u) := by
    rw [htime.deriv_eq]
    exact (((hΦ false).2.2 w).prodMk ((hΦ true).2.2 w)).deriv
  have hD : fderiv ℝ Θ w=(fderiv ℝ (Φ false u) w).prod (fderiv ℝ (Φ true u) w) := by
    rw [hΘ]
    exact ((((hΦ false).1.differentiable (by simp) w).hasFDerivAt).prodMk
      (((hΦ true).1.differentiable (by simp) w).hasFDerivAt)).fderiv
  rw [hW,hD,VisitImpulseNativeDeltaCurrent.weighted C hr hr₁ x w v U hU]
  change (_,_) - ((fderiv ℝ (Φ false u) w) (V w-skewScore C hr hr₁ x w v),
    (fderiv ℝ (Φ true u) w) (V w-skewScore C hr hr₁ x w v))=_
  apply Prod.ext <;> simp only [Prod.fst_sub,Prod.snd_sub,map_sub,L] <;> abel

/-- The raw Φ⁰ entropy velocity is the same already-verified array
Δ priced by the velocity bill. The score is read from the original
finite-p full-array Gibbs potential, not supplied by the caller. -/
theorem native_field (C : Data d) (u : C.ClockChoice) (μ : Measure X) [IsProbabilityMeasure μ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    {s p : ℝ} (hp : 10≤p) (hu : (u i a:ℝ)∈Ioo (0:ℝ) 1)
    (y : ArraySpace (Total C.p C.H+1) d) :
    let l := List.ofFn a.2
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j := nodeSlot C i a
    let β := gain p
    let e := full β (retained C.p C.H ζ s)
    let α := center C.frame x i.val l y
    let w := VisitImpulseFullArrayPair.pair j y
    let U := fun z : B=>arrayV μ β e (y+putPair j (z-w))
    let Θ := fun z=>phi0 C.frame hr.1 hr.2 (u i a) (α,z)
    (deriv (fun t=>phi0 C.frame hr.1 hr.2 t (α,w)) (u i a))-
      fderiv ℝ Θ w (VisitImpulseClockWeightedSkew.velocity pairBasis U (K C hr.1 hr.2 α) w) =
      WithLp.ofLp (VisitImpulseNativeDeltaEnergy.delta C u μ x i a false ζ s p y) := by
  intro l hr j β e α w U Θ
  let v := (s*reduced C.p C.H ζ j) • z μ β (normalizedRead β e y)
  have h : fderiv ℝ U w=referenceCovector w-pA μ β e j y :=
    (VisitImpulseNativeDeltaFibre.pullback_score μ (physical_gain hp).2.2 e j y).fderiv
  have hP : pA μ β e j y=(innerSL ℝ v).comp (ContinuousLinearMap.snd ℝ X X) :=
    VisitImpulseNativeDeltaFibre.retained_pA μ β ζ j s y
  rw [hP] at h
  exact exact_current_velocity C hr.1 hr.2 α w hu v U h

end
end ColdStartV13.VisitImpulseNativeDeltaPhi
#print axioms ColdStartV13.VisitImpulseNativeDeltaPhi.canonical_clock
#print axioms ColdStartV13.VisitImpulseNativeDeltaPhi.exact_current_velocity
#print axioms ColdStartV13.VisitImpulseNativeDeltaPhi.native_field
