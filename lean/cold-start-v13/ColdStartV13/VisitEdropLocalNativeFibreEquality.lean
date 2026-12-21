import ColdStartV13.VisitImpulseNativeTrueAvClock
import ColdStartV13.VisitImpulseNativeTypedSignedClock
import ColdStartV13.VisitEdropLocalNativeMeans

namespace ColdStartV13.VisitEdropLocalNativeFibreEquality
open Set Filter MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitImpulseFullArrayPair
open ColdStartV13.VisitImpulseNativeTypedCovector ColdStartV13.VisitImpulseNativeTrueAvSource
open ColdStartV13.VisitImpulseNativeTrueAvRead ColdStartV13.VisitImpulseNativeTrueAvClock
open ColdStartV13.VisitImpulseNativeTypedLogPort ColdStartV13.VisitImpulseNativeRawRate
open ColdStartV13.VisitImpulseNativeNonzeroAdjoint ColdStartV13.VisitImpulseNativeSignedAlgebra
open ColdStartV13.VisitEdropLocalNativeCovector (u)
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X

theorem clock_inside {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) (C : Data d)
    (i : Root C.p) (a : Prefix C.p C.H) : (u C t i a : ℝ)=t := by
  change max 0 (min 1 t)=t
  rw [min_eq_right ht.2.le,max_eq_right ht.1.le]

/-- The strict native fixed-fibre proof already pays the combined
p_A+hhat test before using divergence. Expose that exact L¹ input. -/
theorem combined_integrable (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    {t s p : ℝ} (ht : t∈Ioo (0:ℝ) 1) (hs : s∈Icc (0:ℝ) (1/16))
    (hKL : klDiv (Λ.condKernel x) (stdGaussian X)≠⊤)
    (hFin : VisitCoefficientLocalEndpoint.energy C (u C t) i a false .lag Λ ζ 1 s x (max 10 p)≠⊤) :
    Integrable (fun y=>VisitImpulseNativeTrueAvSignedClock.payoff C (u C t) Λ i a ζ (((s,x),p),y))
      (tape C Λ ζ ((s,x),p)) := by
  let u₀ := u C t
  let w := max 10 p
  let μ := Λ.condKernel x
  let l := List.ofFn a.2
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let j := nodeSlot C i a
  let ρ := law C μ ζ s w
  let V : Raw C→B := v C hr.1 hr.2 (u₀ i a) x i.val l j
  let S : Raw C→B := skewPair C hr.1 hr.2 x i.val l j μ (VisitCoefficientJointHessianPrice.gain w) ζ s
  let Q : B→L[ℝ] Raw C := putPair j
  let f := loss C u₀ μ x i a ζ s w
  have hw : 10≤w := le_max_left _ _
  have hu : (u₀ i a : ℝ)∈Ioo (0:ℝ) 1 := (clock_inside ht C i a).symm ▸ ht
  have hV : MemLp V 2 ρ := (VisitImpulseNativeVelocityDomain.actual C u₀ μ hKL x i a ζ
    (s:=s) (p:=w) hs hw).1
  have hS : Integrable (fun y=>fderiv ℝ f y (Q (V y-S y))) ρ :=
    (VisitImpulseNativeTypedLogTests.rate_products C u₀ Λ x i a ζ (s:=s) (w:=w)
      hs hw hKL hFin hV).1
  have hρ : tape C Λ ζ ((s,x),p)=ρ := by
    calc
      _ = law C (Λ.condKernel x) ζ s (pRead ((s,x),p)) := by
        rw [tape_apply,sRead_eq ((s,x),p) hs]
      _ = ρ := by
        change law C (Λ.condKernel x) ζ s (max 10 p)=ρ
        rfl
  rw [hρ]
  apply hS.congr
  filter_upwards with y
  have h := VisitImpulseNativeSignedAlgebra.payoff C u₀ μ x i a ζ (s:=s) (p:=w) hw hu y
  dsimp only at h
  change fderiv ℝ f y (Q (V y-S y))=_
  unfold VisitImpulseNativeTrueAvSignedClock.payoff
  simp only [sRead_eq ((s,x),p) hs,pRead]
  exact h

/-- Actual original fixed-clock physical rate equals the sum of the
two real conditional means whenever the named finite fibre prices
are available on that physical slice. -/
theorem actual (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    {t s p : ℝ} (ht : t∈Ioo (0:ℝ) 1) (hs : s∈Icc (0:ℝ) (1/16))
    (hKL : klDiv (Λ.condKernel x) (stdGaussian X)≠⊤)
    (hFin : VisitCoefficientLocalEndpoint.energy C (u C t) i a false .lag Λ ζ 1 s x (max 10 p)≠⊤)
    (hCross : VisitEdropLocalNativeMeans.cross C Λ i a ζ (t,((s,x),p))≠⊤) :
    (∫ y,rate C i a t (((s,x),p),y) ∂tape C Λ ζ ((s,x),p))=
      VisitEdropLocalNativeMeans.mean C Λ ζ (VisitEdropLocalNativePayoffBorel.input C Λ i a ζ) (t,((s,x),p))+
      VisitEdropLocalNativeMeans.mean C Λ ζ (VisitEdropLocalNativePayoffBorel.lagTerm C Λ i a ζ) (t,((s,x),p)) := by
  let z : Param d := ((s,x),p)
  let ρ := tape C Λ ζ z
  let I := fun y=>VisitEdropLocalNativePayoffBorel.input C Λ i a ζ (t,(z,y))
  let L := fun y=>VisitEdropLocalNativePayoffBorel.lagTerm C Λ i a ζ (t,(z,y))
  let P := fun y=>VisitImpulseNativeTrueAvSignedClock.payoff C (u C t) Λ i a ζ (z,y)
  have hm := (VisitEdropLocalNativePayoffBorel.joint C Λ i a ζ).2.comp
    (show Measurable (fun y : Raw C=>(t,(z,y))) from
      measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hL : Integrable L ρ := by
    refine ⟨hm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs,L,ρ,z,VisitEdropLocalNativeMeans.cross] using
      (lt_top_iff_ne_top.mpr hCross)
  have hP : Integrable P ρ := combined_integrable C Λ x i a ζ ht hs hKL hFin
  have hE (y : Raw C) : P y=I y+L y :=
    VisitEdropLocalNativePayoffBorel.exact_payoff C Λ i a ζ (t,(z,y))
  have hI : Integrable I ρ :=
    (hP.sub hL).congr (ae_of_all _ (fun y=>by change P y-L y=I y; rw [hE,add_sub_cancel_right]))
  have hu : (u C t i a : ℝ)∈Ioo (0:ℝ) 1 := (clock_inside ht C i a).symm ▸ ht
  have hRate : (∫ y,rate C i a t (z,y) ∂ρ)=∫ y,P y ∂ρ := by
    have h := VisitImpulseNativeTypedSignedClock.actual C (u C t) Λ x i a ζ (s:=s) (w:=max 10 p)
      hs (le_max_left _ _) hu hKL hFin
    change (∫ y,rate C i a t (z,y) ∂tape C Λ ζ z)=
      ∫ y,VisitImpulseNativeTrueAvSignedClock.payoff C (u C t) Λ i a ζ (z,y) ∂tape C Λ ζ z
    rw [tape_apply,sRead_eq z hs]
    unfold VisitImpulseNativeTrueAvSignedClock.payoff
    simp only [sRead_eq z hs,pRead]
    change (∫ y,rate C i a (u C t i a : ℝ) (z,y) ∂law C (Λ.condKernel x) ζ s (max 10 p))=
      ∫ y,input C (Λ.condKernel x) ζ s (max 10 p) (nodeSlot C i a) y
        (WithLp.ofLp (VisitImpulseNativeDeltaEnergy.delta C (u C t) (Λ.condKernel x) x i a false ζ s (max 10 p) y))+
        lag C (u C t) (Λ.condKernel x) x i a ζ s (max 10 p) y
        (WithLp.ofLp (VisitImpulseNativeDeltaEnergy.delta C (u C t) (Λ.condKernel x) x i a false ζ s (max 10 p) y))
        ∂law C (Λ.condKernel x) ζ s (max 10 p) at h
    rw [clock_inside ht C i a] at h
    exact h
  exact hRate.trans ((integral_congr_ae (ae_of_all _ hE)).trans (integral_add hI hL))

end
end ColdStartV13.VisitEdropLocalNativeFibreEquality
#print axioms ColdStartV13.VisitEdropLocalNativeFibreEquality.combined_integrable
#print axioms ColdStartV13.VisitEdropLocalNativeFibreEquality.actual
