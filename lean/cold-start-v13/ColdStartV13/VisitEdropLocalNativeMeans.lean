import ColdStartV13.VisitEdropLocalNativePayoffBorel
import Mathlib.Probability.Kernel.MeasurableIntegral

namespace ColdStartV13.VisitEdropLocalNativeMeans
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitImpulseNativeTrueAvSource ColdStartV13.VisitImpulseNativeTypedCovector
open ColdStartV13.VisitEdropLocalNativeCovector (u covector_eq)
open scoped ENNReal ProbabilityTheory
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "P" => ℝ×Param d

def mean (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (f : ℝ×(Param d×Raw C)→ℝ) (a : P) : ℝ :=
  ∫ y,f (a.1,(a.2,y)) ∂tape C Λ ζ a.2

theorem mean_measurable (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (f : ℝ×(Param d×Raw C)→ℝ) (hf : Measurable f) :
    Measurable (mean C Λ ζ f) := by
  let K : Kernel P (Raw C) := (tape C Λ ζ).comap Prod.snd measurable_snd
  let g : P×Raw C→ℝ := fun z=>f (z.1.1,(z.1.2,z.2))
  have hg : Measurable g :=
    hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  change Measurable (fun a : P=>∫ y,f (a.1,(a.2,y)) ∂tape C Λ ζ a.2)
  simpa only [g,K,Kernel.comap_apply] using
    (hg.stronglyMeasurable.integral_kernel_prod_right' (κ:=K)).measurable

def cross (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (z : P) : ℝ≥0∞ :=
  ∫⁻ y,ENNReal.ofReal |VisitEdropLocalNativePayoffBorel.lagTerm C Λ i a ζ (z.1,(z.2,y))|
    ∂tape C Λ ζ z.2

theorem cross_measurable (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) :
    Measurable (cross C Λ i a ζ) := by
  let K : Kernel P (Raw C) := (tape C Λ ζ).comap Prod.snd measurable_snd
  let g : P×Raw C→ℝ≥0∞ := fun z=>ENNReal.ofReal
    |VisitEdropLocalNativePayoffBorel.lagTerm C Λ i a ζ (z.1.1,(z.1.2,z.2))|
  have hV := (VisitEdropLocalNativePayoffBorel.joint C Λ i a ζ).2
  have hg : Measurable g := by
    have ht := (hV.comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).norm.ennreal_ofReal
    simpa only [g,Real.norm_eq_abs,Function.comp_apply] using ht
  change Measurable (fun z : P=>∫⁻ y,
    ENNReal.ofReal |VisitEdropLocalNativePayoffBorel.lagTerm C Λ i a ζ (z.1,(z.2,y))|
    ∂tape C Λ ζ z.2)
  simpa only [g,K,Kernel.comap_apply] using hg.lintegral_kernel_prod_right' (κ:=K)

/-- Exact observed absolute lag magnitude inside the original
conditional kernel, not a reordered bound on an arbitrary version. -/
theorem cross_eq (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    (t s : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) (x : X) (p : ℝ) :
    cross C Λ i a ζ (t,((s,x),p))=
      VisitImpulseNativeMixedBill.cross C (u C t) Λ x i a ζ s (max 10 p) := by
  unfold cross
  rw [tape_apply,sRead_eq ((s,x),p) hs]
  calc
    _ = ∫⁻ y,ENNReal.ofReal |VisitEdropLocalClockPayoff.lagTerm C (u C t)
        (Λ.condKernel x) x i a ζ s (max 10 p) y|
        ∂law C (Λ.condKernel x) ζ s (max 10 p) := by
      apply lintegral_congr
      intro y
      let q : Param d := ((s,x),p)
      change ENNReal.ofReal |VisitEdropLocalNativePayoffBorel.lagTerm C Λ i a ζ (t,(q,y))|=_
      unfold VisitEdropLocalNativePayoffBorel.lagTerm
      rw [←VisitEdropLocalNativePayoffBorel.delta_eq C Λ i a ζ (t,(q,y))]
      simp only [q,sRead_eq ((s,x),p) hs,pRead,VisitEdropLocalClockPayoff.lagTerm]
    _ = _ := VisitEdropLocalClockPayoff.lag_abs C (u C t) Λ x i a ζ s (max 10 p)

theorem lag_mean_bound (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (v : P) :
    ENNReal.ofReal |mean C Λ ζ (VisitEdropLocalNativePayoffBorel.lagTerm C Λ i a ζ) v|
      ≤cross C Λ i a ζ v := by
  unfold mean cross
  simpa only [Real.enorm_eq_ofReal_abs] using
    (enorm_integral_le_lintegral_enorm (μ:=tape C Λ ζ v.2)
      (fun y=>VisitEdropLocalNativePayoffBorel.lagTerm C Λ i a ζ (v.1,(v.2,y))))

end
end ColdStartV13.VisitEdropLocalNativeMeans
#print axioms ColdStartV13.VisitEdropLocalNativeMeans.mean_measurable
#print axioms ColdStartV13.VisitEdropLocalNativeMeans.cross_measurable
#print axioms ColdStartV13.VisitEdropLocalNativeMeans.cross_eq
#print axioms ColdStartV13.VisitEdropLocalNativeMeans.lag_mean_bound
