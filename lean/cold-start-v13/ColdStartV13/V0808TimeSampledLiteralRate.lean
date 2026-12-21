import ColdStartV13.V0808TimeParameterizedClockMean
import ColdStartV13.V0808ScheduledLiteralRate
import ColdStartV13.V0808InitialHeldScheduledCEFace
import ColdStartV13.V0808MixedT4NativeDensityBorelCore
import ColdStartV13.V0903QuantitativeLengthRealize

/-! One Borel derivative of the same original root-only clock, indexed by
actual sampled length and precision. The phase likelihood and physical
root chart are unchanged, and each realized padded array uses precisely
the one retained root coefficient of this representative. -/
namespace ColdStartV13.V0808TimeSampledLiteralRate
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.VisitMovingGainScore (readL)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitSparePhysical (precisionGain observedColumn scaledSpare spareGain)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitComplementDensity (pairDensity pairDensity_contDiff stdDensity stdDensity_contDiff)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.VisitLengthDensity (lo hi)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff paddedCoeff_initial)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced)
open ColdStartV13.V0808InitialHEBRootProduct (rootOnly)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808OldPositionFisher (prior)
open ColdStartV13.V0808OldBracketL1 (likelihood)
open ColdStartV13.V0808ClosedScheduledMean (b alpha)
open ColdStartV13.V0808ClosedNativeChart (slice)
open ColdStartV13.V0808ScheduledLiteralRate (literal)
noncomputable section
variable {d : ℕ}
local notation "P" => ℝ×ℝ
local notation "X" => Space d
local notation "T" => ℝ×P

def coeff (n : ℕ) (s : ℝ) (i : Fin n) : ℝ := if i.val=0 then s else 0

def selected (D : Inputs d) (n : ℕ) (q : P) : State d (n+1)→ℝ :=
  raw (likelihood D.C D.depth D.ξ D.hist D.step (max 10 q.2)) (b (coeff n q.1) (max 10 q.2))

def mean (D : Inputs d) (n : ℕ) : T→ℝ :=
  V0808TimeParameterizedClockMean.mean D.C (prior D.C) (selected D n)
    (fun q=>alpha (coeff n q.1) (max 10 q.2))

def domain : Set T := {q|q.1∈Ioo (0:ℝ) (1/2) ∧ q.2.1∈Ioo lo hi ∧ 10≤q.2.2}

def rate (D : Inputs d) (n : ℕ) : T→ℝ :=
  domain.indicator (fun z=>deriv (fun t=>mean D n (t,z.2)) z.1)

theorem coefficients (D : Inputs d) {s : ℝ} (hs : sampleLength (1/16) D.g₁ D.g₂=s) :
    D.retainedColumn=coeff D.count s := by
  funext i
  by_cases h : i.val=0
  · have hi : i=(⟨0,by simp [Inputs.count,paddedRows]⟩ : Fin D.count) := Fin.ext h
    rw [show coeff D.count s i=s from ite_eq_left h]
    change reduced (paddedCoeff D.C.p D.H D.nw D.g₁ D.g₂) D.reduction i=s
    rw [reduced,show D.reduction i=1 by simp [Inputs.reduction,rootOnly,h],one_mul,
      hi,paddedCoeff_initial,hs]
  · change rootOnly i*paddedCoeff D.C.p D.H D.nw D.g₁ D.g₂ i=coeff D.count s i
    simp [coeff,rootOnly,h]

private theorem coeff_meas (n : ℕ) (i : Fin n) :
    Measurable (fun q : P=>coeff n q.1 i) := by
  unfold coeff
  split_ifs
  · exact measurable_fst
  · exact measurable_const

private theorem complete_meas (n : ℕ) (i : Fin (n+1)) :
    Measurable (fun q : P=>spareCompletion (coeff n q.1) i) := by
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp only [spareCompletion,Fin.snoc_last]
    exact Real.continuous_sqrt.measurable.comp (measurable_const.sub
      (Finset.measurable_sum _ (fun j _=>(coeff_meas n j).pow_const 2)))
  · simp only [spareCompletion,Fin.snoc_castSucc]
    exact coeff_meas n j

private theorem beta_meas : Measurable (fun p : ℝ=>precisionGain p) :=
  Real.continuous_sqrt.measurable.comp (measurable_id.div (measurable_const.add measurable_id))

private theorem column_meas (n : ℕ) (i : Fin (n+1)) :
    Measurable (fun q : P=>b (coeff n q.1) (max 10 q.2) i) := by
  let β : P→ℝ := fun q=>precisionGain (max 10 q.2)
  let a : P→Fin (n+1)→ℝ := fun q=>spareCompletion (coeff n q.1)
  let j := Fin.last n
  have hβ : Measurable β := beta_meas.comp (measurable_const.max measurable_snd)
  have ha (i : Fin (n+1)) : Measurable (fun q=>a q i) := complete_meas n i
  have hγ : Measurable (fun q=>spareGain (a q) j (β q)) := by
    unfold spareGain
    exact (Real.continuous_sqrt.measurable.comp
      ((hβ.pow_const 2).sub (measurable_const.sub ((ha j).pow_const 2)))).div (ha j)
  change Measurable (fun q : P=>observedColumn (a q) j (β q) i)
  by_cases h : i=j
  · simp only [observedColumn,scaledSpare,ite_eq_left h]
    change Measurable (((fun q : P=>spareGain (a q) j (β q))*(fun q : P=>a q i))/β)
    exact (hγ.mul (ha i)).div hβ
  · simp only [observedColumn,scaledSpare,ite_eq_right h]
    change Measurable ((fun q : P=>a q i)/β)
    exact (ha i).div hβ

private theorem raw_family_meas {m : ℕ}
    (k : ℝ→Joint X→ℝ) (hk : Measurable (Function.uncurry k))
    (B : P→Fin m→ℝ) (hB : ∀ i,Measurable (fun q=>B q i))
    (p : P→ℝ) (hp : Measurable p) :
    Measurable (fun z : P×State d m=>raw (k (p z.1)) (B z.1) z.2) := by
  let Y := State d m
  let R : P×Y→Joint X := fun z=>readL (B z.1) z.2
  have mR : Measurable R := V0808MixedT4NativeDensityBorelCore.read_meas
    (B ∘ Prod.fst) (fun i=>(hB i).comp measurable_fst) Prod.snd measurable_snd
  have mP : Measurable (fun z : P×Y=>k (p z.1) (R z)) :=
    hk.comp ((hp.comp measurable_fst).prodMk mR)
  have hGaussian : Continuous (pairDensity (E:=ArraySpace m d) (stdDensity (E:=X))) :=
    (pairDensity_contDiff stdDensity stdDensity_contDiff).continuous
  have mGaussian : Measurable (fun z : P×Y=>pairDensity stdDensity z.2) :=
    hGaussian.measurable.comp measurable_snd
  change Measurable ((fun z : P×Y=>pairDensity stdDensity z.2)*(fun z : P×Y=>k (p z.1) (R z)))
  exact mGaussian.mul mP

theorem mean_meas (D : Inputs d) (hξ : 0<D.ξ) (n : ℕ) : Measurable (mean D n) := by
  let k := likelihood D.C D.depth D.ξ D.hist D.step
  let B : P→Fin (n+1)→ℝ := fun q=>b (coeff n q.1) (max 10 q.2)
  have hk : Measurable (Function.uncurry k) :=
    (V0808CanonicalOldLikelihood.actual D.C.frame D.depth hξ D.hist D.step).1
  have hRaw : Measurable (Function.uncurry (selected D n)) :=
    raw_family_meas k hk B (column_meas n) (fun q=>max 10 q.2) (measurable_const.max measurable_snd)
  have hDiff (z : P) : Differentiable ℝ (Real.log ∘ selected D n z) := by
    obtain ⟨hK,hP,_⟩ := (V0808CanonicalOldLikelihood.actual D.C.frame D.depth hξ D.hist D.step).2
      (max 10 z.2) (le_max_left _ _)
    obtain ⟨hR,hR₀⟩ := raw_jets (k (max 10 z.2)) hK hP (B z)
    exact (hR.log (fun y=>(hR₀ y).ne')).differentiable (by norm_num)
  have hAlpha : Measurable (fun z : P=>alpha (coeff n z.1) (max 10 z.2)) := by
    unfold alpha
    exact (Real.continuous_sqrt.measurable.comp
      (((beta_meas.comp (measurable_const.max measurable_snd)).pow_const 2).sub
        (Finset.measurable_sum _ (fun i _=>(coeff_meas n i).pow_const 2)))).inv
  let : IsProbabilityMeasure (prior D.C) := (V0808OldPositionFisher.reference D.C).1
  exact V0808TimeParameterizedClockMean.mean_measurable _ _ _ hRaw hDiff _ hAlpha

theorem fixed_mean (D : Inputs d) {s t p : ℝ} (hs : sampleLength (1/16) D.g₁ D.g₂=s) :
    mean D D.count (t,(s,p))=V0808ClosedScheduledMean.mean
      D.C D.depth D.ξ D.hist D.step D.retainedColumn (t,p) := by
  have h := coefficients D hs
  unfold mean V0808TimeParameterizedClockMean.mean V0808ClosedScheduledMean.mean
  simp only [V0808TimeParameterizedClockMean.row,V0808TimeParameterizedClockMean.test,
    V0808ClosedClockJointProduct.mean,V0808ClosedClockJointProduct.row,V0808ClosedClockJointProduct.test,
    selected,h]

theorem fixed_derivative (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t s p : ℝ} (ht : t∈Ioo (0:ℝ) (1/2)) (hp : 10≤p) (hs : sampleLength (1/16) D.g₁ D.g₂=s)
    (e : ℝ→D.Ambient≃D.Ambient)
    (he : ∀t∈Icc (0:ℝ) (1/2),(∀y,e t y=slice D.C t y) ∧ ContDiff ℝ 3 (e t) ∧ ContDiff ℝ 3 (e t).symm) :
    HasDerivAt (fun r=>mean D D.count (r,(s,p)))
      (literal D.C D.depth D.ξ D.hist D.step D.H D.nw D.time D.g₁ D.g₂ D.paths D.reduction e (t,p)) t := by
  have h := (V0808ScheduledLiteralRate.actual D.C D.depth hξ D.hist D.step D.H D.nw D.time
    D.g₁ D.g₂ D.paths hpaths D.reduction (fun i=>(D.reduction_bounds i).1)
    (fun i=>(D.reduction_bounds i).2) e he).2 t ht p hp
  exact h.congr_of_eventuallyEq (Eventually.of_forall (fun r=>fixed_mean D (t:=r) (p:=p) hs))

private theorem domain_meas : MeasurableSet domain :=
  (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd.fst measurableSet_Ioo).inter (measurable_snd.snd measurableSet_Ici))

theorem derivative (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths) :
    ∀ z∈domain,HasDerivAt (fun t=>mean D D.count (t,z.2))
      (deriv (fun t=>mean D D.count (t,z.2)) z.1) z.1 := by
  rintro ⟨t,s,p⟩ ⟨ht,hs,hp⟩
  obtain ⟨g,hg⟩ := V0903QuantitativeLengthRealize.realize hs
  let D' : Inputs d := {D with g₁:=g,g₂:=0}
  have hCount : D'.count=D.count := by
    simp only [Inputs.count,VisitActualMixedGainTape.paddedRows_length,D']
  obtain ⟨e,he⟩ := V0808ClosedNativeChart.smooth (n:=D'.count) D.C
  have hD := fixed_derivative D' hξ hpaths ht hp hg e he
  have hMean (r : ℝ) : mean D' D'.count (r,(s,p))=mean D D.count (r,(s,p)) := by
    calc
      _ = mean D' D.count (r,(s,p)) := congrArg (fun j=>mean D' j (r,(s,p))) hCount
      _ = _ := rfl
  rw [show (fun r=>mean D' D'.count (r,(s,p)))=(fun r=>mean D D.count (r,(s,p))) from funext hMean] at hD
  simpa only [hD.deriv] using hD

theorem measurable_rate (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths) :
    Measurable (rate D D.count) :=
  V0808MeasuredClockDerivative.actual _ _ (mean_meas D hξ D.count) domain domain_meas (derivative D hξ hpaths)

theorem on_original (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t s p : ℝ} (ht : t∈Ioo (0:ℝ) (1/2)) (hp : 10≤p)
    (hs : s∈Ioo lo hi) (hg : sampleLength (1/16) D.g₁ D.g₂=s)
    (e : ℝ→D.Ambient≃D.Ambient)
    (he : ∀t∈Icc (0:ℝ) (1/2),(∀y,e t y=slice D.C t y) ∧ ContDiff ℝ 3 (e t) ∧ ContDiff ℝ 3 (e t).symm) :
    rate D D.count (t,(s,p))=
      literal D.C D.depth D.ξ D.hist D.step D.H D.nw D.time D.g₁ D.g₂ D.paths D.reduction e (t,p) := by
  rw [rate,indicator_of_mem (show (t,(s,p))∈domain from ⟨ht,hs,hp⟩)]
  exact (fixed_derivative D hξ hpaths ht hp hg e he).deriv

end
end ColdStartV13.V0808TimeSampledLiteralRate

#assert_standard_axioms ColdStartV13.V0808TimeSampledLiteralRate.mean_meas
#assert_standard_axioms ColdStartV13.V0808TimeSampledLiteralRate.fixed_derivative
#assert_standard_axioms ColdStartV13.V0808TimeSampledLiteralRate.measurable_rate
#assert_standard_axioms ColdStartV13.V0808TimeSampledLiteralRate.on_original
