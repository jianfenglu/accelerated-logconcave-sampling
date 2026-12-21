import ColdStartV13.V0808InitialHeldScheduledFactors
import ColdStartV13.VisitMomentumSemigroup
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-! One and the same native retained positional law feeds both conditional
spare laws. Use the exact OU precision clock to map the original pushed
high sample plus a fresh Gaussian to the original pushed low sample. -/
namespace ColdStartV13.V0808MixedHeldScheduledOU
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory BigOperators
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.VisitNativeAncestralDensity (State rawLaw vol)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff paddedCoeff_mass)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced reduced_mass)
open ColdStartV13.VisitSparePhysical (basis)
open ColdStartV13.VisitFullArrayChart (replaceRow)
open ColdStartV13.VisitRootMomentumInverse (initialMomentumAt)
open ColdStartV13.VisitController (Edge)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808InitialUnitInputEnvelope (unitInput)
open ColdStartV13.V0808InitialHeldUnitRows (unitSpare)
open ColdStartV13.V0808InitialHeldFromUnitAndHigh (observe observe_apply)
open ColdStartV13.VisitParametricRetainedMap
open ColdStartV13.VisitMomentumRegression (physicalMomentumLaw absoluteGain
  physical_law_is_absolute_observation physicalNoiseVariance)
open ColdStartV13.VisitMomentumClock (clock_image_positive ouPrecisionClock)
open ColdStartV13.VisitMomentumSemigroup (physical_lower_law_matches_observedPair)
open ColdStartV13.OUGradientBudget (observedPair)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.RetainedWarmLikelihood (retainedLaw)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d

/-- Continuous positive versions of the same native chart density agree
pointwise, including at every retained (x,a) used by the common kernel. -/
theorem density_unique (f g : State d n→ℝ) (hf : Continuous f) (hg : Continuous g)
    (hP : ∀y,0≤f y) (hQ : ∀y,0≤g y) (h : densityLaw (vol d n) f=densityLaw (vol d n) g) :
    f=g := by
  let : (vol d n).IsAddHaarMeasure := by unfold vol;infer_instance
  have hE : (fun y=>ENNReal.ofReal (f y))=ᵐ[vol d n] (fun y=>ENNReal.ofReal (g y)) :=
    (withDensity_eq_iff_of_sigmaFinite hf.measurable.ennreal_ofReal.aemeasurable
      hg.measurable.ennreal_ofReal.aemeasurable).mp h
  have hA : f=ᵐ[vol d n] g := hE.mono (fun y hy=>by
    have hN := congrArg ENNReal.toReal hy
    simpa only [ENNReal.toReal_ofReal (hP y),ENNReal.toReal_ofReal (hQ y)] using hN)
  exact Measure.eq_of_ae_eq hA hf hg

theorem source_step (μ : Measure X) [IsProbabilityMeasure μ]
    {c p v : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (hp : 10≤p) (hpv : p≤v)
    (hs : 0≤ouPrecisionClock c v p) :
    ((retainedLaw μ (absoluteGain c v)).prod (stdGaussian X)).map
      (observedPair (ouPrecisionClock c v p))=retainedLaw μ (absoluteGain c p) := by
  have h (q : ℝ) : physicalMomentumLaw μ c q=retainedLaw μ (absoluteGain c q) :=
    physical_law_is_absolute_observation μ c q
  simpa only [h] using (physical_lower_law_matches_observedPair
    (I:=Fin d) μ hc₀ hc₁ hp hpv hs).symm

theorem kernel_step {T₀ : Type*} [MeasurableSpace T₀] (ν : Measure T₀) [IsProbabilityMeasure ν] (κ : Kernel T₀ X)
    [IsMarkovKernel κ] {c p v : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128)
    (hp : 10≤p) (hpv : p≤v) (hs : 0≤ouPrecisionClock c v p) :
    let s := ouPrecisionClock c v p
    let G := stdGaussian X
    let F := fun z : (T₀×X)×X=>(z.1.1,observedPair s (z.1.2,z.2))
    (((ν ⊗ₘ observe κ (absoluteGain c v)).prod G).map F)=
      ν ⊗ₘ observe κ (absoluteGain c p) := by
  intro s G F
  let Kv := observe κ (absoluteGain c v)
  let Kp := observe κ (absoluteGain c p)
  let J := Kv.prod (Kernel.const T₀ G)
  let T := fun z : T₀×(X×X)=>observedPair s z.2
  have hT : Measurable T := by unfold T observedPair; fun_prop
  have hF := noisy_retainingMap_law ν Kv G hT
  change (((ν ⊗ₘ Kv).prod G).map F)=ν ⊗ₘ retainingMap J T at hF
  rw [hF]
  have hK : retainingMap J T=Kp := by
    ext q W _
    have h : retainingMap J T q=Kp q := by
      rw [retainingMap_apply J hT,show J q=(Kv q).prod G by
        simp only [J,Kernel.prod_apply,Kernel.const_apply]]
      change ((Kv q).prod G).map (observedPair s)=Kp q
      rw [show Kv q=retainedLaw (κ q) (absoluteGain c v) from observe_apply κ _ q,
        show Kp q=retainedLaw (κ q) (absoluteGain c p) from observe_apply κ _ q]
      exact source_step (κ q) hc₀ hc₁ hp hpv hs
    exact congrArg (fun μ : Measure X=>μ W) h
  rw [hK]

/-- Exact original scheduled padded law. The unchanged pair is the
physical position together with the original erased array, not a
sample drawn from a substitute positional measure. -/
theorem actual (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (hist : ℕ→ℝ×ℝ) (step H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge C.p)) (hpaths : Function.Injective paths)
    {t p v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p) (hpv : p<v) :
    let n := (paddedRows C.p H nw g₁ g₂).length
    ∀ ζ : Fin n→ℝ, (∀i,0≤ζ i) → (∀i,ζ i≤1) →
    let M := State d (n+1)
    let j := Fin.last n
    let R := lift (d:=d) (basis (0 : Fin (n+1)))
    let η := reduced (paddedCoeff C.p H nw g₁ g₂) ζ
    let c := ∑k,(η k)^2
    ∀ E : M≃M, (∀y,E y=replaceRow R (fun x z=>initialMomentumAt C.frame C.p1 ((2*t,x),z)) y) →
    let Γ := fun q=>(rawLaw C.frame depth ξ hist step H nw time g₁ g₂ paths ζ q).map E
    let Γ₁ := (unitInput C.frame depth ξ hist step H nw time g₁ g₂ paths ζ).map E
    let s := ouPrecisionClock c v p
    let ν := (Γ₁.map (split j)).fst
    let F := fun z : (M×X)×X=>(z.1.1,observedPair s (z.1.2,z.2))
    0<s ∧ IsProbabilityMeasure ν ∧
      (∃ f₁ : M→ℝ, ContDiff ℝ 2 f₁ ∧ (∀y,0<f₁ y) ∧ Γ₁=densityLaw (vol d (n+1)) f₁ ∧
        let κ₁ := unitSpare j f₁
        IsMarkovKernel κ₁ ∧
          (Γ₁.map (split j)=ν ⊗ₘ κ₁) ∧
          ((Γ p).map (split j)=ν ⊗ₘ observe κ₁ (absoluteGain c p)) ∧
          ((Γ v).map (split j)=ν ⊗ₘ observe κ₁ (absoluteGain c v))) ∧
      ((((Γ v).map (split j)).prod (stdGaussian X)).map F=(Γ p).map (split j)) := by
  intro n ζ hζ₀ hζ₁ M j R η c E he Γ Γ₁ s ν F
  obtain ⟨lo⟩ := V0808InitialHeldScheduledUpper.native_factor C depth hξ hist step H nw time
    g₁ g₂ paths hpaths ht hp ζ hζ₀ hζ₁ E he
  obtain ⟨hi⟩ := V0808InitialHeldScheduledUpper.native_factor C depth hξ hist step H nw time
    g₁ g₂ paths hpaths ht (hp.trans hpv.le) ζ hζ₀ hζ₁ E he
  have hEq : lo.unitDensity=hi.unitDensity :=
    density_unique lo.unitDensity hi.unitDensity lo.unitSmooth.continuous hi.unitSmooth.continuous
      (fun y=>(lo.unitPos y).le) (fun y=>(hi.unitPos y).le) (lo.unitLaw.symm.trans hi.unitLaw)
  let κ₁ := unitSpare j lo.unitDensity
  have hν : IsProbabilityMeasure ν := lo.retainedProb
  have hK : IsMarkovKernel κ₁ := lo.unitSpareMarkov
  let : IsProbabilityMeasure ν := hν
  let : IsMarkovKernel κ₁ := hK
  have hLo : (Γ p).map (split j)=ν ⊗ₘ observe κ₁ (absoluteGain c p) := lo.fullSplit
  have hHi : (Γ v).map (split j)=ν ⊗ₘ observe κ₁ (absoluteGain c v) := by
    rw [show κ₁=unitSpare j hi.unitDensity from congrArg (unitSpare j) hEq]
    exact hi.fullSplit
  have hMin : 0≤c := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hMax : c≤1/128 :=
    (reduced_mass _ ζ hζ₀ hζ₁).trans (paddedCoeff_mass C.p H nw C.p1 g₁ g₂)
  have hs : 0<s := clock_image_positive hMin hMax hp le_rfl hpv
    ⟨p,⟨le_rfl,le_rfl⟩,rfl⟩
  refine ⟨hs,hν,⟨lo.unitDensity,lo.unitSmooth,lo.unitPos,lo.unitLaw,hK,lo.unitSplit,hLo,hHi⟩,?_⟩
  rw [hHi,hLo]
  exact kernel_step ν κ₁ hMin hMax hp hpv.le hs.le

end
end ColdStartV13.V0808MixedHeldScheduledOU
#assert_standard_axioms ColdStartV13.V0808MixedHeldScheduledOU.density_unique
#print axioms ColdStartV13.V0808MixedHeldScheduledOU.density_unique
#assert_standard_axioms ColdStartV13.V0808MixedHeldScheduledOU.kernel_step
#print axioms ColdStartV13.V0808MixedHeldScheduledOU.kernel_step
#assert_standard_axioms ColdStartV13.V0808MixedHeldScheduledOU.actual
#print axioms ColdStartV13.V0808MixedHeldScheduledOU.actual
