import ColdStartV13.VisitMeanForceZeroGainRootPrice
import ColdStartV13.VisitMeanForceZeroGainLocalPrice
import ColdStartV13.VisitMeanForceZeroGainFittedStep
import ColdStartV13.VisitMeanForceZeroGainIdealStep
import ColdStartV13.TransportFromLSI

namespace ColdStartV13.VisitMeanForceZeroGainNativePrices
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitShift ColdStartV13.HeatTail
open ColdStartV13.VisitCoefficientPhysicalDyadic ColdStartV13.TransportFromLSI
open ColdStartV13.VisitMeanForceZeroGainFittedStep (localChild)
open scoped ENNReal ProbabilityTheory
noncomputable section
variable {d : ℕ}

private theorem primal_from_plan {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (π : Measure (E×E)) :
    primalHalfW2Sq π.fst π.snd≤∫⁻ z,ENNReal.ofReal (‖z.1-z.2‖^2) ∂π := by
  refine (iInf_le _ ⟨π,rfl,rfl⟩).trans ?_
  apply lintegral_mono
  intro z
  exact ENNReal.ofReal_le_ofReal (div_le_self (sq_nonneg _) (by norm_num))

/-- Exact native positive Fejér root fitted-law transport cost. -/
theorem root (C : Data d) (i : Root C.p) (a : Prefix C.p C.H) (target : ℕ)
    (hHuge : 6602≤C.A) (hPow : 2*(2*target+3)+1≤C.A) (x : V (Fin d)) :
    let E := V (Fin d)
    let r := rootRadius C.p i.val
    let ρ := gibbs (scaledPotential C.U C.a)
    primalHalfW2Sq ((stdGaussian E).map (fun z=>C.frame.rootSolve x z i.val))
      (HeatEquation.posterior (heatLaw ρ (r^2)) (1-r^2) x)≤
      ENNReal.ofReal (((base C)⁻¹^target)^2) := by
  intro E r ρ
  let t := VisitGaussianInitialScalarReduction.time C.p i.val
  have hmin : 0<(1:ℝ)/(2*((2^C.p:ℝ)^2)^2) := by positivity
  have ht : 0<t := hmin.trans_le (root_time_floor C.p i.property)
  have ht₁ : t≤1/2 := by
    have h := (QuadratureError.node_mem_unitInterval ((2^C.p)^2) i.val).2
    change Quadrature.node ((2^C.p)^2) i.val/2≤1/2
    linarith
  have hr : 1-r^2=t^2 := by
    change 1-(Real.sqrt (1-t^2))^2=t^2
    rw [Real.sq_sqrt (by nlinarith only [ht,ht₁,mul_nonneg ht.le (sub_nonneg.mpr ht₁)])]
    ring
  obtain ⟨π,h₀,h₁,hc⟩ := VisitMeanForceZeroGainRootPrice.actual C i a target hHuge hPow i.val ht x
  rw [hr,←h₀,←h₁]
  exact (primal_from_plan π).trans hc

/-- The two kernels in the exact physical zero-gain Markov recursion
have their genuine native same-entering-center price. -/
theorem step (target : ℕ) : ∃ Amin : ℕ,
    ∀ {d : ℕ} (C : Data d), Amin≤C.A →
      ∀ (i : Root C.p) (a : Prefix C.p C.H) (j : Clock C.p) (x : V (Fin d)),
      let l := List.ofFn a.2
      let r := radius C.q i.val l
      let ρ := gibbs (scaledPotential C.U C.a)
      letI : IsProbabilityMeasure ρ := gibbs_probability (scaled_integrable C.pars.1
        (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode))
      primalHalfW2Sq (VisitMeanForceZeroGainFittedStep.kernel C i.val j l x)
        (VisitMeanForceZeroGainIdealStep.kernel ρ r (C.q^2) x)≤
          ENNReal.ofReal (((base C)⁻¹^target)^2) := by
  obtain ⟨Amin,hA⟩ := VisitMeanForceZeroGainLocalPrice.actual target
  refine ⟨Amin,?_⟩
  intro d C hCA i a j x l r ρ
  let _ : IsProbabilityMeasure ρ := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode))
  have hlen : 2*l.length+2≤C.k := by
    change 2*(List.ofFn a.2).length+2≤C.k
    rw [List.length_ofFn]
    have h := a.1.isLt
    change a.1.val<C.k/2-1 at h
    omega
  obtain ⟨π,h₀,h₁,hc⟩ := hA C hCA i.val j l hlen x
  rw [VisitMeanForceZeroGainIdealStep.apply_kernel]
  change primalHalfW2Sq (((stdGaussian (V (Fin d))).prod (stdGaussian (V (Fin d)))).map
    (fun z=>localChild C i.val j l (x,z))) _≤_
  change π.fst=((stdGaussian (V (Fin d))).prod (stdGaussian (V (Fin d)))).map
    (fun z=>localChild C i.val j l (x,z)) at h₀
  rw [←h₁,←h₀]
  exact (primal_from_plan π).trans hc
end
end ColdStartV13.VisitMeanForceZeroGainNativePrices
#print axioms ColdStartV13.VisitMeanForceZeroGainNativePrices.root
#print axioms ColdStartV13.VisitMeanForceZeroGainNativePrices.step
