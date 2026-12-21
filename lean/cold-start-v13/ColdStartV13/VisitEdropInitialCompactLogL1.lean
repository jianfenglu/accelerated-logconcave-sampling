import ColdStartV13.VisitEdropInitialCompactLogMean

namespace ColdStartV13.VisitEdropInitialCompactLogMean
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitEdropInitialCompactLog ColdStartV13.VisitEdropInitialCompactPhase
open ColdStartV13.ExponentialSquareMoment ColdStartV13.ComparisonMomentStep
open ColdStartV13.VisitImpulseClockTame ColdStartV13.RelativeDeBruijn
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

theorem source_moment {p : ℕ} (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (hΛ : HasMoment Λ) :
    HasMoment (source (p:=p) (h:=h) Λ) := by
  let τ := Λ.map (Prod.swap : X×X→X×X)
  let : IsProbabilityMeasure τ :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  have hτ : HasMoment τ := map_of_linear_growth measurable_swap hΛ (C:=1) (by
    intro x
    change max ‖x.2‖ ‖x.1‖ ≤ (1:ℝ)*(1+max ‖x.1‖ ‖x.2‖)
    rw [max_comm ‖x.2‖ ‖x.1‖,one_mul]
    linarith)
  exact prod_hasMoment hτ (prod_hasMoment std_hasMoment std_hasMoment)

/-- Outer L¹ follows on the literal compact phase/Gaussian bank from
the original phase moments and uniform growth on physical support. -/
theorem integrable {A : Type*} [MeasurableSpace A] (ρ : Measure A) [IsFiniteMeasure ρ]
    (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (hΛ : HasMoment Λ)
    (s w : A→ℝ) (hs : Measurable s) (hw : Measurable w)
    (hsI : ∀a,s a∈Icc (0:ℝ) (1/16)) (hwI : ∀a,10≤w a) :
    Integrable (fun a=>mean (h:=h) C Λ (s a) (w a)) ρ := by
  let Ω := (X×X)×(X×ArraySpace (Total C.p (h+1)+1) d)
  let ν := source (p:=C.p) (h:=h) Λ
  let : IsProbabilityMeasure (Λ.map (Prod.swap : X×X→X×X)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure ν := by unfold ν source; infer_instance
  let R : A×Ω→X×X := fun z=>rootRead (p:=C.p) (h:=h) ((s z.1,w z.1),z.2)
  have hR : Measurable R := read_measurable.comp
    (((hs.prodMk hw).comp measurable_fst).prodMk measurable_snd)
  have hν : HasMoment ν := source_moment Λ hΛ
  let μ := (ρ.prod ν).map R
  let : IsFiniteMeasure μ := by unfold μ; infer_instance
  have hI : Integrable (fun z : A×Ω=>(1+‖R z‖)^2) (ρ.prod ν) := by
    have h₀ : Integrable (fun z : A×Ω=>16*(1+‖z.2‖)^2) (ρ.prod ν) :=
      ((quadraticMoment' hν).comp_snd ρ).const_mul (16:ℝ)
    have hM : Measurable (fun z : A×Ω=>(1+‖R z‖)^2) :=
      (measurable_const.add hR.norm).pow_const 2
    apply h₀.mono' hM.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have he : 1+‖R z‖≤4*(1+‖z.2‖) := by
      have h := read_norm (h:=h) C.p1 (hsI z.1) (hwI z.1) z.2
      change ‖R z‖≤4*‖z.2‖ at h
      linarith only [h]
    exact (pow_le_pow_left₀ (by positivity) he 2).trans_eq (by ring)
  have hI' : Integrable (fun x : X×X=>(1+‖x‖)^2) μ :=
    (integrable_map_measure (by fun_prop) hR.aemeasurable).2 hI
  have hL := (integrable_map_measure (row_measurable C).aestronglyMeasurable hR.aemeasurable).1
    (row_integrable C μ hI')
  exact hL.integral_prod_left

end
end ColdStartV13.VisitEdropInitialCompactLogMean
#print axioms ColdStartV13.VisitEdropInitialCompactLogMean.source_moment
#print axioms ColdStartV13.VisitEdropInitialCompactLogMean.integrable
