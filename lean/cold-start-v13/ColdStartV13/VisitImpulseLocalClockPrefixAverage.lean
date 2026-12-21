import ColdStartV13.VisitImpulseLocalClockFixedPrice
import ColdStartV13.VisitImpulseLocalClockFibreFubini
import ColdStartV13.VisitImpulseLocalSignedClockQuadrature

/-! The positive original Clenshaw--Curtis average of the absolute value
of each already signed time prefix. The signed expectation is taken on
the original full conditional tape before taking its absolute value. -/
namespace ColdStartV13.VisitImpulseLocalClockPrefixAverage
open Set Finset MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.Quadrature ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.VisitCoefficientOmegaResidual ColdStartV13.VisitTerminalCharts
open ColdStartV13.VisitImpulseLocalClockNativeParameters
open ColdStartV13.VisitImpulseLocalClockOmegaJoint ColdStartV13.VisitImpulseLocalClockFixedPrice
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "H"=>(ℝ×E)×ℝ

def prefixCost (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ]
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) (s:ℝ) (x:E) (p:ℝ):ℝ≥0∞ :=
  ∑j:Clock C.p,ENNReal.ofReal (clenshawCurtis (gridN C.p) j)*
    ENNReal.ofReal |∫t in Ioc (0:ℝ) (node ((2^C.p)^2) j),signed C Λ i a ζ (clip (1/16) s) x p t|

theorem meas (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ]
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H):
    Measurable (fun h:H=>prefixCost C Λ i a ζ h.1.1 h.1.2 (max 10 h.2)) :=by
  let F:H×ℝ→ℝ:=fun q=>signed C Λ i a ζ (clip (1/16) q.1.1.1) q.1.1.2 (max 10 q.1.2) q.2
  have hF:Measurable F:=(joint_meas C Λ i a ζ).1
  unfold prefixCost
  apply Finset.measurable_sum _
  intro j _
  let τ:=volume.restrict (Ioc (0:ℝ) (node ((2^C.p)^2) j))
  have hJ:Measurable (fun h:H=>∫t,F (h,t) ∂τ):=
    hF.stronglyMeasurable.integral_prod_right'.measurable
  exact measurable_const.mul ((continuous_abs.measurable.comp hJ).ennreal_ofReal)

theorem actual : ∃Amin:ℕ,∀{d:ℕ} (C:Data d) (_hA:Amin≤C.A)
    (Λ:Measure (V (Fin d)×V (Fin d))) [IsProbabilityMeasure Λ] (ν:Measure (V (Fin d))) [IsProbabilityMeasure ν]
    (_hKL:klDiv Λ (ν.prod (stdGaussian (V (Fin d))))≠⊤) (step:ℕ) (Ipos:ℝ≥0∞)
    {t₀:ℝ} (_ht₀:t₀∈Icc (0:ℝ) (1/2))
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H),
    avg C step Λ (prefixCost C Λ i a ζ)≤fixedBudget C step Λ ν Ipos :=by
  obtain ⟨Amin,HA⟩:=VisitImpulseLocalClockFixedPrice.actual
  refine ⟨Amin,?_⟩
  intro d C hA Λ _ ν _ hKL step Ipos t₀ ht₀ i a ζ
  let ρ:=Ω C step Λ
  let : IsFiniteMeasure ρ:=VisitImpulseLocalClockOmegaJoint.finite C step Λ
  let F:((ℝ×V (Fin d))×ℝ)→ℝ→ℝ:=fun h t=>signed C Λ i a ζ (clip (1/16) h.1.1) h.1.2 (max 10 h.2) t
  have hF:Measurable (fun q:(((ℝ×V (Fin d))×ℝ)×ℝ)=>F q.1 q.2):=(joint_meas C Λ i a ζ).1
  have hI:∀ᵐh ∂ρ,IntegrableOn (F h) (Ioc (0:ℝ) 1):=by
    filter_upwards [support C step Λ ν hKL] with h hz
    have hs:=clip_mem (show (0:ℝ)≤1/16 by norm_num) h.1.1
    exact (VisitImpulseLocalClockFibreFubini.actual C Λ h.1.2 hz.2 i a ζ hs (le_max_left 10 h.2) 1 le_rfl).2.1
  rw [←VisitImpulseLocalClockOmegaJoint.value C step Λ _ (meas C Λ i a ζ)]
  refine (VisitImpulseLocalSignedClockQuadrature.integrated ρ C.p C.p1 F hF hI).trans ?_
  calc
    _≤∫⁻t in Ioc (0:ℝ) 1,fixedBudget C step Λ ν Ipos:=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact HA C hA Λ ν hKL step Ipos ht₀ ⟨ht.1.le,ht.2⟩ i a ζ
    _=_:=by
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc]
      norm_num

end
end ColdStartV13.VisitImpulseLocalClockPrefixAverage
#print axioms ColdStartV13.VisitImpulseLocalClockPrefixAverage.meas
#print axioms ColdStartV13.VisitImpulseLocalClockPrefixAverage.actual
