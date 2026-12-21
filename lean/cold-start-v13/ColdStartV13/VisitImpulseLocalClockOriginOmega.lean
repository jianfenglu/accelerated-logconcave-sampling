import ColdStartV13.VisitImpulseLocalClockOriginPair
import ColdStartV13.VisitImpulseLocalOriginScale
import ColdStartV13.VisitMixedBracketTail
/-! Manuscript Ω price for the opening term of the local clock equation,
on the actual joint history, precision bracket, and survival measures. -/
namespace ColdStartV13.VisitImpulseLocalClockOriginOmega
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientPhysicalDyadic
open ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientActiveBudget
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitImpulseLocalClockOriginDefect ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitCoefficientOmegaResidual ColdStartV13.VisitCoefficientPrecisionCeiling
open ColdStartV13.VisitTerminalPhaseBudget ColdStartV13.ClockSurvivalTablePrice
open ColdStartV13.VisitLengthDensity ColdStartV13.VisitPrecisionAverage ColdStartV13.OuterTableColumns
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "X"=>V (Fin d)

def opening (C:Data d) (Λ:Measure (X×X)) [IsProbabilityMeasure Λ]
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) (s:ℝ) (x:X) (p:ℝ):ℝ≥0∞:=
    let l:=List.ofFn a.2
    let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j:=nodeSlot C i a
    let β:=gain p
    let e:=full β (localRetained ζ j s 1)
    let μ:=Λ.condKernel x
    let law:=(sourceRetainedJoint μ (axis β e) β).fst
    let xₐ:=center C.frame x i.val l
    let g:=s*reduced C.p C.H ζ j
    let D:=fun y=>defect C hr.1 hr.2 (xₐ y) (readBlock (noise j).castSucc y)
    let Z:=fun y=>g • z μ β (normalizedRead β e y)
    ∫⁻ y,ENNReal.ofReal |inner ℝ (Z y) (D y)| ∂law

theorem averaged :
    ∃Amin:ℕ,∀{d:ℕ} (C:Data d) (_hA:Amin≤C.A) (step:ℕ)
    (Λ:Measure (V (Fin d)×V (Fin d))) [IsProbabilityMeasure Λ]
    (ν:Measure (V (Fin d))) [IsProbabilityMeasure ν]
    (_hKL:klDiv Λ (ν.prod (stdGaussian (V (Fin d))))≠⊤)
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H),
    let T:=C.maximum step Λ+ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*ClockScheduledHstarPrice.Data.excess Λ ν+
      ENNReal.ofReal ((base C)⁻¹^2)
    avg C step Λ (opening C Λ i a ζ)≤
      (2+ENNReal.ofReal (3*cap C))*ENNReal.ofReal C.a*T:=by
  obtain ⟨Amin,HA⟩:=VisitImpulseLocalClockOriginPair.pair_fibre 12
  refine ⟨Amin,?_⟩
  intro d C hA step Λ _ ν _ hKL i a ζ T
  let δ:ℝ:=(base C)⁻¹^12
  let D:ℝ≥0∞:=ENNReal.ofReal (δ*(3*cap C))
  let K:=ClockScheduledHstarPrice.Data.excess Λ ν
  let R:=2*ENNReal.ofReal δ+D*K
  have hδ:0≤δ:=by unfold δ base; positivity
  let : IsProbabilityMeasure (OuterTableColumns.bracketMeasure (C.L:ℝ)) :=
    VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  have hs₀ : ∀ᵐ s ∂ClockSurvivalTablePrice.survivalMeasure d step,s∈Icc (0:ℝ) (1/16) := by
    have hs₁ : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) hi),s∈Icc (0:ℝ) (1/16) :=
      (ae_restrict_mem measurableSet_Ioo).mono (fun _ h=>⟨h.1.le,h.2.le⟩)
    exact (withDensity_absolutelyContinuous _ _).ae_le hs₁
  have hAver:avg C step Λ (opening C Λ i a ζ)≤R:=by
    unfold avg
    apply le_trans _ (show (∫⁻s,R ∂ClockSurvivalTablePrice.survivalMeasure d step)≤R by
      rw [lintegral_const]
      exact (mul_le_mul_right (survivalMeasure_mass_le_one d step) _).trans_eq (mul_one _))
    apply lintegral_mono_ae
    filter_upwards [hs₀] with s hs
    simpa only [R,K,ClockScheduledHstarPrice.Data.excess,lintegral_const,measure_univ,mul_one] using
      VisitTerminalPhaseBudget.phase Λ ν hKL
        (fun x=>∫⁻p,opening C Λ i a ζ s x (max 10 p) ∂OuterTableColumns.bracketMeasure C.L)
        (fun _=>ENNReal.ofReal δ) D
        (ae_of_all _ fun x hx=>by
          let A:=ENNReal.ofReal δ+D*klDiv (Λ.condKernel x) (stdGaussian (V (Fin d)))
          refine (lintegral_mono_ae (g:=fun _=>A) ?_).trans ?_
          · filter_upwards [VisitCoefficientOmegaResidual.supportP C] with p hp
            rw [max_eq_right hp.1.le]
            have HH:=HA C hA (Λ.condKernel x) hx x i a ζ hs hp.1.le
            change opening C Λ i a ζ s x p≤_ at HH
            have hpmax:p≤endPoint C.L+6:=by linarith only [hp.2]
            have hcap:p≤cap C:=by linarith only [ceiling C hpmax]
            have hSc:δ*(3*p)≤δ*(3*cap C):=mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hcap (by norm_num)) hδ
            exact HH.trans (add_le_add le_rfl (mul_le_mul_left (ENNReal.ofReal_le_ofReal hSc) _))
          · simp only [lintegral_const,measure_univ,mul_one]
            unfold A
            apply add_le_add _ le_rfl
            exact (one_mul (ENNReal.ofReal δ)).symm.trans_le (mul_le_mul_left (show (1:ℝ≥0∞)≤2 by norm_num) _))
  apply hAver.trans
  obtain ⟨h₀,h₁⟩:=VisitImpulseLocalOriginScale.pair_coeff C
  have ha:C.a≥0:=C.pars.1.le
  have hT₀:ENNReal.ofReal ((base C)⁻¹^2)≤T:=by
    change _≤_+_
    let k:=ENNReal.ofReal ((base C)⁻¹^2)
    have hz:0+k≤T:=add_le_add zero_le le_rfl
    simpa only [zero_add] using hz
  have hTK:ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*K≤T:=by
    let χ:=ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*K
    change χ≤(C.maximum step Λ+χ)+ENNReal.ofReal ((base C)⁻¹^2)
    calc χ=(0+χ)+0:=by simp
         _≤_:=add_le_add (add_le_add zero_le le_rfl) zero_le
  calc
    _≤2*(ENNReal.ofReal C.a*ENNReal.ofReal ((base C)⁻¹^2))+
        ENNReal.ofReal (3*cap C)*(ENNReal.ofReal C.a*(ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*K)):=by
      apply add_le_add
      · apply mul_le_mul_right
        rw [←ENNReal.ofReal_mul ha]
        exact ENNReal.ofReal_le_ofReal h₀
      · have hc:0≤3*cap C:=by
          have hq:0<C.q:=C.frame.q_pos
          unfold cap
          positivity
        unfold D
        rw [mul_comm δ (3*cap C),ENNReal.ofReal_mul hc,mul_assoc]
        apply mul_le_mul_right
        rw [←mul_assoc,←ENNReal.ofReal_mul ha]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h₁) _
    _≤(2+ENNReal.ofReal (3*cap C))*ENNReal.ofReal C.a*T:=by
      rw [add_mul,add_mul,mul_assoc (2:ℝ≥0∞),mul_assoc (ENNReal.ofReal (3*cap C))]
      exact add_le_add (mul_le_mul_right (mul_le_mul_right hT₀ _) _)
        (mul_le_mul_right (mul_le_mul_right hTK _) _)
end
end ColdStartV13.VisitImpulseLocalClockOriginOmega
#print axioms ColdStartV13.VisitImpulseLocalClockOriginOmega.averaged

