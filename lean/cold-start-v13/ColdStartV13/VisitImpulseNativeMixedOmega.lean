import ColdStartV13.VisitImpulseNativeMixedBill
import ColdStartV13.VisitCoefficientLocalOmega

namespace ColdStartV13.VisitImpulseNativeMixedOmega
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.VisitCoefficientLocalEndpoint ColdStartV13.VisitCoefficientLocalNativePrice
open ColdStartV13.VisitCoefficientTableSelection ColdStartV13.VisitCoefficientWeightedTable
open ColdStartV13.VisitCoefficientLocalPolynomial ColdStartV13.VisitCoefficientLocalOmega
open ColdStartV13.VisitCoefficientOmegaPrice ColdStartV13.VisitCoefficientOmegaResidual
open ColdStartV13.VisitCoefficientOrderedCharge ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.ClockSurvivalTablePrice ColdStartV13.VisitLengthDensity
open ColdStartV13.VisitPrecisionAverage ColdStartV13.VisitImpulseNativeMixedBill
open ColdStartV13.VisitTerminalCharts ColdStartV13.OuterTableColumns
open InformationTheory
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- Clock correction on the original same-law θ=1 tilted source.
Price both half-squares against one and the same Hessian table. The
remaining Gaussian-origin terms are the original lag and velocity
energies, not newly hypothesized numeric smallness. -/
theorem local_cross (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞)
    (ζ : Reduction C.p C.H) (i : Root C.p) (a : Prefix C.p C.H) :
    let E := fun f=>energy C u i a false f Λ ζ
    let G := fun s x p=>ENNReal.ofReal (1/2)*(E .lag 0 s x p+E .vel 0 s x p)
    avg C step Λ (fun s x p=>cross C u Λ x i a ζ s p)≤
      2*avg C step Λ G+(4*ENNReal.ofReal (VisitCoefficientLocalPolynomial.poly C*C.a))*bill C step Λ ν Ipos := by
  intro E G
  let j := nodeSlot C i a
  let P := ENNReal.ofReal (VisitCoefficientLocalPolynomial.poly C*C.a)
  let : SFinite (bracketMeasure (C.L:ℝ)) := by unfold bracketMeasure; infer_instance
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_right (local_charge_ordered C step ht u Λ ν hKL Ipos ζ j) (4*P)))
  apply affine _ _ _ _ _ _ (localCharge_meas C ht u Λ ζ j) (4*P)
  have hs₀ : ∀ᵐ s ∂ClockSurvivalTablePrice.survivalMeasure d step,s∈Ioc (0:ℝ) (1/16) := by
    have hh : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) hi),s∈Ioc (0:ℝ) (1/16) :=
      (ae_restrict_mem measurableSet_Ioo).mono (fun _ h=>⟨h.1,h.2.le⟩)
    exact (withDensity_absolutelyContinuous _ _).ae_le hh
  filter_upwards [hs₀] with s hs
  filter_upwards [fibre_finite Λ ν hKL] with x hx
  filter_upwards [supportP C] with p hp
  simp only [max_eq_right hp.1.le]
  let W := ∫⁻ θ in Ioo (0:ℝ) 1,billRows C t u (Λ.condKernel x) x
    (localChart ζ j θ) (clip (1/16) s) p
  have hE (f : VisitCoefficientLocalBarePoint.Field) :
      E f 1 s x p≤2*E f 0 s x p+(4*P)*W := by
    have hh := VisitCoefficientLocalEndpoint.actual C ht u Λ x hx i a false f ζ hs hp.1.le
    apply hh.trans
    apply add_le_add le_rfl
    dsimp only [W]
    rw [mul_assoc,restrict_Ioo_eq_restrict_Ioc,←lintegral_const_mul' P _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (lintegral_mono (fun θ=>mul_le_mul_left
      (VisitCoefficientLocalPolynomial.ceiling C (by linarith [hp.2]) ⟨hs.1.le,hs.2⟩ f) _)) _
  have hk : ENNReal.ofReal (1/2)*2=1 := by
    rw [←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by norm_num : 0≤(1/2:ℝ))]
    norm_num
  calc
    _ ≤ ENNReal.ofReal (1/2)*(E .lag 1 s x p+E .vel 1 s x p) := per_fibre C u Λ x i a ζ hs hp.1.le
    _ ≤ ENNReal.ofReal (1/2)*((2*E .lag 0 s x p+(4*P)*W)+(2*E .vel 0 s x p+(4*P)*W)) :=
      mul_le_mul_right (add_le_add (hE .lag) (hE .vel)) _
    _ = 2*G s x p+(4*P)*W := by
      change _=2*(ENNReal.ofReal (1/2)*(E .lag 0 s x p+E .vel 0 s x p))+(4*P)*W
      rw [show ENNReal.ofReal (1/2)*((2*E .lag 0 s x p+(4*P)*W)+(2*E .vel 0 s x p+(4*P)*W))=
        2*(ENNReal.ofReal (1/2)*(E .lag 0 s x p+E .vel 0 s x p))+(ENNReal.ofReal (1/2)*2)*((4*P)*W) by ring,hk,one_mul]

end
end ColdStartV13.VisitImpulseNativeMixedOmega
#print axioms ColdStartV13.VisitImpulseNativeMixedOmega.local_cross
