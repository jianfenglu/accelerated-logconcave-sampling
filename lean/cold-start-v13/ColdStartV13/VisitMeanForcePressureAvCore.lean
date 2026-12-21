import ColdStartV13.VisitMeanForcePressurePolynomial
import ColdStartV13.VisitMeanForcePressureActionOuter
import ColdStartV13.VisitMeanForcePhysicalFrontier
import ColdStartV13.VisitActualCurvePositive

/-! The exact physical frontier average of a precision-independent
pressure. Only the deterministic finite family of clocks is selected;
the measured speed bills, not the pointwise couplings, are integrated. -/
namespace ColdStartV13.VisitMeanForcePressureAvCore
open Set Finset MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitLengthDensity
open ColdStartV13.OuterTableColumns ColdStartV13.VisitMeanForceSurvivalBudget
open ColdStartV13.VisitMeanForcePhysicalImpulse
open ColdStartV13.VisitMeanForcePressureActionBill (bill)
open ColdStartV13.VisitMeanForcePressureActionOuter (bill_measurable)
open ColdStartV13.VisitMeanForcePressurePolynomial
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

private theorem affine {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    [IsProbabilityMeasure μ] (q : Y→ℝ≥0∞) (hq : Measurable q) (B : ℝ≥0∞) :
    (∫⁻y,2*q y+8*B ∂μ)=2*(∫⁻y,q y ∂μ)+8*B := by
  have hq₂ : Measurable (fun y : Y=>(2:ℝ≥0∞)*q y) := measurable_const.mul hq
  calc
    _ = (∫⁻y,2*q y ∂μ)+(∫⁻_ : Y,8*B ∂μ) := lintegral_add_left hq₂ (fun _=>8*B)
    _ = _ := by rw [lintegral_const_mul _ hq,lintegral_const,measure_univ,mul_one]

theorem actual (C : Data d) (step : ℕ) (ζ : Reduction C.p C.H)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) (ξ : ℝ)
    (u : Index C.p (C.H-1)→C.ClockChoice) (P : ℝ→X→ℝ≥0∞)
    (hP : ∀ {S : ℝ},S∈Set.Icc (0:ℝ) (1/16) → ∀ (x : X) {p : ℝ},10≤p →
      P S x≤∑i : Index C.p (C.H-1),ENNReal.ofReal (weight i)*
        (2*bill C (u i) ζ Λ ξ (S,x,p)+8*staticPrice C)) :
    (∫⁻S,∫⁻x,P S x ∂Λ.fst ∂law d step) ≤
      qPolynomial C.q⁻¹*(ENNReal.ofReal (ξ^2)*Data.excess Λ ν+
        ENNReal.ofReal C.a*pressureT C step Λ ν Ipos) := by
  classical
  let I := Index C.p (C.H-1)
  let Γ := bracketMeasure (C.L:ℝ)
  let Φ := phase C Λ
  let L := law d step
  let w := fun i : I=>ENNReal.ofReal (weight i)
  let b := fun i : I=>bill C (u i) ζ Λ ξ
  let f := fun i : I=>fun z : ℝ×(X×ℝ)=>w i*(2*b i z+8*staticPrice C)
  let A := omegaPrice C step Λ ν Ipos ξ
  let : IsProbabilityMeasure Γ :=
    VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  let : IsProbabilityMeasure Φ := inferInstanceAs (IsProbabilityMeasure (Λ.fst.prod Γ))
  have hw : ∑i : I,w i=1 := by
    unfold w
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i : I=>fun _=>VisitMeanForcePhysicalFrontier.weight_nonneg i)]
    exact (congrArg ENNReal.ofReal (VisitMeanForcePhysicalFrontier.mass (n:=C.H-1) C.p1)).trans ENNReal.ofReal_one
  have hb (i : I) : Measurable (b i) := bill_measurable C (u i) ζ Λ ξ
  have hf (i : I) : Measurable (f i) :=
    measurable_const.mul ((measurable_const.mul (hb i)).add measurable_const)
  have hB (i : I) : (∫⁻S,∫⁻z,b i (S,z) ∂Φ ∂L)≤A :=
    VisitMeanForcePaidGainEnvelope.actual C step (u i) ζ Λ ν hKL Ipos ξ
  have hPrec : ∀ᵐ z ∂Φ,10≤z.2 := by
    have h : ∀ᵐ p ∂Γ,10≤p := (VisitActualCurvePositive.bracket_support (C.L:ℝ)).mono
      (fun _ hp=>hp.1.le)
    have hMap : Φ.map (Prod.snd : X×ℝ→ℝ)=Γ := measurePreserving_snd.map_eq
    rw [←hMap] at h
    exact ae_of_ae_map measurable_snd.aemeasurable h
  have hLocal {S : ℝ} (hS : S∈Set.Icc (0:ℝ) (1/16)) :
      (∫⁻x,P S x ∂Λ.fst)≤∫⁻z,∑ i : I,f i (S,z) ∂Φ := by
    have hMap : Φ.map (Prod.fst : X×ℝ→X)=Λ.fst := measurePreserving_fst.map_eq
    calc
      _ = ∫⁻x,P S x ∂(Φ.map Prod.fst) := by rw [hMap]
      _ ≤ ∫⁻z,P S z.1 ∂Φ := lintegral_map_le (P S) measurable_fst.aemeasurable
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [hPrec] with z hz
        exact hP hS z.1 hz
  have hF (i : I) : (∫⁻S,∫⁻z,f i (S,z) ∂Φ ∂L)≤w i*(2*A+8*staticPrice C) := by
    have hm : Measurable (fun S : ℝ=>∫⁻z,b i (S,z) ∂Φ) := (hb i).lintegral_prod_right'
    have hInside (S : ℝ) :
        (∫⁻z,f i (S,z) ∂Φ)=w i*(2*(∫⁻z,b i (S,z) ∂Φ)+8*staticPrice C) := by
      change (∫⁻z,w i*(2*b i (S,z)+8*staticPrice C) ∂Φ)=_
      have hmS : Measurable (fun z : X×ℝ=>b i (S,z)) :=
        (hb i).comp (measurable_const.prodMk measurable_id)
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact congrArg (fun R : ℝ≥0∞=>w i*R) (affine Φ _ hmS (staticPrice C))
    simp_rw [hInside]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [affine L _ hm (staticPrice C)]
    exact mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (hB i)) le_rfl)
  calc
    _ ≤ ∫⁻S,∫⁻z,∑ i : I,f i (S,z) ∂Φ ∂L := by
      apply lintegral_mono_ae
      filter_upwards [VisitInitialLengthAvPrimitive.length_support d step] with S hS
      exact hLocal hS
    _ = ∑i : I,∫⁻S,∫⁻z,f i (S,z) ∂Φ ∂L := by
      have hS (S : ℝ) : (∫⁻z,∑i : I,f i (S,z) ∂Φ)=∑i : I,∫⁻z,f i (S,z) ∂Φ :=
        lintegral_finsetSum _ (fun i _=>(hf i).comp (measurable_const.prodMk measurable_id))
      simp_rw [hS]
      exact lintegral_finsetSum _ (fun i _=>(hf i).lintegral_prod_right')
    _ ≤ ∑i : I,w i*(2*A+8*staticPrice C) := Finset.sum_le_sum (fun i _=>hF i)
    _ = 2*A+8*staticPrice C := by rw [←Finset.sum_mul,hw,one_mul]
    _ ≤ _ := VisitMeanForcePressurePolynomial.actual C step Λ ν Ipos ξ

#print axioms actual
end
end ColdStartV13.VisitMeanForcePressureAvCore
