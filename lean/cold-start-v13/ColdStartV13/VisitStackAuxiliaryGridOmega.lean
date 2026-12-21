import ColdStartV13.VisitStackAuxiliaryRestrictedMaterial
import ColdStartV13.VisitStackAuxiliaryEndpoint
import ColdStartV13.VisitCoefficientLocalOmega

namespace ColdStartV13.VisitStackAuxiliaryGridOmega
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitGrid ColdStartV13.VisitProjectionWeights
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientBlockExtraction
open ColdStartV13.VisitCoefficientMaterialAdjoint ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientScheduledMaterial ColdStartV13.VisitCoefficientFinitePricing
open ColdStartV13.VisitCoefficientInitialEndpoint ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitStackAuxiliaryWeightedN
open ColdStartV13.VisitStackAuxiliaryBareGeometry ColdStartV13.VisitScheduledPhysicalScore
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.VisitCoefficientLocalBareBill ColdStartV13.VisitCoefficientLocalBareFrozenPrice
open ColdStartV13.VisitCoefficientLocalNativePrice ColdStartV13.VisitCoefficientLocalPolynomial
open ColdStartV13.VisitCoefficientQuietDirections ColdStartV13.VisitCoefficientLocalOmega
open ColdStartV13.VisitCoefficientOmegaResidual ColdStartV13.VisitCoefficientOmegaPrice
open ColdStartV13.VisitLengthDensity ColdStartV13.VisitCoefficientOrderedCharge
open ColdStartV13.VisitCoefficientLocalEndpoint ColdStartV13.VisitPrecisionAverage
open ColdStartV13.VisitTerminalCharts ColdStartV13.VisitCoefficientNativeTwoFields
open ColdStartV13.ClockSurvivalTablePrice ColdStartV13.VisitCoefficientWeightedTable
open ColdStartV13.OuterTableColumns
open ColdStartV13.VisitStackAuxiliaryBareGridPoint ColdStartV13.ComparisonTableTree
open scoped ContDiff ENNReal BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X

/-- The phasewise material estimate for actual normalized lag components.
The bare derivative and corrected inverse-divergence matrix both charge
the exact same conditional retained law; no independent fresh draw. -/
theorem material_price (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (u : C.ClockChoice) (x : X) (i : Root C.p) (a : Prefix C.p C.H)
    (ζ : Reduction C.p C.H) (τ : Icc (0:ℝ) 1) (μ : Measure X) [IsProbabilityMeasure μ]
    {s p : ℝ} (hs : s∈Ioc (0:ℝ) (1/16)) (hp : 10≤p)
    (k : Option (Cube C.p)) (v₀ : Times) :
    let j := nodeSlot C i a
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let Tm := pairTimes v₀ k
    let β := gain p
    let e := full β (localRetained ζ j s τ)
    let h := tangent β (localRetained ζ j s τ) (localDirection ζ j s)
    let T := chart C.frame r x i.val l j
    let P := localP (d:=d) j
    let F := physicalN none r (fittedRows C.frame hr.1 hr.2 0 (pairWeights C.p r C.q C.L Tm))
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    ∀ (θ : X→B≃ᵐB) (_ : ∀ α b,θ α b=b+correction C.frame hr.1 hr.2 Tm α b),
      let B₀ := Bsrc C x r (pairG₁ C.q k) (pairG₂ C.q C.L k) i.val l j θ
      Priced law (fun y=>∑ k,(material μ β e h B₀ T P F k y)^2)
        (mulC C s p .lag*billRows C t u μ x (atReduction ζ j τ) s p) := by
  intro j l r hr Tm β e h T P F law θ hθ B₀
  exact (VisitStackAuxiliaryRestrictedMaterial.material_price C ht u x i a ζ τ μ hs hp k v₀ θ hθ).mono
    (VisitStackAuxiliaryRestrictedMaterial.widen C t s p u x i a (atReduction ζ j τ) μ)

def energy (C : Data d) (i : Root C.p) (a : Prefix C.p C.H)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (k : Option (Cube C.p)) (v₀ : Times) (θ : X→B≃ᵐB)
    (τ s : ℝ) (x : X) (p : ℝ) :=
  let j := nodeSlot C i a
  let l := List.ofFn a.2
  let r := radius C.q i.val l
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let β := gain p
  let F := physicalN none r (fittedRows C.frame hr.1 hr.2 0 (pairWeights C.p r C.q C.L (pairTimes v₀ k)))
  energyAt (Λ.condKernel x) β (full β (localRetained ζ j s τ))
    (Bsrc C x r (pairG₁ C.q k) (pairG₂ C.q C.L k) i.val l j θ)
    (Nrow (chart C.frame r x i.val l j) (localP (d:=d) j) F)

theorem endpoint (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (x : X)
    (hKL : klDiv (Λ.condKernel x) (stdGaussian X)≠⊤) (i : Root C.p) (a : Prefix C.p C.H)
    (ζ : Reduction C.p C.H) {s p : ℝ} (hs : s∈Ioc (0:ℝ) (1/16)) (hp : 10≤p)
    (k : Option (Cube C.p)) (v₀ : Times) :
    let l := List.ofFn a.2
    let _r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    ∀ (θ : X→B≃ᵐB) (_ : ∀ α b,θ α b=b+correction C.frame hr.1 hr.2 (pairTimes v₀ k) α b),
    let E := energy C i a Λ ζ k v₀ θ
    let j := nodeSlot C i a
    E 1 s x p≤2*E 0 s x p+4*(∫⁻ τ in Ioc (0:ℝ) 1,
      mulC C s p .lag*billRows C t u (Λ.condKernel x) x (localChart ζ j τ) (clip (1/16) s) p) := by
  intro l r hr θ hθ E j
  let g := fun τ=>billRows C t u (Λ.condKernel x) x (localChart ζ j τ) (clip (1/16) s) p
  have hg : Measurable g := by
    have hh := local_meas C ht u Λ (fun _ : ℝ=>x) measurable_const ζ j (fun _=>s) id
      (fun _=>p) measurable_const measurable_id measurable_const
    simpa only [id_eq,max_eq_right hp] using hh
  apply VisitStackAuxiliaryEndpoint.actual C x hr.1 hr.2 (pair_disk C k) i.val l j (slot_at C i a) ζ
    (Λ.condKernel x) hKL hs hp (pairTimes v₀ k) θ hθ (fun τ=>mulC C s p .lag*g τ)
    (measurable_const.mul hg)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  let θ' : Icc (0:ℝ) 1 := ⟨τ,hτ.1.le,hτ.2⟩
  have he : localChart ζ j τ=atReduction ζ j θ' := by
    unfold localChart
    congr 1
    apply Subtype.ext
    exact clip_eq θ'.property
  simpa only [g,he,θ',clip_eq (show s∈Icc (0:ℝ) (1/16) from ⟨hs.1.le,hs.2⟩)] using
    material_price C ht u x i a ζ θ' (Λ.condKernel x) hs hp k v₀ θ hθ

/-- Original positive/precision bracket and survival Ω. The θ=0
anchor is left explicit rather than replaced with an unrelated law. -/
theorem actual (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H) (i : Root C.p) (a : Prefix C.p C.H)
    (k : Option (Cube C.p)) (v₀ : Times) :
    let l := List.ofFn a.2
    let _r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    ∀ (θ : X→B≃ᵐB) (_ : ∀ α b,θ α b=b+correction C.frame hr.1 hr.2 (pairTimes v₀ k) α b),
    let E := energy C i a Λ ζ k v₀ θ
    avg C step Λ (E 1) ≤2*avg C step Λ (E 0)+
      (4*ENNReal.ofReal (VisitCoefficientLocalPolynomial.poly C*C.a))*bill C step Λ ν Ipos := by
  intro l r hr θ hθ E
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
  have hh := endpoint C ht u Λ x hx i a ζ hs hp.1.le k v₀ θ hθ
  apply hh.trans
  apply add_le_add le_rfl
  rw [mul_assoc,restrict_Ioo_eq_restrict_Ioc,←lintegral_const_mul' P _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (lintegral_mono (fun τ=>mul_le_mul_left
    (VisitCoefficientLocalPolynomial.ceiling C (by linarith [hp.2]) ⟨hs.1.le,hs.2⟩ .lag) _)) _
end
end ColdStartV13.VisitStackAuxiliaryGridOmega
#print axioms ColdStartV13.VisitStackAuxiliaryGridOmega.material_price
#print axioms ColdStartV13.VisitStackAuxiliaryGridOmega.endpoint
#print axioms ColdStartV13.VisitStackAuxiliaryGridOmega.actual
