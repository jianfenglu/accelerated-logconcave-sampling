import ColdStartV13.V0808GainGridEndpointNative
import ColdStartV13.V0808GainGridOptionMaterial
import ColdStartV13.VisitCoefficientTableSelection
import ColdStartV13.VisitCoefficientOmegaResidual
import ColdStartV13.VisitSkewMarkPolynomial

/-! Positive original lengths and both native Option branches. All tests, material fields, survival
weights and precision-bracket laws retain their original definitions. -/
namespace ColdStartV13.V0808GainGridOptionOmega
open Set MeasureTheory ProbabilityTheory InformationTheory Real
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
open ColdStartV13.V0808GainGridBsrcAlign (Bsrc)
open ColdStartV13.V0808GainGridBareMotion (bareP)
open ColdStartV13.V0808GainGridOptionMaterial (phaseC)
open ColdStartV13.V0808GainGridWideMark (energy pairTimes pairG₁ pairG₂ pair_disk)
open ColdStartV13.VisitScheduledPhysicalScore
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.VisitCoefficientQuietDirections ColdStartV13.VisitCoefficientNativeTwoFields
open ColdStartV13.VisitCoefficientOmegaResidual ColdStartV13.VisitCoefficientOmegaPrice
open ColdStartV13.VisitCoefficientTableSelection ColdStartV13.VisitTerminalSourceTable
open ColdStartV13.VisitCoefficientWeightedTable ColdStartV13.VisitCoefficientPrecisionCeiling
open ColdStartV13.VisitLengthDensity ColdStartV13.VisitCoefficientOrderedCharge
open ColdStartV13.VisitPrecisionAverage ColdStartV13.VisitTerminalCharts
open ColdStartV13.ClockSurvivalTablePrice ColdStartV13.OuterTableColumns
open ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitLocalActualRayEnvelope (boxNode)
open scoped ContDiff ENNReal BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X

/-- Literal original coefficient polynomial from LocalPolynomial,
not a new constant hidden in big-O notation. -/
def matrixP (C : Data d) (Q : ℝ) := 4*Q^2*cap C
def poly (C : Data d) := 3*(bareP C+5*(matrixP C (12*priceC C.q)+matrixP C (VisitSkewMarkPolynomial.P C.q)))

theorem matrix_nonneg (C : Data d) (Q : ℝ) : 0≤matrixP C Q := by
  have hq := C.frame.q_pos
  unfold matrixP cap
  positivity

theorem phase_ceiling (C : Data d) {p s : ℝ} (hp : p≤endPoint C.L+6)
    (hs : s∈Icc (0:ℝ) (1/16)) : phaseC C s p≤ENNReal.ofReal (poly C*C.a) := by
  have hl : (2*s)^2≤1 := by nlinarith [hs.1,hs.2,mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  let B₀ := bareP C*C.a
  let M := matrixP C (12*priceC C.q)
  let S := matrixP C (VisitSkewMarkPolynomial.P C.q)
  have ha := C.pars.1.le
  have hB0 : 0≤B₀ := mul_nonneg (sq_nonneg _) ha
  have hM : 0≤M := matrix_nonneg C _
  have hS : 0≤S := matrix_nonneg C _
  have hB : ENNReal.ofReal (bareP C*C.a*(2*s)^2)≤ENNReal.ofReal B₀ :=
    ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hB0 hl)
  have hF : ENNReal.ofReal (VisitCoefficientScaledPricing.scale (12*priceC C.q) C.a p (2*s))≤
      ENNReal.ofReal (M*C.a) := by
    apply ENNReal.ofReal_le_ofReal
    exact (VisitCoefficientPrecisionCeiling.scaled (χ:=2*s) C hp (12*priceC C.q)).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM hl) ha)
  unfold phaseC
  refine (mul_le_mul_right (add_le_add hB hF) 3).trans ?_
  rw [show (3:ℝ≥0∞)=ENNReal.ofReal (3:ℝ) by norm_num,
    ←ENNReal.ofReal_add hB0 (mul_nonneg hM ha),←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = 3*(bareP C+M)*C.a := by dsimp [B₀]; ring
    _ ≤ _ := by
      change 3*(bareP C+M)*C.a≤3*(bareP C+5*(M+S))*C.a
      have hAdd : bareP C+M≤bareP C+5*(M+S) := by linarith only [hM,hS]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAdd (by norm_num)) ha

/-- The phasewise material estimate for actual normalized lag components.
The bare derivative and corrected inverse-divergence matrix both charge
the exact same conditional retained law; no independent fresh draw. -/
theorem material_price (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (u : C.ClockChoice) (x : X) (i : Root C.p) (a : Prefix C.p C.H)
    (ζ : Reduction C.p C.H) (τ : Icc (0:ℝ) 1) (μ : Measure X) [IsProbabilityMeasure μ]
    {s p : ℝ} (hs : s∈Ioc (0:ℝ) (1/16)) (hp : 10≤p)
    (node : Option (Cube C.p)) (v₀ : Times) :
    let j := nodeSlot C i a
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let Tm := pairTimes v₀ node
    let β := gain p
    let e := full β (localRetained ζ j s τ)
    let h := tangent β (localRetained ζ j s τ) (localDirection ζ j s)
    let T := chart C.frame r x i.val l j
    let P := localP (d:=d) j
    let F := physicalN none r (fittedRows C.frame hr.1 hr.2 0 (pairWeights C.p r C.q C.L Tm))
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    ∀ (θ : X→B≃ᵐB) (_ : ∀ α b,θ α b=b+correction C.frame hr.1 hr.2 Tm α b),
      let B₀ := Bsrc C x r (pairG₁ C.q node) (pairG₂ C.q C.L node) i.val l j θ
      Priced law (fun y=>∑ k,(material μ β e h B₀ T P F k y)^2)
        (phaseC C s p*billRows C t u μ x (atReduction ζ j τ) s p) := by
  intro j l r hr Tm β e h T P F law θ hθ B₀
  apply (V0808GainGridOptionMaterial.phase_price C ht u x i a ζ τ μ hs hp node v₀ θ hθ).mono
  exact mul_le_mul_right
    (grid_le C t (rowCost C t u μ x (atReduction ζ j τ) s p) i a) (phaseC C s p)

theorem localCharge_meas (C : Data d) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) (j : Fin (size C.p C.H)) :
    Measurable (fun a : (ℝ×X)×ℝ=>∫⁻ θ in Ioo (0:ℝ) 1,billRows C t u (Λ.condKernel a.1.2) a.1.2
      (localChart ζ j θ) (clip (1/16) a.1.1) (max 10 a.2)) := by
  have hm := local_meas C ht u Λ (fun w : ((ℝ×X)×ℝ)×ℝ=>w.1.1.2) ((measurable_snd.comp measurable_fst).comp measurable_fst)
    ζ j (fun w=>w.1.1.1) Prod.snd (fun w=>w.1.2) ((measurable_fst.comp measurable_fst).comp measurable_fst)
    measurable_snd (measurable_snd.comp measurable_fst)
  exact hm.lintegral_prod_right' (ν:=volume.restrict (Ioo (0:ℝ) 1))

theorem endpoint (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (x : X)
    (hKL : klDiv (Λ.condKernel x) (stdGaussian X)≠⊤) (i : Root C.p) (a : Prefix C.p C.H)
    (ζ : Reduction C.p C.H) {s p : ℝ} (hs : s∈Ioc (0:ℝ) (1/16)) (hp : 10≤p)
    (node : Option (Cube C.p)) (v₀ : Times) :
    let l := List.ofFn a.2
    let _r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    ∀ (θ : X→B≃ᵐB) (_ : ∀ α b,θ α b=b+correction C.frame hr.1 hr.2 (pairTimes v₀ node) α b),
    let E := energy C i a Λ ζ node v₀ θ
    let j := nodeSlot C i a
    E 1 s x p≤2*E 0 s x p+4*(∫⁻ τ in Ioc (0:ℝ) 1,
      phaseC C s p*billRows C t u (Λ.condKernel x) x (localChart ζ j τ) (clip (1/16) s) p) := by
  intro l r hr θ hθ E j
  let g := fun τ=>billRows C t u (Λ.condKernel x) x (localChart ζ j τ) (clip (1/16) s) p
  have hg : Measurable g := by
    have hh := local_meas C ht u Λ (fun _ : ℝ=>x) measurable_const ζ j (fun _=>s) id
      (fun _=>p) measurable_const measurable_id measurable_const
    simpa only [id_eq,max_eq_right hp] using hh
  apply V0808GainGridEndpointNative.actual C x hr.1 hr.2 (pair_disk C node) i.val l j (slot_at C i a) ζ
    (Λ.condKernel x) hKL hs hp (pairTimes v₀ node) θ hθ (fun τ=>phaseC C s p*g τ)
    (measurable_const.mul hg)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  let θ' : Icc (0:ℝ) 1 := ⟨τ,hτ.1.le,hτ.2⟩
  have he : localChart ζ j τ=atReduction ζ j θ' := by
    unfold localChart
    congr 1
    apply Subtype.ext
    exact clip_eq θ'.property
  simpa only [g,he,θ',clip_eq (show s∈Icc (0:ℝ) (1/16) from ⟨hs.1.le,hs.2⟩)] using
    material_price C ht u x i a ζ θ' (Λ.condKernel x) hs hp node v₀ θ hθ

/-- Original positive/precision bracket and survival Ω. The θ=0
anchor is left explicit rather than replaced with an unrelated law. -/
theorem actual (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H) (i : Root C.p) (a : Prefix C.p C.H)
    (node : Option (Cube C.p)) (v₀ : Times) :
    let l := List.ofFn a.2
    let _r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    ∀ (θ : X→B≃ᵐB) (_ : ∀ α b,θ α b=b+correction C.frame hr.1 hr.2 (pairTimes v₀ node) α b),
    let E := energy C i a Λ ζ node v₀ θ
    avg C step Λ (E 1) ≤2*avg C step Λ (E 0)+
      (4*ENNReal.ofReal (poly C*C.a))*bill C step Λ ν Ipos := by
  intro l r hr θ hθ E
  let j := nodeSlot C i a
  let P := ENNReal.ofReal (poly C*C.a)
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
  have hh := endpoint C ht u Λ x hx i a ζ hs hp.1.le node v₀ θ hθ
  apply hh.trans
  apply add_le_add le_rfl
  rw [mul_assoc,restrict_Ioo_eq_restrict_Ioc,←lintegral_const_mul' P _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (lintegral_mono (fun τ=>mul_le_mul_left
    (phase_ceiling C (by linarith [hp.2]) ⟨hs.1.le,hs.2⟩) _)) _

private theorem bracket_probability {L : ℝ} (hL : 1≤L) : IsProbabilityMeasure (bracketMeasure L) := by
  let P := endPoint L
  have hP : 10≤P := by dsimp [P,endPoint]; linarith
  have hN := normalization_pos hL
  let f := fun p : ℝ => exp (-p)/normalization L
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hi : IntegrableOn f (Ioc 10 P) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hP).mp (hf.intervalIntegrable 10 P)
  constructor
  rw [bracketMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  change (∫⁻p in Ioc 10 P, ENNReal.ofReal (f p))=1
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun p => div_nonneg (exp_nonneg _) hN.le))]
  rw [←intervalIntegral.integral_of_le hP]
  unfold f
  rw [intervalIntegral.integral_div,show (∫p in (10:ℝ)..P, exp (-p))=normalization L from rfl,div_self hN.ne',ENNReal.ofReal_one]

private theorem avg_cap (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (f : ℝ→X→ℝ→ℝ≥0∞) (K : ℝ≥0∞)
    (h : ∀ s∈Ioc (0:ℝ) (1/16),∀ x p,10≤p→f s x p≤K) : avg C step Λ f≤K := by
  let : IsProbabilityMeasure (OuterTableColumns.bracketMeasure (C.L:ℝ)) :=
    bracket_probability (by exact_mod_cast C.pars.2.2)
  have hs₀ : ∀ᵐ s ∂ClockSurvivalTablePrice.survivalMeasure d step,s∈Ioc (0:ℝ) (1/16) := by
    have hh : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) hi),s∈Ioc (0:ℝ) (1/16) :=
      (ae_restrict_mem measurableSet_Ioo).mono (fun _ h=>⟨h.1,h.2.le⟩)
    exact (withDensity_absolutelyContinuous _ _).ae_le hh
  unfold avg
  have hMass : K * ClockSurvivalTablePrice.survivalMeasure d step univ ≤ K := by
    calc
      _ ≤ K*1 := by
        gcongr
        exact ClockSurvivalTablePrice.survivalMeasure_mass_le_one d step
      _ = _ := mul_one K
  apply le_trans _ hMass
  rw [←lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [hs₀] with s hs
  apply le_trans _ (show (∫⁻ _ : X,K ∂Λ.fst)=K by simp).le
  apply lintegral_mono
  intro x
  exact (lintegral_mono (fun p : ℝ=>h s hs x (max 10 p) (le_max_left _ _))).trans (by simp)

/-- At the true length zero the entire retained coefficient is
zero at both endpoints; no precision extrapolation is used. -/
theorem zero_length (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    (k : Option (Cube C.p)) (v₀ : Times) (θ : X→B≃ᵐB) (x : X) (p : ℝ) :
    energy C i a Λ ζ k v₀ θ 1 0 x p=energy C i a Λ ζ k v₀ θ 0 0 x p := by
  have hret (τ : ℝ) : localRetained ζ (nodeSlot C i a) 0 τ=fun _=>0 := by
    funext j
    simp [localRetained,VisitCoefficientPhysicalPath.retained]
  change energyAt (Λ.condKernel x) (gain p) (full (gain p) (localRetained ζ (nodeSlot C i a) 0 1)) _ _ =
    energyAt (Λ.condKernel x) (gain p) (full (gain p) (localRetained ζ (nodeSlot C i a) 0 0)) _ _
  rw [hret 1,hret 0]

/-- Fixed-centre fresh payoff is supplied by the true original
independent-refresh donor, not cancellation at nonzero length. -/
theorem with_fresh (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H)
    (i : Root C.p) (a : Prefix C.p C.H) (node : Option (Cube C.p)) (v₀ : Times) (K : ℝ≥0∞) :
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
    ∀ (θ : X→B≃ᵐB) (_ : ∀ α b,θ α b=b+correction C.frame hr.1 hr.2 (pairTimes v₀ node) α b),
    let E := energy C i a Λ ζ node v₀ θ
    (∀s∈Icc (0:ℝ) (1/16),∀ x p,10≤p→E 0 s x p≤K) →
    avg C step Λ (E 1)≤2*K+(4*ENNReal.ofReal (poly C*C.a))*bill C step Λ ν Ipos := by
  intro hr θ hθ E hFresh
  have hZ : avg C step Λ (E 0)≤K :=
    avg_cap C step Λ (E 0) K (fun s hs=>hFresh s ⟨hs.1.le,hs.2⟩)
  exact (actual C step ht u Λ ν hKL Ipos ζ i a node v₀ θ hθ).trans
    (add_le_add (mul_le_mul_right hZ 2) le_rfl)

end
end ColdStartV13.V0808GainGridOptionOmega
