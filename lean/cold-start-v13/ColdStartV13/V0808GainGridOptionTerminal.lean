import ColdStartV13.V0808GainGridOptionOmega
import ColdStartV13.VisitTerminalCorrectedRow
import ColdStartV13.VisitCoefficientScheduledBank

namespace ColdStartV13.V0808GainGridOptionTerminal
open Set Finset MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitProjectionWeights ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientQuietDirections
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientNativeChartData ColdStartV13.VisitCoefficientMaterialAdjoint
open ColdStartV13.VisitCoefficientMaterialLaw ColdStartV13.VisitCoefficientFinitePricing
open ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientScheduledMaterial ColdStartV13.VisitCoefficientSplitArray
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitScheduledPhysicalScore
open ColdStartV13.VisitStackAuxiliaryWeightedN
open ColdStartV13.V0808GainGridBsrcAlign (Bsrc Vsrc)
open ColdStartV13.V0808GainGridBareMotion (source bareP)
open ColdStartV13.V0808GainGridWideMark (energy pairTimes pairG₁ pairG₂ pair_disk)
open ColdStartV13.V0808GainGridOptionOmega (material_price zero_length)
open ColdStartV13.V0808GainGridOptionMaterial (phaseC)
open ColdStartV13.VisitLocalActualRayEnvelope (boxNode)
open ColdStartV13.VisitCoefficientNativeTwoFields ColdStartV13.VisitCoefficientBlockExtraction
open ColdStartV13.VisitTerminalCorrectedRow ColdStartV13.VisitTerminalResidual
open ColdStartV13.VisitTerminalPhysicalBudget ColdStartV13.VisitTerminalPhaseBudget
open ColdStartV13.VisitTerminalNativeBudget
open ColdStartV13.VisitTerminalZero ColdStartV13.VisitTerminalFullRows
open ColdStartV13.VisitTerminalPhysicalPath ColdStartV13.VisitTerminalCharts ColdStartV13.VisitTerminalSourceTable
open ColdStartV13.VisitCoefficientInitialEndpoint
open ColdStartV13.VisitCoefficientWeightedTable
open ColdStartV13.VisitCoefficientPrecisionCeiling
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.VisitPrecisionAverage
open scoped ContDiff ENNReal BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Y" => X×X
local notation "W" => V (Option Bool×Fin d)

/-- Literal original full-array row comparison, under the identical
physical coefficient vector and same spare, before taking any bound. -/
private theorem raw_eq {M : Type*} [Fintype M] (C : Data d) (μ : Measure X)
    (ζ : Reduction C.p C.H) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (B : M→C.Y→ℝ) (N : M→C.Y→C.Y) :
    fullEnergy μ (dir ζ) (amp ζ s) B N p =
      energyAt μ (gain p) (full (gain p) (retained C.p C.H ζ s))
        (fun k y=>B k (keep y)) (fun k=>row (N k)) := by
  have hVec : VisitCoefficientSplitArray.coeff (dir ζ) (amp ζ s)
      (√(VisitSparePrecisionSpeed.spareVariance ((amp ζ s)^2) p)) =
      full (gain p) (retained C.p C.H ζ s) :=
    VisitCoefficientScheduledBank.physical_vector C.p1 ζ hs hp
  dsimp only [fullEnergy,energyAt]
  rw [hVec]
  apply lintegral_congr
  intro y
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>sq_nonneg _)]
  exact Finset.sum_congr rfl (fun i _=>by
    rw [Real.norm_eq_abs,sq_abs]
    rfl)

/-- Exactly original TerminalCore.localCap for the .lag field. -/
def terminalCap (C : Data d) := phaseC C 1 (cap C)

private theorem terminalCap_finite (C : Data d) : terminalCap C≠⊤ := by
  unfold terminalCap phaseC
  finiteness

private theorem phase_cap (C : Data d) {p s : ℝ} (hp : 10≤p)
    (hmax : p≤endPoint C.L+7) (hs : s∈Icc (0:ℝ) (1/16)) : phaseC C s p≤terminalCap C := by
  have hχ₀ : 0≤2*s := by linarith only [hs.1]
  have ha := C.pars.1
  have hpc : p≤cap C := by
    have h := VisitCoefficientPrecisionCeiling.ceiling C (p:=p-1) (by linarith)
    linarith
  have hb : ENNReal.ofReal (bareP C*C.a*(2*s)^2)≤ENNReal.ofReal (bareP C*C.a*(2*1)^2) := by
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hχ₀ (by linarith [hs.2] : 2*s≤2*1) 2)
      (mul_nonneg (sq_nonneg _) ha.le)
  have hS (k : ℝ) :
      ENNReal.ofReal (VisitCoefficientScaledPricing.scale k C.a p (2*s))≤
        ENNReal.ofReal (VisitCoefficientScaledPricing.scale k C.a (cap C) (2*1)) := by
    apply ENNReal.ofReal_le_ofReal
    have hcap : 0≤cap C := by linarith
    unfold VisitCoefficientScaledPricing.scale
    simpa only [mul_one] using (show 4*k^2*(1+p+3)*(2*s)^2*C.a≤
        4*k^2*(1+cap C+3)*2^2*C.a from by
          gcongr
          linarith [hs.1,hs.2])
  exact mul_le_mul_right (add_le_add hb (hS _)) 3


private theorem weight_le {J : Type*} [Fintype J] (F : Option J→ℝ≥0∞) {t : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) : weighted t F≤∑ j,F j := by
  have h1 : ENNReal.ofReal (t^2)≤1 := by
    rw [←ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [sq_nonneg (t-1/2),mul_nonneg ht.1 (sub_nonneg.mpr ht.2),ht.1,ht.2]
  rw [weighted,Fintype.sum_option,add_comm]
  exact add_le_add_left ((mul_le_mul_left h1 (F none)).trans_eq (one_mul _)) _

private theorem increase {M : Type*} [Fintype M] {m : ℕ} (μ : Measure X) (p : ℝ)
    (e h : Fin (m+1)→ℝ) (B : M→ArraySpace m d→ℝ) (N : M→ArraySpace m d→ArraySpace m d)
    {G H : ℝ≥0∞} (h₀ : Controlled μ p e h B N G) (h₁ : G≤H) : Controlled μ p e h B N H := by
  intro hH
  obtain ⟨hi,hb⟩ := h₀ (lt_of_le_of_lt h₁ (lt_top_iff_ne_top.2 hH)).ne
  exact ⟨hi,hb.trans h₁⟩

private theorem test (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (μ : Measure X) (x : X) (ζ : Reduction C.p C.H) (s p : ℝ)
    {a D : ℝ≥0∞} (h : a≤D) : a*billRows C t u μ x ζ s p≤testCost C t u μ x ζ s p D :=
  mul_le_mul' h (weight_le _ ht)

def retainedB (C : Data d) (x : X) (r g₁ g₂ : ℝ) (i : Clock C.p) (l : List (Clock C.p))
    (j : Fin (size C.p C.H)) (θ : X→Y≃ᵐY) (k : Option Bool×Fin d) (y : C.Y) :=
  Bsrc C x r g₁ g₂ i l j θ k (ins y)

theorem bare_factor (C : Data d) (x : X) (r g₁ g₂ : ℝ) (i : Clock C.p) (l : List (Clock C.p))
    (j : Fin (size C.p C.H)) (θ : X→Y≃ᵐY) :
    (fun k y=>retainedB C x r g₁ g₂ i l j θ k (keep y))=Bsrc C x r g₁ g₂ i l j θ := by
  funext k y
  simp only [retainedB,Bsrc,Vsrc,VisitCoefficientFreshPhysicalCenter.center,keep_ins,read_ins_keep]

/-- Crude original precision endpoint, via [p,p+1] and projection at
p+2. All quantities are still the actual same-chart normalized signed
or zero-gain mark, not clock-priced surrogates. -/
theorem pointwise (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (cl : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (i : Root C.p) (a : Prefix C.p C.H)
    (ζ : Reduction C.p C.H) {s p₀ : ℝ} (hs : s∈Ioc (0:ℝ) (1/16)) (hp : 10≤p₀)
    (hmax : p₀≤endPoint C.L+6) (node : Option (Cube C.p)) (v₀ : Times) :
    let _j := nodeSlot C i a
    let l := List.ofFn a.2
    let _r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let V₀ := pairTimes v₀ node
    ∀ (θ : X→Y≃ᵐY) (_ : ∀α b,θ α b=b+correction C.frame hr.1 hr.2 V₀ α b),
    let E := energy C i a Λ ζ node v₀ θ
    (∫⁻ x,E 1 s x p₀ ∂Λ.fst)≤2*(∫⁻ x,E 0 s x p₀ ∂Λ.fst)+
      (4*terminalCap C)*ENNReal.ofReal ((klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal) := by
  intro j l r hr V₀ θ hθ E
  let g₁ := pairG₁ C.q node
  let g₂ := pairG₂ C.q C.L node
  let F := physicalN none r (fittedRows C.frame hr.1 hr.2 0 (pairWeights C.p r C.q C.L V₀))
  let P := localP (d:=d) j
  let T := fun x=>chart C.frame r x i.val l j
  let B := fun x=>retainedB C x r g₁ g₂ i.val l j θ
  let N := fun x=>retainedRow (T x) P F
  have hs' : s∈Icc (0:ℝ) (1/16) := ⟨hs.1.le,hs.2⟩
  have h90 : 90≤C.A := by have := C.hA; omega
  obtain ⟨f,hf,hd,hiD⟩ := (physical_score h90 C.k16 rfl C.cut C.hk hr.1 hr.2 C.hU C.hsc
    C.hlip C.x₀ C.hmode (0:X) V₀ (0:W)).1
  have hF : ContDiff ℝ 2 F :=
    (VisitCoefficientScoreSmooth.physical none r _ f hf hd hiD).of_le (by simp)
  have hB (x : X) (i) : ContDiff ℝ 1 (B x i) :=
    (source C x hr.1 hr.2 (pair_disk C node) _ l j V₀ θ hθ i).comp ins.contDiff
  have hT (x : X) : ContDiff ℝ 2 (T x) :=
    ((VisitCoefficientNativeChartData.native C x r i.val l j (slot_at C i a) ζ (gain p₀) s 0).1).of_le (by simp)
  have hN (x : X) (i) : ContDiff ℝ 2 (N x i) := VisitTerminalCorrectedRow.smooth _ (hT x) _ _ hF i
  have hSup (x : X) (i) (y : C.Y) : supported j (N x i y) :=
    VisitTerminalCorrectedRow.local_support j (T x) F i y
  have hAt (x : X) (τ : Icc (0:ℝ) 1) :
      let ζ' := atReduction ζ j τ
      fullEnergy (Λ.condKernel x) (dir ζ') (amp ζ' s) (B x) (N x) p₀=E τ s x p₀ := by
    intro ζ'
    rw [raw_eq C _ ζ' hs' hp]
    have hn : (fun k₀=>VisitTerminalResidual.row (N x k₀))=Nrow (T x) P F := funext
      (fun k₀=>VisitTerminalCorrectedRow.lifted _ (local_chart C r x i.val l j) _ (local_factor j) _ k₀)
    rw [bare_factor C x r g₁ g₂ i.val l j θ,hn,←local_is_reduction ζ j τ s]
    rfl
  have hFull (x : X) : fullEnergy (Λ.condKernel x) (dir ζ) (amp ζ s) (B x) (N x) p₀=E 1 s x p₀ := by
    simpa only [stop_eq] using hAt x ⟨1,by simp⟩
  have hZero (x : X) : zeroEnergy (Λ.condKernel x) (dir (start ζ j)) (amp (start ζ j) s) (B x) (N x)=E 0 s x p₀ := by
    have hh := zero_eq (Λ.condKernel x) (dir (start ζ j)) (b:=amp (start ζ j) s) (p:=p₀)
      (normalized_unit C.p1 _ (start ζ j)) (amplitude_bound (norm_sq_bounds C.p1 C.H (start ζ j)).2 s)
      hp (B x) (N x) (fun i=>(hB x i).continuous.measurable) (hN x)
      (Or.inr (fun i y m=>support_zero ζ j (N x i y) (hSup x i y) m))
    exact hh.symm.trans (hAt x ⟨0,by simp⟩)
  simp_rw [←hFull,←hZero]
  apply local_phase C ht cl Λ ν hKL ζ j hs' hp hmax B N hB hN hSup (terminalCap C) (terminalCap_finite C)
  filter_upwards [] with x
  intro _
  filter_upwards [ae_restrict_mem measurableSet_Icc] with p hpp
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  let τ' : Icc (0:ℝ) 1 := ⟨τ,hτ.1.le,hτ.2⟩
  have hE : localChart ζ j τ=atReduction ζ j τ' := by
    unfold localChart; congr 1; apply Subtype.ext; exact clip_eq τ'.property
  rw [hE]
  let μ := Λ.condKernel x
  let β := gain p
  let e := full β (localRetained ζ j s τ)
  let h := tangent β (localRetained ζ j s τ) (localDirection ζ j s)
  let law := (sourceRetainedJoint μ (axis β e) β).fst
  have H := material_price C ht cl x i a ζ τ' μ hs (hp.trans hpp.1) node v₀ θ hθ
  have heq (y : ArraySpace (Total C.p C.H+1) d) :
      (∑ k₀,(VisitTerminalOneCoefficient.material μ β e h (B x k₀) (N x k₀) y)^2)=
      ∑ k₀,(VisitCoefficientScheduledMaterial.material μ β e h (Bsrc C x r g₁ g₂ i.val l j θ) (T x) P F k₀ y)^2 := by
    apply Finset.sum_congr rfl
    intro k₀ _
    rw [material_eq μ β e h (T x) (local_chart C r x i.val l j) P (local_factor (d:=d) j) (B x) F k₀ y,
      bare_factor C x r g₁ g₂ i.val l j θ]
  have HP : Priced law (fun y=>∑ k₀,(VisitTerminalOneCoefficient.material μ β e h (B x k₀) (N x k₀) y)^2)
      (phaseC C s p * billRows C t cl μ x (atReduction ζ j τ') s p) := by
    simp_rw [heq]
    exact H
  exact increase _ _ _ _ _ _ HP
    (test C ht cl _ _ _ _ _ (phase_cap C (hp.trans hpp.1) (by linarith only [hmax,hpp.2]) hs'))

/-- The crude finite-precision estimate on exactly the selected
signed mark, also at zero length. The actual fresh anchor at coefficient
zero is independent of this precision-extension argument. -/
theorem with_fresh (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (cl : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (i : Root C.p) (a : Prefix C.p C.H)
    (ζ : Reduction C.p C.H) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (hmax : p≤endPoint C.L+6) (node : Option (Cube C.p)) (v₀ : Times) (K : ℝ≥0∞) :
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
    ∀(θ : X→Y≃ᵐY) (_ : ∀α b,θ α b=b+correction C.frame hr.1 hr.2 (pairTimes v₀ node) α b),
    let E := energy C i a Λ ζ node v₀ θ
    (∀ x,E 0 s x p≤K) →
    (∫⁻ x,E 1 s x p ∂Λ.fst)≤2*K+
      (4*terminalCap C)*ENNReal.ofReal ((klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal) := by
  intro hr θ hθ E hFresh
  have h0 : (∫⁻ x,E 0 s x p ∂Λ.fst)≤K := by
    have hK : (∫⁻ _ : X,K ∂Λ.fst)=K := by simp
    exact (lintegral_mono hFresh).trans_eq hK
  by_cases hz : s=0
  · have he (x : X) : E 1 s x p=E 0 s x p := by
      subst s
      exact zero_length C Λ i a ζ node v₀ θ x p
    simp_rw [he]
    exact (h0.trans (le_mul_of_one_le_left zero_le (by norm_num : (1:ℝ≥0∞)≤2))).trans
      (le_add_of_nonneg_right zero_le)
  · have hs' : s∈Ioc (0:ℝ) (1/16) := ⟨lt_of_le_of_ne hs.1 (Ne.symm hz),hs.2⟩
    exact (pointwise C ht cl Λ ν hKL i a ζ hs' hp hmax node v₀ θ hθ).trans
      (add_le_add (mul_le_mul_right h0 2) le_rfl)

end
end ColdStartV13.V0808GainGridOptionTerminal
