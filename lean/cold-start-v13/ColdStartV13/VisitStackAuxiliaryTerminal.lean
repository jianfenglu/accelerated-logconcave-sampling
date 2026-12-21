import ColdStartV13.VisitStackAuxiliaryRestrictedMaterial
import ColdStartV13.VisitStackAuxiliaryGridOmega
import ColdStartV13.VisitStackAuxiliaryTerminalCore
import ColdStartV13.VisitTerminalCorrectedRow

namespace ColdStartV13.VisitStackAuxiliaryTerminal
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
open ColdStartV13.VisitStackAuxiliaryWeightedN ColdStartV13.VisitStackAuxiliaryBareGeometry
open ColdStartV13.VisitStackAuxiliaryBareGridPoint
open ColdStartV13.VisitStackAuxiliaryGridOmega
open ColdStartV13.VisitCoefficientNativeTwoFields ColdStartV13.VisitCoefficientBlockExtraction
open ColdStartV13.VisitTerminalCorrectedRow ColdStartV13.VisitTerminalResidual
open ColdStartV13.VisitTerminalPhysicalBudget ColdStartV13.VisitTerminalPhaseBudget
open ColdStartV13.VisitTerminalNativeBudget ColdStartV13.VisitStackAuxiliaryTerminalCore
open ColdStartV13.VisitTerminalZero ColdStartV13.VisitTerminalFullRows
open ColdStartV13.VisitTerminalPhysicalPath ColdStartV13.VisitTerminalCharts ColdStartV13.VisitTerminalSourceTable
open ColdStartV13.VisitCoefficientLocalNativePrice ColdStartV13.VisitCoefficientInitialEndpoint
open ColdStartV13.VisitPrecisionAverage ColdStartV13.VisitCoefficientLocalBarePoint
open scoped ContDiff ENNReal BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Y" => X×X
local notation "W" => V (Option Bool×Fin d)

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
    (hmax : p₀≤endPoint C.L+6) (k : Option (Cube C.p)) (v₀ : Times) :
    let _j := nodeSlot C i a
    let l := List.ofFn a.2
    let _r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let V₀ := pairTimes v₀ k
    ∀ (θ : X→Y≃ᵐY) (_ : ∀α b,θ α b=b+correction C.frame hr.1 hr.2 V₀ α b),
    let E := energy C i a Λ ζ k v₀ θ
    (∫⁻ x,E 1 s x p₀ ∂Λ.fst)≤2*(∫⁻ x,E 0 s x p₀ ∂Λ.fst)+
      (4*localCap C .lag)*ENNReal.ofReal ((klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal) := by
  intro j l r hr V₀ θ hθ E
  let g₁ := pairG₁ C.q k
  let g₂ := pairG₂ C.q C.L k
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
    (source C x hr.1 hr.2 (pair_disk C k) _ l j V₀ θ hθ i).comp ins.contDiff
  have hT (x : X) : ContDiff ℝ 2 (T x) :=
    ((VisitCoefficientNativeChartData.native C x r i.val l j (slot_at C i a) ζ (gain p₀) s 0).1).of_le (by simp)
  have hN (x : X) (i) : ContDiff ℝ 2 (N x i) := VisitTerminalCorrectedRow.smooth _ (hT x) _ _ hF i
  have hSup (x : X) (i) (y : C.Y) : supported j (N x i y) :=
    VisitTerminalCorrectedRow.local_support j (T x) F i y
  have hAt (x : X) (τ : Icc (0:ℝ) 1) :
      let ζ' := atReduction ζ j τ
      fullEnergy (Λ.condKernel x) (dir ζ') (amp ζ' s) (B x) (N x) p₀=E τ s x p₀ := by
    intro ζ'
    rw [VisitStackAuxiliaryTerminalCore.raw C _ ζ' hs' hp]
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
  apply local_phase C ht cl Λ ν hKL ζ j hs' hp hmax B N hB hN hSup (localCap C .lag) (finiteL C .lag)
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
  have H := VisitStackAuxiliaryRestrictedMaterial.material_price C ht cl x i a ζ τ' μ hs (hp.trans hpp.1) k v₀ θ hθ
  have heq (y : ArraySpace (Total C.p C.H+1) d) :
      (∑ k₀,(VisitTerminalOneCoefficient.material μ β e h (B x k₀) (N x k₀) y)^2)=
      ∑ k₀,(VisitCoefficientScheduledMaterial.material μ β e h (Bsrc C x r g₁ g₂ i.val l j θ) (T x) P F k₀ y)^2 := by
    apply Finset.sum_congr rfl
    intro k₀ _
    rw [material_eq μ β e h (T x) (local_chart C r x i.val l j) P (local_factor (d:=d) j) (B x) F k₀ y,
      bare_factor C x r g₁ g₂ i.val l j θ]
  have HP : Priced law (fun y=>∑ k₀,(VisitTerminalOneCoefficient.material μ β e h (B x k₀) (N x k₀) y)^2)
      (mulC C s p .lag * VisitStackAuxiliaryRestrictedBill.localSlice C t cl μ x i a (atReduction ζ j τ') s p) := by
    simp_rw [heq]
    exact H
  have hW := VisitStackAuxiliaryRestrictedMaterial.widen C t s p cl x i a (atReduction ζ j τ') μ
  exact increase _ _ _ _ _ _ (HP.mono hW)
    (test C ht cl _ _ _ _ _ (local_le C .lag (hp.trans hpp.1) (by linarith only [hmax,hpp.2]) hs'))
end
end ColdStartV13.VisitStackAuxiliaryTerminal
#print axioms ColdStartV13.VisitStackAuxiliaryTerminal.bare_factor
#print axioms ColdStartV13.VisitStackAuxiliaryTerminal.pointwise
