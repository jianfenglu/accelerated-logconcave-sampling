import ColdStartV13.VisitEdropInitialCompactSigned
import ColdStartV13.VisitInitialSignedBound

namespace ColdStartV13.VisitEdropInitialCompactRawMean
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitInitialRawMarkDerivative ColdStartV13.VisitActualNativeMomentumEnergy
open ColdStartV13.VisitInitialSignedNeumann ColdStartV13.VisitInitialPhysicalPrefix
open ColdStartV13.VisitInitialCanonicalTail ColdStartV13.VisitInitialOutputMarkedEnergy
open ColdStartV13.VisitEdropInitialRootGeometry ColdStartV13.VisitEdropInitialConditionalMarks
open ColdStartV13.VisitEdropInitialCompactSigned ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open scoped RealInnerProductSpace
noncomputable section
variable {d n p h : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "M" => State d (n+1)
local notation "O" => X×(X×X)

def rawRead₀ (b : Fin (n+1)→ℝ) (y : M) : O :=
  (y.1,(readBlock 0 y.2,(lift b).adjoint y.2))

theorem rawRead₀_measurable (b : Fin (n+1)→ℝ) : Measurable (rawRead₀ (d:=d) b) :=
  measurable_fst.prodMk (((readBlock (d:=d) (0:Fin (n+1))).continuous.measurable.comp measurable_snd).prodMk
    ((lift b).adjoint.continuous.measurable.comp measurable_snd))

def rawForce (F : Frame p q L X) (k : Joint X→ℝ) (w : ℝ) (b : Fin (n+1)→ℝ) (t : ℝ) (y : M) : ℝ :=
  inner ℝ (rawZ k w b y) (Fout F t y.1 (readBlock 0 y.2))

def rawTrace (F : Frame p q L X) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (w : ℝ) (b : Fin (n+1)→ℝ) (t : ℝ) (y : M) : ℝ :=
  contraction (sourceQ Λ w (rawRead b y)) (canonicalRootK
    (fderiv ℝ (B F t y.1) (readBlock 0 y.2)-1)
    (fderiv ℝ (fun x=>B F t x (readBlock 0 y.2)) y.1))

/-- Exact genuine compact pushforward transfer for both signed real
means. Neither side uses the arbitrary score off the actual law. -/
theorem actual (F : Frame p q L X) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (hF : Continuous (physicalForce F)) (hK : Continuous (physicalRootK F))
    (μ : Measure M) (s w : ℝ) (hw : 10≤w) (b : Fin (n+1)→ℝ) (k : Joint X→ℝ)
    (hLaw : μ.map (rawRead₀ b)=VisitEdropInitialCompactPhase.push (p:=p) (h:=h) Λ s w)
    (hZ : ∀ᵐ y ∂μ,rawZ k w b y=sourceZ Λ w (rawRead b y))
    (t : ℝ) (ht : t∈Icc (0:ℝ) (1/2)) :
    mean (p:=p) (h:=h) Λ (forceTest F Λ) (t,(s,w))=(∫ y,rawForce F k w b t y ∂μ) ∧
    mean (p:=p) (h:=h) Λ (traceTest F Λ) (t,(s,w))=(∫ y,rawTrace F Λ w b t y ∂μ) := by
  have hφ := rawRead₀_measurable (d:=d) b
  have hPrec : VisitEdropInitialConditionalMarks.floor w=w := max_eq_right hw
  have ho : Measurable (fun y : O=>((t,w),y)) := measurable_const.prodMk measurable_id
  have h₁ := forceTest_measurable F Λ hF
  have h₂ := traceTest_measurable F Λ hK
  constructor
  · rw [mean_eq Λ _ h₁,←hLaw]
    have hmap : (∫ y,forceTest F Λ ((t,w),y) ∂μ.map (rawRead₀ b))=
        ∫ y,forceTest F Λ ((t,w),rawRead₀ b y) ∂μ :=
      integral_map hφ.aemeasurable (h₁.comp ho).aestronglyMeasurable
    refine hmap.trans ?_
    apply integral_congr_ae
    filter_upwards [hZ] with y hy
    change inner ℝ (sourceZ Λ (VisitEdropInitialConditionalMarks.floor w) (rawRead b y))
      (physicalForce F (t,(y.1,readBlock 0 y.2)))=rawForce F k w b t y
    simp only [hPrec,←hy,force_slice F t ht,rawForce]
  · rw [mean_eq Λ _ h₂,←hLaw]
    have hmap : (∫ y,traceTest F Λ ((t,w),y) ∂μ.map (rawRead₀ b))=
        ∫ y,traceTest F Λ ((t,w),rawRead₀ b y) ∂μ :=
      integral_map hφ.aemeasurable (h₂.comp ho).aestronglyMeasurable
    refine hmap.trans ?_
    apply integral_congr_ae
    filter_upwards with y
    change contraction (sourceQ Λ (VisitEdropInitialConditionalMarks.floor w) (rawRead b y))
      (physicalRootK F (t,(y.1,readBlock 0 y.2)))=rawTrace F Λ w b t y
    simp only [hPrec,rootK_slice F t ht,rawTrace]

theorem signed (F : Frame p q L X) (hp : 1≤p) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (hF : Continuous (physicalForce F)) (hK : Continuous (physicalRootK F))
    (μ : Measure M) (s w : ℝ) (hw : 10≤w) (b : Fin (n+1)→ℝ) (k : Joint X→ℝ)
    (hLaw : μ.map (rawRead₀ b)=VisitEdropInitialCompactPhase.push (p:=p) (h:=h) Λ s w)
    (hZ : ∀ᵐ y ∂μ,rawZ k w b y=sourceZ Λ w (rawRead b y)) :
    value (h:=h) F Λ (s,w)=
      s*signedFejer p (fun t=>∫y,rawForce F k w b t y ∂μ)+
        s^2*signedFejer p (fun t=>∫y,rawTrace F Λ w b t y ∂μ) := by
  have hEq (t : ℝ) (ht : t∈Ioo (0:ℝ) (1/2)) :=
    actual (h:=h) F Λ hF hK μ s w hw b k hLaw hZ t ⟨ht.1.le,ht.2.le⟩
  have h₁ := VisitInitialSignedBound.signed_open_congr hp (fun t=>mean (p:=p) (h:=h) Λ (forceTest F Λ) (t,(s,w)))
    (fun t=>∫ y,rawForce F k w b t y ∂μ) (fun t ht=>(hEq t ht).1)
  have h₂ := VisitInitialSignedBound.signed_open_congr hp (fun t=>mean (p:=p) (h:=h) Λ (traceTest F Λ) (t,(s,w)))
    (fun t=>∫ y,rawTrace F Λ w b t y ∂μ) (fun t ht=>(hEq t ht).2)
  unfold value
  rw [h₁,h₂]

end
end ColdStartV13.VisitEdropInitialCompactRawMean
#print axioms ColdStartV13.VisitEdropInitialCompactRawMean.rawRead₀_measurable
#print axioms ColdStartV13.VisitEdropInitialCompactRawMean.actual
#print axioms ColdStartV13.VisitEdropInitialCompactRawMean.signed
