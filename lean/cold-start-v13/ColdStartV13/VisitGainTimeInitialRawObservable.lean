import ColdStartV13.VisitGainTimeInitialReadLaw
import ColdStartV13.VisitInitialEntropyRawFibre
import ColdStartV13.VisitInitialRawMarkDerivative

/-! Same-law initial score transfer for every positive test of
X, the original root Gaussian block and the actual normalized
old momentum score. This applies to both the physical direct
remainder and the literal heat-reference curvature. -/
namespace ColdStartV13.VisitGainTimeInitialRawObservable
open Set Filter MeasureTheory ProbabilityTheory WithLp ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitInitialEntropyRawFibre ColdStartV13.VisitActualPhaseMomentumL2
open ColdStartV13.VisitActualNativeMomentumEnergy
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitInitialRawMarkDerivative
open ColdStartV13.VisitFullMomentumHeatScore ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitComplementCoordinates
open ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitGainTimeInitialReadLaw
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ScheduledComparisonLaw
open scoped ENNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size

theorem actual (C : Data d) {ξ : ℝ} (hξ : 0<ξ) (depth : ℕ) (history : ℕ→ℝ×ℝ)
    (jstep time : ℕ) (g₁ g₂ : ℝ) {w : ℝ} (hw : 10≤w)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hP : ∀y,0<k y)
    (F : X×(X×X)→ℝ≥0∞) (hF : Measurable F) :
    let Λ := phaseLaw C.frame depth ξ history (jstep+1)
    let n := (paddedRows C.p (h+1) (Wn C.p h) g₁ g₂).length
    let β := precisionGain w
    let a := VisitReducedArrayGainGeometry.reduced (paddedCoeff C.p (h+1) (Wn C.p h) g₁ g₂) onlyRoot
    let b := observedColumn (spareCompletion a) (Fin.last n) β
    let s := sampleLength (1/16) g₁ g₂
    let e := full β (retained C.p (h+1) (zeroLocal C.p (h+1)) s)
    let μ := rawLaw C.frame depth ξ history jstep (h+1) (Wn C.p h) time
      g₁ g₂ (paths C.p h) onlyRoot w
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (jstep+1)).1
    (momentumObservedLaw Λ β (√(1-β^2))).map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
    (∫⁻ y,F (y.1,(readBlock 0 y.2,rawZ k w b y)) ∂μ)=
      ∫⁻ x,∫⁻ u,F (x,(readBlock 0 u,z (Λ.condKernel x) β (normalizedRead β e u)))
       ∂(sourceRetainedJoint (Λ.condKernel x) (axis β e) β).fst ∂Λ.fst := by
  intro Λ n β a b s e μ hK
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (jstep+1)).1
  let T := fun y : State d (n+1)=> F (y.1,(readBlock 0 y.2,rawZ k w b y))
  have hRawM : Measurable (rawZ k w b) := (raw_smooth k hk hP w b).continuous.measurable
  have hT : Measurable T := hF.comp (measurable_fst.prodMk
    ((((readBlock (d:=d) (0:Fin (n+1))).continuous.measurable).comp measurable_snd).prodMk hRawM))
  have hζ (i : Fin n) : 0≤onlyRoot i ∧ onlyRoot i≤1 := by unfold onlyRoot; split_ifs <;> norm_num
  have hRaw := VisitInitialEntropyRawFibre.actual C.frame depth hξ history jstep (h+1) (Wn C.p h)
    time C.p1 g₁ g₂ (paths C.p h) (paths_inj C.p h) onlyRoot
    (fun i=>(hζ i).1) (fun i=>(hζ i).2) hw T hT
  change (∫⁻ y,T y ∂μ)=
    ∫⁻ x,∫⁻ y,T (x,y) ∂(sourceRetainedJoint (Λ.condKernel x) (lift (d:=d) b) β).fst ∂Λ.fst at hRaw
  change (∫⁻ y,T y ∂μ)=_
  rw [hRaw]
  apply lintegral_congr_ae
  filter_upwards [fibre_score Λ hw k hk hP hK] with x hx
  have hv (v : X) : vec k w (x,v)=z (Λ.condKernel x) β v := by
    unfold vec z
    rw [hx,normalizedMomentumScore,map_smul]
  let R := fun p : X×X=> F (x,(p.1,z (Λ.condKernel x) β p.2))
  let A := fun y : ArraySpace (n+1) d=>(readBlock 0 y,(lift (d:=d) b).adjoint y)
  let B := fun u : ArraySpace (Total C.p (h+1)+1) d=>(readBlock 0 u,normalizedRead β e u)
  have hAt : Measurable A := (readBlock (d:=d) (0:Fin (n+1))).continuous.measurable.prodMk
    (lift (d:=d) b).adjoint.continuous.measurable
  have hBt : Measurable B := (readBlock (d:=d) (0:Fin (Total C.p (h+1)+1))).continuous.measurable.prodMk
    (normalizedRead β e).continuous.measurable
  have hβ : β^2<1 := by
    change (Real.sqrt (w/(1+w)))^2<1
    rw [Real.sq_sqrt (div_nonneg (by linarith) (by linarith)),div_lt_one₀ (by linarith)]
    linarith
  have hR : Measurable R := hF.comp (measurable_const.prodMk
    (measurable_fst.prodMk (((VisitCoefficientReadJets.z_C1 (Λ.condKernel x) hβ).continuous.measurable).comp
      measurable_snd)))
  have hLaw : ((sourceRetainedJoint (Λ.condKernel x) (lift b) β).fst).map A =
      ((sourceRetainedJoint (Λ.condKernel x) (axis β e) β).fst).map B := by
    exact VisitGainTimeInitialReadLaw.actual (Λ.condKernel x) C.p (h+1) (Wn C.p h) C.p1 g₁ g₂ hw
  calc
    _ = ∫⁻ y,R (A y) ∂(sourceRetainedJoint (Λ.condKernel x) (lift b) β).fst := by
      apply lintegral_congr
      intro y
      change F (x,(readBlock 0 y,vec k w (x,(lift b).adjoint y))) =
        F (x,(readBlock 0 y,z (Λ.condKernel x) β ((lift b).adjoint y)))
      rw [hv]
    _ = ∫⁻ v,R v ∂((sourceRetainedJoint (Λ.condKernel x) (lift b) β).fst).map A :=
      (lintegral_map hR hAt).symm
    _ = ∫⁻ v,R v ∂((sourceRetainedJoint (Λ.condKernel x) (axis β e) β).fst).map B := by rw [hLaw]
    _ = _ := lintegral_map hR hBt

#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialRawObservable
