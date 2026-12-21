import ColdStartV13.VisitEdropInitialCompactTape
import ColdStartV13.VisitEdropInitialPairMarginal
import ColdStartV13.VisitInitialEntropyRawFibre

namespace ColdStartV13.VisitEdropInitialCompactPhase
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitSparePhysical ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitImpulseCompactPhysicalCoeff ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitEdropInitialCompactTape
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitActualTraceSlots
open ColdStartV13.RelativeDeBruijn ColdStartV13.VisitGaussianDirection
open scoped ENNReal
noncomputable section
variable {p h d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace (Total p (h+1)+1) d
local notation "Ω" => (X×X)×(X×Y)
local notation "O" => X×(X×X)
local notation "Wn" => VisitTerminalAllLabels.size

def source (Λ : Measure (X×X)) : Measure Ω :=
  (Λ.map (Prod.swap : X×X→X×X)).prod ((stdGaussian X).prod (stdGaussian Y))

def read (a : (ℝ×ℝ)×Ω) : O :=
  (a.2.1.2,draw (p:=p) (h:=h) (a.1,((a.2.1.1,a.2.2.1),a.2.2.2)))

theorem read_measurable : Measurable (read (p:=p) (h:=h) (d:=d)) := by
  let a := fun z : (ℝ×ℝ)×Ω=>(z.1,((z.2.1.1,z.2.2.1),z.2.2.2))
  have ha : Measurable a := by unfold a; fun_prop
  exact ((measurable_snd.comp measurable_fst).comp measurable_snd).prodMk
    (draw_measurable.comp ha)

def push (Λ : Measure (X×X)) (s w : ℝ) : Measure O :=
  (source (p:=p) (h:=h) Λ).map (fun z=>read (p:=p) (h:=h) ((s,w),z))

theorem lintegral_push (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (hp : 1≤p) (s w : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) (hw : 10≤w)
    (T : O→ℝ≥0∞) (hT : Measurable T) :
    let β := precisionGain w
    let e := full β (retained p (h+1) (ones (p:=p) (h:=h)) s)
    (∫⁻ z,T z ∂push (p:=p) (h:=h) Λ s w)=
      ∫⁻ x,∫⁻ z,T (x,z) ∂(((sourceRetainedJoint (Λ.condKernel x) (axis β e) β).fst).map
        (fun y=>(readBlock 0 y,VisitCoefficientReadJets.normalizedRead β e y))) ∂Λ.fst := by
  intro β e
  let F := fun z : Ω=>read (p:=p) (h:=h) ((s,w),z)
  let D := fun z : (X×X)×Y=>draw (p:=p) (h:=h) ((s,w),z)
  have hF : Measurable F := read_measurable.comp (measurable_const.prodMk measurable_id)
  have hD : Measurable D := draw_measurable.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ z,T z ∂((((Λ.map (Prod.swap : X×X→X×X)).prod
    ((stdGaussian X).prod (stdGaussian Y))).map F)))=_
  rw [VisitInitialEntropyRawFibre.swap_phase_test Λ _ F hF T hT]
  apply lintegral_congr
  intro x
  have hS := VisitEdropInitialCompactTape.slice (p:=p) (h:=h) hp s w hs hw (Λ.condKernel x)
  change (((Λ.condKernel x).prod (stdGaussian X)).prod (stdGaussian Y)).map D =
    ((sourceRetainedJoint (Λ.condKernel x) (axis β e) β).fst).map
      (fun y=>(readBlock 0 y,VisitCoefficientReadJets.normalizedRead β e y)) at hS
  have hx : Measurable (fun z : X×X=>T (x,z)) := hT.comp (measurable_const.prodMk measurable_id)
  rw [←hS,lintegral_map hx hD]
  have hM : Measurable (fun z : (X×X)×Y=>T (x,D z)) := hx.comp hD
  rw [lintegral_prod _ hM.aemeasurable,lintegral_prod _ hM.lintegral_prod_right'.aemeasurable]
  apply lintegral_congr
  intro v
  have hm : Measurable (fun yz : X×Y=>T (x,D ((v,yz.1),yz.2))) :=
    hM.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  exact lintegral_prod _ hm.aemeasurable

/-- The complete actual tagged phase read `(X,Z,Vβ)` is the compact
Borel pushforward of one fixed genuine phase/Gaussian product.
No alternate row labels, law or conditional representative is used. -/
theorem actual (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep time : ℕ) (g₁ g₂ : ℝ) {w : ℝ} (hw : 10≤w) :
    let Λ := phaseLaw C.frame depth ξ history (jstep+1)
    let n := (paddedRows C.p (h+1) (Wn C.p h) g₁ g₂).length
    let a := paddedCoeff C.p (h+1) (Wn C.p h) g₁ g₂
    let b := observedColumn (VisitSubarrayCoordinates.spareCompletion a) (Fin.last n) (precisionGain w)
    let μ := rawLaw C.frame depth ξ history jstep (h+1) (Wn C.p h) time
      g₁ g₂ (paths C.p h) (fun _=>1) w
    μ.map (fun y : State d (n+1)=>(y.1,(readBlock 0 y.2,(lift b).adjoint y.2))) =
      push (p:=C.p) (h:=h) Λ (sampleLength (1/16) g₁ g₂) w := by
  intro Λ n a b μ
  let Y₀ := ArraySpace (n+1) d
  let φ : X×Y₀→O := fun y=>(y.1,(readBlock 0 y.2,(lift b).adjoint y.2))
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (jstep+1)).1
  have hφ : Measurable φ := measurable_fst.prodMk
    (((readBlock (d:=d) (0:Fin (n+1))).continuous.measurable.comp measurable_snd).prodMk
      ((lift b).adjoint.continuous.measurable.comp measurable_snd))
  apply Measure.ext_of_lintegral
  intro T hT
  have hRaw := VisitInitialEntropyRawFibre.actual C.frame depth hξ history jstep
    (h+1) (Wn C.p h) time C.p1 g₁ g₂ (paths C.p h) (paths_inj C.p h)
    (fun _=>1) (fun _=>by norm_num) (fun _=>by norm_num) hw (T ∘ φ) (hT.comp hφ)
  have ha : VisitReducedArrayGainGeometry.reduced a (fun _=>1)=a := by
    funext i
    change (1:ℝ)*a i=a i
    exact one_mul _
  dsimp only at hRaw
  rw [show VisitReducedArrayGainGeometry.reduced
    (paddedCoeff C.p (h+1) (Wn C.p h) g₁ g₂) (fun _=>1)=a from ha] at hRaw
  change (∫⁻y,T (φ y) ∂μ)=∫⁻x,∫⁻y,T (φ (x,y))
    ∂(sourceRetainedJoint (Λ.condKernel x) (lift (d:=d) b) (precisionGain w)).fst ∂Λ.fst at hRaw
  have hs := VisitGaussianDirection.sampleLength_small g₁ g₂
  rw [lintegral_map hT hφ,hRaw,lintegral_push (p:=C.p) (h:=h) Λ C.p1 _ _ hs hw T hT]
  apply lintegral_congr
  intro x
  have he := VisitEdropInitialPairMarginal.actual (d:=d) (h:=h) C.p1 (Λ.condKernel x) g₁ g₂ hw
  dsimp only at he
  unfold VisitEdropInitialPairMarginal.read at he
  rw [he]
  have hM : Measurable (fun z : X×X=>T (x,z)) := hT.comp (measurable_const.prodMk measurable_id)
  have hF : Measurable (fun y : Y₀=>(readBlock 0 y,(lift b).adjoint y)) :=
    (readBlock (d:=d) (0:Fin (n+1))).continuous.measurable.prodMk (lift b).adjoint.continuous.measurable
  exact (lintegral_map hM hF).symm

end
end ColdStartV13.VisitEdropInitialCompactPhase
#print axioms ColdStartV13.VisitEdropInitialCompactPhase.lintegral_push
#print axioms ColdStartV13.VisitEdropInitialCompactPhase.actual
