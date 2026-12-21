import ColdStartV13.V0903TimeTwoNoise
import ColdStartV13.V0903EndpointNoise
import ColdStartV13.V0903PhysicalD2
import ColdStartV13.VisitEdropNativePreNoiseLaw
import ColdStartV13.KineticSourcePhaseClock

namespace ColdStartV13.V0903PhysicalNextLaw
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning (Space lift adjoint_apply_coord)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitTerminalFullArrayPack (M)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitTerminalAllLabels (size)
open ColdStartV13.VisitTerminalPaddedFrame (act ncol init gs axread)
open ColdStartV13.VisitTerminalFrozenSide (slot side Z erase)
open ColdStartV13.VisitTerminalOriginalRead (bank col read_col)
open ColdStartV13.VisitEdropActualNoiseLayout (Body)
open ColdStartV13.VisitEdropActualNoiseColumn (nativeAxis axis_body)
open ColdStartV13.VisitEdropNativeImpulseMap (projection chartMap projection_measurable)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.VisitSparePhysical (basis basis_adjoint)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0903PhysicalD2 (shear)
open ColdStartV13.V0903SampledOU (draw)
open ColdStartV13.ComparisonMomentStep (noisyPhase)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.KineticSourcePhaseClock (actualShiftedPhase)
noncomputable section
variable {p h m d : ℕ}
local notation "X" => Space d

def coeff (p h : ℕ) (g₁ g₂ : ℝ) (j : Body p h) : ℝ :=
  let e := paddedRows_length p (h+1) (size p h) g₁ g₂
  paddedCoeff p (h+1) (size p h) g₁ g₂ (j.cast e.symm)

def rootRow (p h : ℕ) : Body p h :=
  ⟨0,by have : 0<physicalCount p h := Nat.zero_lt_succ _; omega⟩

private theorem sc_cast {l k : ℕ} (a : Fin l→ℝ) (h : l=k) :
    spareCompletion (fun j=>a (j.cast h.symm))=
      fun i=>spareCompletion a (i.cast (congrArg (·+1) h).symm) := by
  subst k
  rfl

theorem axis (g₁ g₂ : ℝ) : spareCompletion (coeff p h g₁ g₂)=nativeAxis p h g₁ g₂ :=
  sc_cast _ (paddedRows_length p (h+1) (size p h) g₁ g₂)

/-- The abstract active row on the padded bank is the *same* linear read
of the old array, and never uses G₀. -/
theorem active (η : Fin m→ℝ) (z : Z m d) :
    slot (act η) z=(lift (spareCompletion η)).adjoint z.1.2 := V0903TimeTwoNoise.active η z

/-- The actual pre-noise point with the same independent position Gaussian;
there is no resampling of the full array between the two reads. -/
theorem point (g₁ g₂ : ℝ) (z : State d (M p h)×X) :
    let η := coeff p h g₁ g₂
    let i := rootRow p h
    (((shear (1/2)) (side (ncol η i) z),slot (act η) z) : X×X)=
      ((projection g₁ g₂ z.1).1+(sampleLength (1/16) g₁ g₂/2) • z.2,(projection g₁ g₂ z.1).2) := by
  intro η i
  let s := sampleLength (1/16) g₁ g₂
  let v := (lift (d:=d) (nativeAxis p h g₁ g₂)).adjoint z.1.2
  let j := VisitTerminalAllLabels.slot (p:=p) (h:=h) none
  let a := (lift (d:=d) (basis j)).adjoint z.1.2
  have he : slot (act η) z=v := (active η z).trans (congrArg (fun t=>(lift t).adjoint z.1.2) (axis g₁ g₂))
  have hc : η i=s := paddedCoeff_initial p (h+1) (size p h) g₁ g₂
  have hinit : bank _ _ (z,0) (init i)=a := by
    rw [show init i=VisitTerminalPaddedFrame.ax (some i.castSucc) from rfl,read_col]
    ext k
    exact (basis_adjoint j z.1.2 k).symm
  have hgs : bank _ _ (z,0) (gs _)=z.2 := read_col none (z,0)
  have hn : slot (ncol η i) z=s • (v+z.2)-a := by
    rw [←erase z (0:X),ncol,map_sub,map_smul,map_add,hinit,hgs,erase,he,hc]
  apply Prod.ext
  · change z.1.1+(1/2:ℝ) • (slot (ncol η i) z)=z.1.1+(s/2) • v-(1/2:ℝ) • a+(s/2) • z.2
    rw [hn,smul_sub,smul_smul,smul_add,show (1/2:ℝ)*s=s/2 from by ring]
    abel
  · exact he

private theorem chart_prob (D : Data d) (hh : h≤D.k) (ξ : ℝ) (hist : ℕ→ℝ×ℝ)
    (step time : ℕ) (g₁ g₂ : ℝ) :
    IsProbabilityMeasure ((VisitEdropNativeLawInput.source (h:=h) D.frame ξ hist step time g₁ g₂).map
      (chartMap D.frame g₁ g₂)) := by
  let ν := VisitEdropNativeLawInput.source (h:=h) D.frame ξ hist step time g₁ g₂
  let : IsProbabilityMeasure ν := VisitEdropNativeLawInput.probability D.frame ξ hist step time g₁ g₂
  have hμ := VisitEdropNativeLawInput.moment (h:=h) D.frame ξ hist step time g₁ g₂
  have mc := VisitEdropActualPreNoiseMeasurable.chart D hh g₁ g₂ ν hμ
  exact (Measure.isProbabilityMeasure_map_iff mc.aemeasurable).2 (inferInstance : IsProbabilityMeasure ν)

/-- Old joint position-momentum law before the new OU observation, including
the exact named phase in the scheduled comparison. -/
theorem prior (D : Data d) (hh : h≤D.k) (ξ : ℝ) (hist : ℕ→ℝ×ℝ) (step time : ℕ) :
    let g := hist (step+1)
    let η := coeff D.p h g.1 g.2
    let i := rootRow D.p h
    let b := ScheduledComparisonLaw.length g.1 g.2
    let μ := (VisitEdropNativeLawInput.source (h:=h) D.frame ξ hist step time g.1 g.2).map (chartMap D.frame g.1 g.2)
    let B := μ.prod (stdGaussian X)
    B.map (fun z=>(shear (1/2) (side (ncol η i) z),slot (act η) z)) =
      noisyPhase (actualShiftedPhase D.frame h ξ hist (step+1)) b 0 := by
  intro g η i b μ B
  let : IsProbabilityMeasure μ := chart_prob D hh ξ hist step time g.1 g.2
  let γ := stdGaussian X
  let Q := actualShiftedPhase D.frame h ξ hist (step+1)
  let prior₀ := (projection g.1 g.2 : State d (M D.p h)→X×X)
  have mπ : Measurable prior₀ := projection_measurable _ _
  have hπ : μ.map prior₀=Q := by
    exact (VisitEdropNativeImpulseMap.formula (h:=h) D ξ hist step time g.1 g.2).symm.trans
      ((VisitEdropNativePreNoiseLaw.actual D hh ξ hist step time g.1 g.2).trans
        (VisitEdropCurrentKernelRead.current D.frame h ξ (step+1) hist g.1 g.2))
  have hb : sampleLength (1/16) g.1 g.2/2=b := by dsimp [b,ScheduledComparisonLaw.length]; ring
  have eq : Q.prod γ=B.map (Prod.map prior₀ id) := by
    rw [←hπ]
    simpa only [Measure.map_id] using Measure.map_prod_map μ γ mπ measurable_id
  let k : (X×X)×X→X×X := fun z=>(z.1.1+b • z.2,z.1.2)
  have mk : Measurable k := (measurable_fst.fst.add (measurable_snd.const_smul b)).prodMk measurable_fst.snd
  rw [V0903EndpointNoise.zero,eq,Measure.map_map mk (mπ.prodMap measurable_id)]
  apply congrArg (fun f=>B.map f)
  funext z
  exact (point g.1 g.2 z).trans (by rw [hb]; rfl)

/-- The observed joint law in the second entropy loss is literally the
law used by the scheduled pre-refresh pairing, not just its first marginal. -/
theorem actual (D : Data d) (hh : h≤D.k) (ξ : ℝ) (hist : ℕ→ℝ×ℝ) (step time : ℕ) (β : ℝ) :
    let g := hist (step+1)
    let η := coeff D.p h g.1 g.2
    let i := rootRow D.p h
    let b := ScheduledComparisonLaw.length g.1 g.2
    let μ := (VisitEdropNativeLawInput.source (h:=h) D.frame ξ hist step time g.1 g.2).map (chartMap D.frame g.1 g.2)
    let B := μ.prod (stdGaussian X)
    draw B (shear (1/2) ∘ side (ncol η i)) (slot (act η)) β=
      momentumObservedLaw (noisyPhase (actualShiftedPhase D.frame h ξ hist (step+1)) b 0) β (Real.sqrt (1-β^2)) := by
  intro g η i b μ B
  let : IsProbabilityMeasure μ := chart_prob D hh ξ hist step time g.1 g.2
  let : IsProbabilityMeasure B := inferInstanceAs (IsProbabilityMeasure (μ.prod (stdGaussian X)))
  let γ := stdGaussian X
  let f := fun z : Z (physicalCount D.p h+size D.p h) d=>(shear (1/2) (side (ncol η i) z),slot (act η) z)
  have mf : Measurable f := ((shear _).continuous.measurable.comp (side _).continuous.measurable).prodMk (slot _).continuous.measurable
  have hF := prior D hh ξ hist step time
  change B.map f=_ at hF
  have mO : Measurable (VisitObservedPhaseWhite.observeMomentum (E:=X) β (Real.sqrt (1-β^2))) := by
    unfold VisitObservedPhaseWhite.observeMomentum; fun_prop
  rw [←hF,momentumObservedLaw,show (B.map f).prod γ=(B.prod γ).map (Prod.map f id) from by
    simpa only [Measure.map_id] using Measure.map_prod_map B γ mf measurable_id,Measure.map_map mO (mf.prodMap measurable_id)]
  rfl

end
end ColdStartV13.V0903PhysicalNextLaw
#print axioms ColdStartV13.V0903PhysicalNextLaw.actual
