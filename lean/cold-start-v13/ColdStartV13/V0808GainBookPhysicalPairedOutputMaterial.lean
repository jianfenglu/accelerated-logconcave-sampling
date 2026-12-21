import ColdStartV13.V0808GainBookPairedPhysicalRead
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainLiteralLocalBookAddress
import ColdStartV13.V0808GainBookSelectedStep
import ColdStartV13.V0808GainBookPairedFixedOutput
import ColdStartV13.V0808GainBookCenter

/-! Exact original same-Book paired position-defect/array payment.
Change only the terminal readout to keep its nonnegative position
square. Selected rows, clocks, original measured law and tariffs are
identical to the scalar lag proof. -/
namespace ColdStartV13.V0808GainBookPhysicalPairedOutputMaterial
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitTriangularTrace (Tape extend tape_extend_jets)
open ColdStartV13.VisitStackScaledPath (Program center)
open ColdStartV13.VisitStackNativeFibreChart (center_smooth)
open ColdStartV13.VisitTraceExtension (parallelChart_jets)
open ColdStartV13.VisitNativeTraceRead (pack_fill)
open ColdStartV13.V0808GainB2WholeTable.Radius (physicalRadius bounds)
open ColdStartV13.V0808GainB2WholeTableCharge (tagged_radius)
open ColdStartV13.VisitStackProgramRoutes (unpack packed_chart_split)
open ColdStartV13.VisitStackProgramRegularity (observedArray)
open ColdStartV13.VisitStackProgramLinearRoutes (Center center_eq)
open ColdStartV13.GaussianObservationTwo (noiseScale)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackOriginalTaggedEndpoint (TaggedEndpoint)
open ColdStartV13.VisitStackAuxiliaryFullLabels (N M key key_injective)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitNativeChronologicalBridge (assignedRadius assignedRadius_pos)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitGrid (time tilt time_one out_coords out_copy)
open ColdStartV13.VisitShift (radial endpoint)
open ColdStartV13.VisitAncestralStack (rayAt rayPath_rayAt)
open ColdStartV13.VisitLocalActualRayEnvelope (rayPath)
open ColdStartV13.ComparisonTableTree (radius radius_bounds)
open ColdStartV13.ComparisonTableTree.Frame (nodePath)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.VisitStackScheduledReference (local_noise_scale)
open ColdStartV13.VisitCoefficientSourceAddresses (output output_at)
open ColdStartV13.VisitActualPathHessianPrice (pathRadius)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitActualAngularMixed (Z)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitNativeArrayBilinear (G)
open ColdStartV13.GibbsCurvature (gibbs scaledPotential scaled_integrable gibbs_integrable_of_mode gibbs_probability)
open ColdStartV13.V0808GainPhysicalSlots (fullSlots rows_nodup atNode)
open ColdStartV13.VisitCoefficientLocalPiolaChart (times)
open ColdStartV13.VisitLocalLagTableEnergy (gain)
open ColdStartV13.V0808GainBookTrueWordPay (τ)
open ColdStartV13.V0808GainBookTrueBank (S)
open ColdStartV13.V0808GainLiteralLocalAddress (box)
open ColdStartV13.V0808GainLiteralLocalBookAddress (LocalMaterial)
open ColdStartV13.VisitStackFullSourceLaw (rawLog)
open ColdStartV13.VisitStackOriginalWeightedScore (dx)
open scoped ENNReal BigOperators ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "B" => X×X
private def paidPrior (C : Data d) : Measure X := gibbs (scaledPotential C.U C.a)

theorem actual (C : Data d) (H : C.H=h+1) (hh : h≤C.k) (w : N C.p h)
    {t : ℝ} (_ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ)
    (hE : LocalMaterial C H w u none E c) :
    let i := root C w
    let a := branch C H w
    let l := List.ofFn a.2
    let hl : l.length<h := by
      rw [List.length_ofFn]
      exact w.property.1
    let _s₀ := fullSlots i.val i.property (i.val::l) (Nat.succ_le_of_lt hl)
    let cl := V0808GainBookAncestorClock.withCurrent C l (fun _ _=>u i a)
    let D := (lift (d:=d) c).adjoint
    let ρ := pathRadius (C.w t u (output C i a)).d
    let v := u i a
    ∃ (R : Radii (l.length+1)) (P : Program X (l.length+1)) (θ : X→B≃ᵐB),
      let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
      TaggedEndpoint (depth:=h) C.frame i.val l R P ∧
      (∀ x z,θ x z=z+ColdStartV13.VisitFreshLiteralPair.correction C.frame hr.1 hr.2
        (times true v) x z) ∧
      ∀ {s p : ℝ},s∈Icc (0:ℝ) (1/16) → 10≤p →
      ∀ (k : Joint X→ℝ),ContDiff ℝ 2 k → (∀ z,0<k z) →
      (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
        (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
      let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
      let L := fun y=>Real.log (ColdStartV13.VisitChartContinuity.obs E (raw k b) y/ref (paidPrior C) (ρ^2) D y)
      let Δ := scale (d:=d) (physicalRadius C.q) (fun k=>(bounds C.frame k).1.ne')
      let Γ := observed Λ ζ s p H E
      (∫⁻ y,ENNReal.ofReal (‖dx (fderiv ℝ L y-fderiv ℝ (rawLog (paidPrior C) (raw k b)) (E.symm y))‖^2+
        ‖Δ.symm (G L y-lift b (Z k b E y))‖^2)∂Γ)≤
        ENNReal.ofReal (C.q⁻¹^11)*S C H cl (τ C i.val) Λ ζ s p := by
  intro i a l hl s₀ cl D ρ v
  let b := box C H w u none
  obtain ⟨e,hChart,hTape,hAffine⟩ := hE
  obtain ⟨R,P,e₀,j,θ,he,hNative,hWord,hL,hChart₀,hParent,hθ,hF,hI,he₀,heI,hB,hWeights,hBook⟩ :=
    V0808GainBookSelectedStep.actual C i.val l b e hTape (paidPrior C)
  let r := radius C.q i.val l
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let g₁ := gain true C.q
  let g₂ : ℝ := 0
  have hG₁ : time C.p (C.q^2) b.2.1=g₁ := time_one _ _
  have hG₂ : tilt (C.q^2) C.L b.2.2=g₂ := by
    change tilt (C.q^2) C.L (1/2)=0
    simp only [tilt,sub_self,mul_zero]
  rw [hG₁,hG₂] at hWeights hAffine
  let R' := R.append r hr.1
  let P' := Program.block P (r*g₁) (r*g₂) (fun z=>θ z.1 z.2)
  have hTag' : TaggedEndpoint (depth:=h) C.frame i.val l R' P' := by
    refine .append hL r hr.1 _ _ _ rfl ?_
    intro g h z
    have h0 := hParent g h z
    rw [hChart₀] at h0
    let A := unpack (ColdStartV13.VisitAncestralStack.rawTrace g h i.val z l)
    have hRoot : VisitStackProgramRoutes.pack z.1.1 A =
        VisitAncestralStack.rawTrace g h i.val z l :=
      VisitMeanForceAncestralRead.rawTrace_pack g h i.val z l
    have hObs : VisitStackScaledPath.chart P (VisitStackProgramRoutes.pack z.1.1 A) =
        VisitStackProgramRoutes.pack z.1.1 (observedArray P (z.1.1,A)) :=
      packed_chart_split P z.1.1 A
    change Center P (z.1.1,observedArray P (z.1.1,A))=_
    rw [center_eq,←hObs,hRoot]
    exact h0
  have hD := V0808GainBookCenter.exact C i.val hL (r*g₁) (r*g₂) (fun z=>θ z.1 z.2) s₀ D hAffine
  have hρ : r*noiseScale g₁ g₂=ρ := by
    rw [local_noise_scale]
    rw [show ρ=r*C.q^2 from (output_at C t u i a 0 0).1]
    apply congrArg (fun z : ℝ=>r*z)
    have hCoords := out_coords C.p1 i.val (C.q^2) (C.L:ℝ)
    have hCopy := (out_copy C.p1 i.val (sq_pos_of_pos C.frame.q_pos) C.frame.q_ceil (C.L:ℝ)).1
    rwa [ColdStartV13.VisitGrid.scale,hCoords.1,hCoords.2] at hCopy
  refine ⟨R',P',θ,hTag',hθ,?_⟩
  intro s p hs hp k hk hkP hLaw b' L Δ Γ
  have hFixed := V0808GainBookPairedFixedOutput.actual C H hh i.val i.val i.property l hl v
    Λ ζ hs hp k hk hkP hLaw R P e₀ j hWord he₀ heI (hParent 0 0) θ hF hI hθ hWeights D hD
  have hfit : VisitStackFullSourceLaw.fitted s₀ (rows_nodup _ _ _ _) e = E := hChart.symm
  rw [←he,hfit,hρ] at hFixed
  let hs₀ := rows_nodup i.val i.property (i.val::l) (Nat.succ_le_of_lt hl)
  have hE₀ : ContDiff ℝ 3 e ∧ ContDiff ℝ 3 e.symm := by
    rw [he]
    exact tape_extend_jets e₀ (center P) (fun x=>(θ x).toEquiv) he₀ heI (center_smooth P) hF hI
  have hEI : ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm := by
    rw [hChart]
    exact parallelChart_jets s₀.pack s₀.fill (pack_fill s₀ hs₀) e hE₀.1 hE₀.2
  have hρ₀ : 0<ρ := by
    rw [show ρ=r*C.q^2 from (output_at C t u i a 0 0).1]
    exact mul_pos hr.1 (sq_pos_of_pos C.frame.q_pos)
  let : IsProbabilityMeasure (paidPrior C) :=
    gibbs_probability (scaled_integrable C.pars.1
      (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk))
        C.hsc C.hU.continuous C.x₀ C.hmode))
  have hRead := V0808GainBookPairedPhysicalRead.actual (paidPrior C) (sq_pos_of_pos hρ₀)
    s₀ hs₀ R' P' e D hD (physicalRadius C.q) (fun a=>(bounds C.frame a).1.ne')
    (tagged_radius (k:=i.val) i.property hTag' (Nat.succ_le_of_lt hl)) k hk hkP b' E hChart hEI.1 hEI.2 Γ
  exact hRead.trans_le hFixed

#assert_standard_axioms ColdStartV13.V0808GainBookPhysicalPairedOutputMaterial.actual
end
end ColdStartV13.V0808GainBookPhysicalPairedOutputMaterial
