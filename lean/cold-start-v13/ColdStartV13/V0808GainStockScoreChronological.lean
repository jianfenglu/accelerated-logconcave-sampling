import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0806SignedScoreOmega
import ColdStartV13.V0806OutputScoreOmega
import ColdStartV13.V0808GainStockScoreBridge
import ColdStartV13.V0808GainStockScoreAv
import ColdStartV13.V0808GainPhysicalDiagonalJoin

/-! Original signed and positive-entering V08.08 gain residuals,
paid by V08.06 on the exact same glued chart, source and reduction. -/
namespace ColdStartV13.V0808GainStockScoreChronological
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M N)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitNativeTraceRead (Slots)
open ColdStartV13.VisitTriangularTrace (Tape)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackScaledPath (Program center)
open ColdStartV13.VisitStackFullSourceLaw (fitted)
open ColdStartV13.VisitNativeChronologicalBridge (label assignedRadius_at)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.V0808GainB2WholeTable.Radius (physicalRadius bounds)
open ColdStartV13.VisitGrid (Clock Cube outIndex time tilt)
open ColdStartV13.VisitLocalReadoutGrowth (UBox)
open ColdStartV13.ComparisonTableTree (radius radius_output)
open ColdStartV13.VisitLocalLagTableEnergy (gain)
open ColdStartV13.GaussianObservationTwo (noiseScale)
open ColdStartV13.VisitStackScheduledReference (local_noise_scale)
open ColdStartV13.VisitStackAuxiliaryBareGridPoint (pairG₁ pairG₂)
open ColdStartV13.VisitCoefficientLocalPiolaChart (times)
open ColdStartV13.V0808GainLiteralLocalAddress (box)
open ColdStartV13.V0808GainLiteralLocalBookAddress (LocalMaterial)
open ColdStartV13.V0808GainLiteralEnteringBook (EnteringMaterial)
open ColdStartV13.VisitActualPathHessianPrice (pathRadius)
open ColdStartV13.VisitCoefficientSourceAddresses (grid grid_at prefixAddr prefix_at)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.VisitNativeArrayBilinear (G)
open ColdStartV13.VisitActualAngularMixed (Z)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.GibbsCurvature
open ColdStartV13.VisitTerminalAllMarkOmega (charge budget)
open ColdStartV13.VisitTerminalNativeTail (Kex)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.V0808GainStockScoreAv (Both)
open scoped ContDiff ENNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
private def thermal (C : Data d) : Measure (Space d) :=
  gibbs (scaledPotential C.U C.a)

private def noiseAt (C : Data d) (i : Clock C.p) (l : List (Clock C.p)) (B : UBox) : ℝ :=
  radius C.q i l*noiseScale (time C.p (C.q^2) B.2.1) (tilt (C.q^2) C.L B.2.2)

private theorem noiseAt_pos (C : Data d) (i : Clock C.p) (l : List (Clock C.p)) (B : UBox) :
    0 < noiseAt C i l B :=
  (V0806PhysicalHeatSplit.signed C.frame.q_pos C.frame.q_ceil C.frame.L_floor C.p1
    i l B.2.1 B.2.2).2.1

private theorem noiseAt_cube (C : Data d) (i : Clock C.p) (l : List (Clock C.p)) (j : Cube C.p) :
    noiseAt C i l (VisitLocalActualRayEnvelope.boxNode j)=
      radius C.q i l*VisitGrid.scale C.p (C.q^2) C.L j := by
  exact congrArg (fun x : ℝ=>radius C.q i l*x)
    (local_noise_scale (VisitGrid.tAt C.p (C.q^2) j) (VisitGrid.θAt C.p (C.q^2) C.L j))

def profile (C : Data d) (H : C.H=h+1) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ) (ρ : ℝ)
    (k : ℝ→Joint X→ℝ) (s p : ℝ) : ℝ≥0∞ :=
  let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
  let L := fun y=>Real.log (obs E (raw (k p) b) y/ref (thermal C) (ρ^2) (lift c).adjoint y)
  let Δ := scale (d:=d) (physicalRadius C.q) (fun i=>(bounds C.frame i).1.ne')
  ∫⁻y,ENNReal.ofReal (‖Δ.symm (G L y-lift b (Z (k p) b E y))‖^2)∂observed Λ ζ s p H E

/-- Fixed length and precision: same canonical likelihood, affine
center, inverse radius and measure, including unused coordinates. -/
theorem profile_le (C : Data d) (H : C.H=h+1) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) {n : ℕ}
    (R : Radii n) (P : Program X n) (s₀ : Slots (M C.p h) n) (hs₀ : s₀.rows.Nodup)
    (e : Tape X n≃Tape X n) (c : Fin (M C.p h)→ℝ) (ρ : ℝ) (hρ : 0<ρ)
    (hE : ContDiff ℝ 3 (fitted s₀ hs₀ e)) (hI : ContDiff ℝ 3 (fitted s₀ hs₀ e).symm)
    (hCenter : ∀y : State d (M C.p h),center P (s₀.pack y)=y.1+(lift c).adjoint y.2)
    (hRad : ∀j,physicalRadius C.q (label s₀ j)=VisitNativeChronologicalBridge.relativeRadius R j)
    (k : ℝ→Joint X→ℝ) (s p : ℝ)
    (hk : ContDiff ℝ 2 (k p)) (hkP : ∀z,0<k p z) :
    let E := fitted s₀ hs₀ e
    let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
    profile C H Λ ζ E c ρ k s p≤
      ∫⁻y,V0806ObservedPhysicalScores.cost (thermal C) R P ρ s₀ hs₀ e (raw (k p) b) y
        ∂observed Λ ζ s p H E := by
  intro E b
  let _ : IsProbabilityMeasure (thermal C) := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk))
      C.hsc C.hU.continuous C.x₀ C.hmode))
  unfold profile
  apply lintegral_mono
  intro y
  let Dphys := scale (n:=M C.p h) (d:=d) (physicalRadius C.q) (fun i=>(bounds C.frame i).1.ne')
  let Dbook := scale (d:=d) (VisitNativeChronologicalBridge.assignedRadius s₀ R)
    (fun i=>(VisitNativeChronologicalBridge.assignedRadius_pos s₀ R i).ne')
  let logRatio : State d (M C.p h)→ℝ :=
    fun x=>Real.log (obs E (raw (k p) b) x/ref (thermal C) (ρ^2) (lift c).adjoint x)
  let residual : ArraySpace (M C.p h) d := G logRatio y-lift b (Z (k p) b E y)
  let square : ArraySpace (M C.p h) d→ℝ≥0∞ := fun z=>ENNReal.ofReal (‖z‖^2)
  let cost : ℝ≥0∞ := V0806ObservedPhysicalScores.cost (thermal C) R P ρ s₀ hs₀ e (raw (k p) b) y
  change square (Dphys.symm residual) ≤ cost
  have hDiag : Dphys.symm residual=Dbook.symm residual :=
    (V0808GainPhysicalDiagonalJoin.actual (thermal C) (sq_pos_of_pos hρ)
      s₀ hs₀ R P e (lift c).adjoint hCenter (physicalRadius C.q)
      (fun i=>(bounds C.frame i).1.ne') hRad (k p) hk hkP b b y hE hI).1
  have hSquare : square (Dphys.symm residual)=square (Dbook.symm residual) :=
    congrArg square hDiag
  have hPay : square (Dbook.symm residual) ≤ cost :=
    V0808GainStockScoreBridge.lag_le_cost (thermal C) R P ρ hρ s₀ hs₀ e
      (lift c).adjoint hCenter hE hI (k p) hk hkP b y
  exact Eq.mpr (congrArg (fun q : ℝ≥0∞=>q≤cost) hSquare) hPay

def Admissible (Λ : Measure (X×X)) (k : ℝ→Joint X→ℝ) : Prop :=
  ∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
  (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
    (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (Space d))) (k p)

theorem signed : ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A →
    let h := C.H-1
    ∀(H : C.H=h+1) (w : N C.p h) (u : C.ClockChoice) (node : Cube C.p)
      (t : ℝ) (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ),
    LocalMaterial C H w u (some node) E c → ContDiff ℝ 3 E → ContDiff ℝ 3 E.symm →
    ∀ (step : ℕ) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
      (ν : Measure (Space d)) [IsProbabilityMeasure ν],
    klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    ∀ (I : ℝ≥0∞) (ζ : Reduction C.p C.H) (k : ℝ→Joint (Space d)→ℝ),Admissible Λ k →
    let ρ := pathRadius (C.w t u (grid C (root C w) (branch C H w) node)).d
    Both C step Λ ν I (V0806BookSharpCaps.sharp C.q⁻¹) (profile C H Λ ζ E c ρ k) := by
  obtain ⟨A,hA⟩ := V0806SignedScoreOmega.actual
  refine ⟨A,?_⟩
  intro d C hMin h H w u node t E c hMat hE hI step Λ iΛ ν iν hKL I ζ k hk ρ
  let i := root C w
  let a := branch C H w
  let l := List.ofFn a.2
  have hlEq : l.length=w.val.1.val := List.length_ofFn
  have hl : l.length+1≤h := by
    rw [hlEq]
    exact Nat.succ_le_of_lt w.property.1
  let v := u i a
  let B := box C H w u (some node)
  let r := radius C.q i.val l
  let ρ₀ := r*noiseScale (pairG₁ C.q (some node)) (pairG₂ C.q C.L (some node))
  have hNoise : ρ₀=noiseAt C i.val l B := rfl
  have hRho : ρ₀=ρ :=
    hNoise.trans ((noiseAt_cube C i.val l node).trans (grid_at C t u i a node 0 0).1.symm)
  obtain ⟨R,P,e,hRead,hPin,_,_,hPaid⟩ := hA C hMin H i.val i.val i.property l hl (some node) v
  change V0806ScoreSelector.Pinned C h i.val l B R P e at hPin
  have hRead' : V0808GainStockChartIdentity.Read C i.val l hl B e := hRead
  have he := V0808GainStockScoreBridge.local_chart C H w u (some node) E c hMat e hRead'
  let slots := VisitStackAuxiliaryFullChronology.fullSlots i.val i.property (i.val::l) hl
  let hSlots := VisitStackAuxiliaryFullChronology.rows_nodup i.val i.property (i.val::l) hl
  obtain ⟨_,_,_,hAffine⟩ := hMat
  have hCenter := V0808GainStockScoreBridge.pinned_center C i.val i.val i.property l hl B R P e hPin
    (lift c).adjoint (fun y=>by
      rw [←V0808GainStockScoreBridge.slots]
      exact hAffine y)
  have hRad (j) : physicalRadius C.q (label slots j)=VisitNativeChronologicalBridge.relativeRadius R j := by
    exact (V0808GainStockScoreBridge.pinned_radius C i.val i.val i.property l hl B R P e hPin j).symm.trans
      (assignedRadius_at slots hSlots R j)
  have hRadius : 0<ρ₀ := lt_of_lt_of_eq (noiseAt_pos C i.val l B) hNoise.symm
  obtain ⟨_,hΩ,hTail,_⟩ := hPaid step Λ ν hKL I ζ 0 0 k hk
  have hSame : profile C H Λ ζ E c ρ k=profile C H Λ ζ (fitted slots hSlots e) c ρ₀ k :=
    congrArg₂ (fun (Q : State d (M C.p h)≃State d (M C.p h)) (r₀ : ℝ)=>
      profile C H Λ ζ Q c r₀ k) he hRho.symm
  rw [hSame]
  refine V0808GainStockScoreAv.from_stock C step Λ ν I _ _ _ _ ?_ hΩ hTail
    (V0808GainStockScoreAv.signed_rough C)
  intro s _ p hp
  exact profile_le C H Λ ζ R P slots hSlots e c ρ₀ hRadius (he ▸ hE)
    (he ▸ hI) hCenter hRad k s p (hk p hp).1 (hk p hp).2.1

theorem entering : ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A →
    let h := C.H-1
    ∀(H : C.H=h+1) (w : N C.p h) (u : C.ClockChoice)
      (t : ℝ) (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ),
    EnteringMaterial C H w E c → ContDiff ℝ 3 E → ContDiff ℝ 3 E.symm →
    ∀ (step : ℕ) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
      (ν : Measure (Space d)) [IsProbabilityMeasure ν],
    klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    ∀ (I : ℝ≥0∞) (ζ : Reduction C.p C.H) (k : ℝ→Joint (Space d)→ℝ),Admissible Λ k →
    let ρ := pathRadius (C.w t u (prefixAddr C (root C w) (branch C H w))).d
    Both C step Λ ν I (ENNReal.ofReal (C.q⁻¹^12)*charge C.q) (profile C H Λ ζ E c ρ k) := by
  obtain ⟨A,hA⟩ := V0806OutputScoreOmega.actual
  refine ⟨A,?_⟩
  intro d C hMin h H w u t E c hMat hE hI step Λ iΛ ν iν hKL I ζ k hk ρ
  let i := root C w
  let a := branch C H w
  obtain ⟨j,l,hPath,hl,e₀,hChart,hTape,hAffine⟩ := hMat
  let v := V0806BookSchedule.clock j
  let B := times true v
  have hB : B=VisitLocalActualRayEnvelope.boxNode (outIndex j) := V0806BookSchedule.clock_eq C.p1 j
  let r := radius C.q i.val l
  let ρ₀ := r*noiseScale (gain true C.q) 0
  have hg : time C.p (C.q^2) B.2.1=gain true C.q := VisitGrid.time_one _ _
  have hb : tilt (C.q^2) C.L B.2.2=0 := by simp [B,times,tilt]
  have hNoise : noiseAt C i.val l B=ρ₀ :=
    congrArg₂ (fun g b : ℝ=>r*noiseScale g b) hg hb
  have hj : ρ₀=radius C.q i.val (j::l) := calc
    _=noiseAt C i.val l B := hNoise.symm
    _=noiseAt C i.val l (VisitLocalActualRayEnvelope.boxNode (outIndex j)) :=
      congrArg (noiseAt C i.val l) hB
    _=r*VisitGrid.scale C.p (C.q^2) C.L (outIndex j) := noiseAt_cube C i.val l (outIndex j)
    _=_ := radius_output (L:=(C.L:ℝ)) C.frame.q_pos C.frame.q_ceil C.p1 i.val j l
  have hRho : ρ₀=ρ :=
    hj.trans ((congrArg (radius C.q i.val) hPath.symm).trans (prefix_at C t u i a 0 0).1.symm)
  obtain ⟨R,P,e,hRead,hPin,_,_,hPaid⟩ := hA C hMin H i.val i.val i.property l hl true v
  have hRead₁ : V0808GainStockChartIdentity.Read C i.val l hl B e := hRead
  have hRead₂ : V0808GainStockChartIdentity.Read C i.val l hl (VisitLocalActualRayEnvelope.boxNode (outIndex j)) e :=
    Eq.mp (congrArg (fun Q : UBox=>V0808GainStockChartIdentity.Read C i.val l hl Q e) hB) hRead₁
  have he := hChart.trans (V0808GainStockScoreBridge.chart_eq C i.val i.val i.property l hl
    (VisitLocalActualRayEnvelope.boxNode (outIndex j)) e₀ e hTape hRead₂)
  let slots := VisitStackAuxiliaryFullChronology.fullSlots i.val i.property (i.val::l) hl
  let hSlots := VisitStackAuxiliaryFullChronology.rows_nodup i.val i.property (i.val::l) hl
  have hCenter := V0808GainStockScoreBridge.pinned_center C i.val i.val i.property l hl B R P e hPin
    (lift c).adjoint (fun y=>by
      rw [←V0808GainStockScoreBridge.slots,hB]
      exact hAffine y)
  have hRad (j') : physicalRadius C.q (label slots j')=VisitNativeChronologicalBridge.relativeRadius R j' := by
    exact (V0808GainStockScoreBridge.pinned_radius C i.val i.val i.property l hl B R P e hPin j').symm.trans
      (assignedRadius_at slots hSlots R j')
  have hRadius : 0<ρ₀ := lt_of_lt_of_eq (noiseAt_pos C i.val l B) hNoise
  obtain ⟨_,hΩ,hTail,_⟩ := hPaid step Λ ν hKL I ζ 0 0 k hk
  have hSame : profile C H Λ ζ E c ρ k=profile C H Λ ζ (fitted slots hSlots e) c ρ₀ k :=
    congrArg₂ (fun (Q : State d (M C.p h)≃State d (M C.p h)) (r₀ : ℝ)=>
      profile C H Λ ζ Q c r₀ k) he hRho.symm
  rw [hSame]
  refine V0808GainStockScoreAv.from_stock C step Λ ν I _ _ _ _ ?_ hΩ hTail
    (V0808GainStockScoreAv.output_rough C)
  intro s _ p hp
  exact profile_le C H Λ ζ R P slots hSlots e c ρ₀ hRadius (he ▸ hE)
    (he ▸ hI) hCenter hRad k s p (hk p hp).1 (hk p hp).2.1

#assert_standard_axioms ColdStartV13.V0808GainStockScoreChronological.profile_le
#assert_standard_axioms ColdStartV13.V0808GainStockScoreChronological.signed
#assert_standard_axioms ColdStartV13.V0808GainStockScoreChronological.entering
end
end ColdStartV13.V0808GainStockScoreChronological
