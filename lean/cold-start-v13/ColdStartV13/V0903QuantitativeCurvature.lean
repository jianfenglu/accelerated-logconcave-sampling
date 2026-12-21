import ColdStartV13.V0903SelectedChart
import ColdStartV13.VisitGainTimeInitialTableScoreRead
import ColdStartV13.VisitStackAuxiliaryFixedLengthHstarPayoff
import ColdStartV13.VisitStackAuxiliaryFixedLengthNativeMark
import ColdStartV13.VisitStackAuxiliaryCompactCoefficientRoot
import ColdStartV13.VisitCoefficientIntegratedTable
import ColdStartV13.StandardAxiomAudit

namespace ColdStartV13.V0903QuantitativeCurvature
open Set MeasureTheory ProbabilityTheory
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction Total)
open VisitStackAuxiliaryFullLabels (slot M)
open VisitStackAuxiliaryFixedLengthObservedLaw (take)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitCoefficientInitialBareRows (end_block zslot)
open VisitGainTimeInitialWindowFields (render render_meas)
open VisitGainTimeInitialWindowCurvature (score score_meas)
open VisitInitialEntropyProductParams (Param β e)
open VisitRetainedArrayBayes (sourceRetainedJoint)
open VisitCoefficientSourceBochner (axis)
open VisitStackAuxiliaryTreeRestriction (select read_keep_root)
open VisitCoefficientSplitArray (keep)
open VisitActualPathHessianPrice (pathFrame pathRead pathPotential)
open VisitPositionHessianRoot (hessianRoot)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitObservedPhaseWhite (momentumObservedLaw)
open VisitSparePhysical (precisionGain basis)
open VisitJointPhaseWhite (Joint)
open VisitEdropNativeImpulseMap (chartMap)
open ComparisonPhysicalDraws (readBlock readBlock_apply)
open GibbsCurvature
open GaussianConvolution (smoothedPotential)
open RelativeDeBruijn (densityLaw)
open ClockSurvivalTablePrice (survivalMeasure)
open OuterTableColumns (bracketMeasure)
open VisitTerminalCharts (clip_eq)
open private cast_zero from ColdStartV13.VisitStackAuxiliaryCompactCoefficientRoot
open scoped ENNReal ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
def J (D : Data d) := smoothedPotential (gibbs (scaledPotential D.U D.a)) (Real.sqrt (1-(1/2:ℝ)^2))
def time : Icc (0:ℝ) (1/2) := ⟨1/2,by norm_num⟩

/-- On the real complete chart all the lower rearrangements leave the root read alone.
Thus the terminal position and heat reference in the full pairing are the same ones
priced by the genuine initial-clock element of the supremum at t=1/2. -/
theorem same_position (D : Data d) (H : D.H=h+1) (u : D.ClockChoice)
    (x : X) (y : ArraySpace (Total D.p D.H+1) d) :
    (chartMap D.frame 0 0 (take H (x,y))).1 =
      pathRead x (D.w (1/2) u none).d (D.obs (1/2) u none x) (keep y) := by
  let w := take (grid:=D.p) (d:=d) H (x,y)
  let r := lift (d:=d) (basis (slot (p:=D.p) (h:=h) none))
  let l := VisitImpulseNativeExactLocal.formula D.frame 0 0 w
  have rootRead := VisitImpulseNativeExactLocalReads.root D.frame 0 0 w
  have hY : l.1=x := rootRead.1
  have hR : r.adjoint l.2=r.adjoint w.2 := rootRead.2
  have hC : r.adjoint w.2=zslot D y := by
    have e : Total D.p D.H+1=Total D.p (h+1)+1 :=
      congrArg (fun j=>Total D.p j+1) H
    let y' : ArraySpace (Total D.p (h+1)+1) d := e ▸ y
    have h' := (read_keep_root (p:=D.p) (h:=h) y').trans (cast_zero e y)
    change _=zslot D y at h'
    rw [←h']
    ext j
    rw [VisitSparePhysical.basis_adjoint,readBlock_apply]
    rfl
  rw [VisitGainTimeInitialTableGeometry.address]
  change l.1+(1/2:ℝ) • InitialBlockCoordinates.initialBlock D.frame (l.1,r.adjoint l.2)=_
  rw [hY,hR,hC,end_block D.frame D.p1]
  rfl

def squared (D : Data d) (H : D.H=h+1) (C : State d (M D.p h)≃State d (M D.p h))
    (dJ : ContDiff ℝ 2 (J D)) (k : Joint X→ℝ) (ζ : Reduction D.p D.H) (s p : ℝ)
    (x : X) (y : ArraySpace (Total D.p D.H+1) d) :=
  let b := column (H ▸ ζ : Reduction D.p (h+1)) s p
  let z := C (take H (x,y))
  ENNReal.ofReal (‖hessianRoot (J D) dJ z.1 (observedMark k p b C z)‖^2)

/-- The original fixed-length mark identity, kept separate from the curvature conversion. -/
private theorem read_mark_ae (D : Data d) (H : D.H=h+1)
    (C : State d (M D.p h)≃State d (M D.p h)) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (ζ : Reduction D.p D.H)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) (k : Joint X→ℝ)
    (dk : ContDiff ℝ 2 k) (pk : ∀z,0<k z)
    (lk : (momentumObservedLaw Λ (precisionGain p) (Real.sqrt (1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k) :
    ∀ᵐ x ∂Λ.fst,∀ y : ArraySpace (Total D.p D.H+1) d,
      observedMark k p (column (H ▸ ζ : Reduction D.p (h+1)) s p) C (C (take H (x,y))) =
        VisitStackAuxiliaryFixedLengthHstarPayoff.readMark D (Λ.condKernel x) ζ s p y := by
  exact VisitStackAuxiliaryFixedLengthNativeMark.at_keep Λ D.p1 ζ H hs hp C k dk pk lk

/-- Only the two physical reads enter the squared norm.  No transport of the density or Hessian
proof is performed through either read equality. -/
private theorem squared_from_nativeMark (D : Data d) (H : D.H=h+1)
    (C : State d (M D.p h)≃State d (M D.p h)) (hc : ⇑C=chartMap D.frame 0 0)
    (dJ : ContDiff ℝ 2 (J D)) (k : Joint X→ℝ) (ζ : Reduction D.p D.H) (s p : ℝ)
    (u : D.ClockChoice) (x : X) (y : ArraySpace (Total D.p D.H+1) d) (v : X)
    (hv : observedMark k p (column (H ▸ ζ : Reduction D.p (h+1)) s p) C (C (take H (x,y)))=v) :
    squared D H C dJ k ζ s p x y =
      ENNReal.ofReal (‖hessianRoot (J D) dJ
        (pathRead x (D.w (1/2) u none).d (D.obs (1/2) u none x) (keep y)) v‖^2) := by
  have hx : (C (take H (x,y))).1=
      pathRead x (D.w (1/2) u none).d (D.obs (1/2) u none x) (keep y) := by
    rw [hc]; exact same_position D H u x y
  change ENNReal.ofReal (‖hessianRoot (J D) dJ (C (take H (x,y))).1
    (observedMark k p (column (H ▸ ζ : Reduction D.p (h+1)) s p) C (C (take H (x,y))))‖^2)=_
  exact congrArg₂ (fun (x' v' : X)=>ENNReal.ofReal (‖hessianRoot (J D) dJ x' v'‖^2)) hx hv

private theorem hessianRoot_congr {F G : X→ℝ} (eq : F=G)
    (dF : ContDiff ℝ 2 F) (dG : ContDiff ℝ 2 G) :
    hessianRoot F dF=hessianRoot G dG := by subst G; rfl

set_option maxHeartbeats 800000 in
/-- The smooth half-time potential and the initial-clock frame are exactly the same Hessian. -/
private theorem read_score_half (D : Data d) (dJ : ContDiff ℝ 2 (J D)) (u : D.ClockChoice)
    (s : ℝ) (x v : X) (y : ArraySpace (Total D.p D.H+1) d) :
    ENNReal.ofReal (‖hessianRoot (J D) dJ
      (pathRead x (D.w (1/2) u none).d (D.obs (1/2) u none x) (keep y)) v‖^2) =
    ENNReal.ofReal (‖score D (1/2,((s,x),(readBlock ((0:Fin (Total D.p D.H)).castSucc) y,v)))‖^2) := by
  let w := (D.w (1/2) u none).d
  let V := pathPotential D.U D.a w
  have hhalf : (1/2:ℝ)∈Icc (0:ℝ) (1/2) := ⟨by norm_num,le_rfl⟩
  have dV : ContDiff ℝ 2 V := D.reg hhalf u none
  have hV : V=J D := by
    unfold V pathPotential J
    rw [VisitGainTimeInitialTableGeometry.radius]
  have hz := VisitGainTimeInitialFrameSquare.actual D hhalf u s x v y
  change ENNReal.ofReal (‖hessianRoot (J D) dJ (pathRead x w (D.obs (1/2) u none x) (keep y)) v‖^2)=_
  rw [hessianRoot_congr hV.symm dJ dV]
  exact congrArg ENNReal.ofReal hz

set_option maxHeartbeats 1200000 in
/-- The definitional renderer, with the clipped length shared by the read and its tag. -/
private theorem render_half_clipped (D : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction D.p D.H) (s p : ℝ) (x : X) (y : ArraySpace (Total D.p D.H+1) d) :
    render D Λ ζ ((1/2,((s,x),p)),y) =
      (1/2,((VisitTerminalCharts.clip (1/16) s,x),
        (readBlock ((0:Fin (Total D.p D.H)).castSucc) y,
          VisitStackAuxiliaryFixedLengthHstarPayoff.readMark D (Λ.condKernel x) ζ
            (VisitTerminalCharts.clip (1/16) s) (max 10 p) y))) := rfl

/-- Rendering the same exact original tape at half time only unclamps its supported length. -/
private theorem render_half (D : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction D.p D.H) {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    (p : ℝ) (x : X) (y : ArraySpace (Total D.p D.H+1) d) :
    render D Λ ζ ((1/2,((s,x),p)),y) =
      (1/2,((s,x),(readBlock ((0:Fin (Total D.p D.H)).castSucc) y,
        VisitStackAuxiliaryFixedLengthHstarPayoff.readMark D (Λ.condKernel x) ζ s (max 10 p) y))) := by
  let F : ℝ→VisitGainTimeInitialDirectBorel.TestParam d := fun r=>
    (1/2,((r,x),(readBlock ((0:Fin (Total D.p D.H)).castSucc) y,
      VisitStackAuxiliaryFixedLengthHstarPayoff.readMark D (Λ.condKernel x) ζ r (max 10 p) y)))
  have hF : render D Λ ζ ((1/2,((s,x),p)),y)=F (VisitTerminalCharts.clip (1/16) s) :=
    render_half_clipped D Λ ζ s p x y
  exact hF.trans (congrArg F (clip_eq hs))

theorem row (D : Data d) (H : D.H=h+1) (C : State d (M D.p h)≃State d (M D.p h))
    (hc : ⇑C=chartMap D.frame 0 0) (dJ : ContDiff ℝ 2 (J D))
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction D.p D.H) (u : D.ClockChoice)
    {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (p : ℝ) (k : Joint X→ℝ)
    (dk : ContDiff ℝ 2 k) (pk : ∀z,0<k z)
    (lk : let v:=precisionGain (max 10 p)
      (momentumObservedLaw Λ v (Real.sqrt (1-v^2))).map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k) :
    ∀ᵐ x ∂Λ.fst,∀y,squared D H C dJ k ζ s (max 10 p) x y=
      ENNReal.ofReal (‖score D (render D Λ ζ ((1/2,((s,x),p)),y))‖^2) := by
  have hm := read_mark_ae D H C Λ ζ hs (le_max_left (10:ℝ) p) k dk pk lk
  filter_upwards [hm] with x hx
  intro y
  let v := VisitStackAuxiliaryFixedLengthHstarPayoff.readMark D (Λ.condKernel x) ζ s (max 10 p) y
  exact (squared_from_nativeMark D H C hc dJ k ζ s (max 10 p) u x y v (hx y)).trans
    ((read_score_half D dJ u s x v y).trans
      (congrArg (fun a=>ENNReal.ofReal (‖score D a‖^2)) (render_half D Λ ζ hs p x y)).symm)

/-- Only the canonical Borel tape is commuted across precision and x.
The selected family of likelihoods can be an arbitrary pointwise choice. -/
theorem at_length (D : Data d) (H : D.H=h+1) (C : State d (M D.p h)≃State d (M D.p h))
    (hc : ⇑C=chartMap D.frame 0 0) (dJ : ContDiff ℝ 2 (J D))
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction D.p D.H) (u : D.ClockChoice)
    (k : ℝ→Joint X→ℝ) (hk : ∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
      (momentumObservedLaw Λ (precisionGain p) (Real.sqrt (1-(precisionGain p)^2))).map (WithLp.toLp 2)=
        densityLaw (stdGaussian (Joint X)) (k p)) :
    let K := fun s p x=>let a : Param d:=((s,x),p)
      ∫⁻ y,squared D H C dJ (k (max 10 p)) ζ s (max 10 p) x y
        ∂(sourceRetainedJoint (Λ.condKernel x) (axis (β a) (e D ζ a)) (β a)).fst
    ∀s∈Icc (0:ℝ) (1/16),(∫⁻p,∫⁻x,K s p x ∂Λ.fst ∂bracketMeasure D.L)=D.Z time.2 u Λ ζ none s:=by
  intro K
  let _ : SFinite (bracketMeasure D.L) := by unfold bracketMeasure;infer_instance
  obtain ⟨κ,hκ,eκ⟩ := VisitGainTimeInitialRawKernel.actual D Λ ζ
  let : IsMarkovKernel κ := hκ
  let A := ArraySpace (Total D.p D.H+1) d
  let embed : Param d × A→VisitGainTimeInitialWindowMeasure.Tape D :=
    fun q=>((1/2,q.1),q.2)
  have mEmbed : Measurable embed :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  let F : Param d × A→ℝ≥0∞ :=
    fun q=>ENNReal.ofReal (‖score D (render D Λ ζ (embed q))‖^2)
  have mF : Measurable F :=
    (((score_meas D).comp ((render_meas D Λ ζ).comp mEmbed)).norm.pow_const 2).ennreal_ofReal
  let G : Param d→ℝ≥0∞ := fun a=>∫⁻ y,F (a,y) ∂κ a
  have mG : Measurable G := Measurable.lintegral_kernel_prod_right' (κ:=κ) mF
  intro s hs
  calc
    _ = ∫⁻ p,∫⁻ x,G ((s,x),p) ∂Λ.fst ∂bracketMeasure D.L := by
      apply lintegral_congr; intro p
      apply lintegral_congr_ae
      have hk' := hk _ (le_max_left (10:ℝ) p)
      filter_upwards [row D H C hc dJ Λ ζ u hs p (k (max 10 p)) hk'.1 hk'.2.1 hk'.2.2] with x hx
      dsimp only [K,G,F,embed];rw [eκ]
      exact lintegral_congr hx
    _ = ∫⁻ x,∫⁻ p,G ((s,x),p) ∂bracketMeasure D.L ∂Λ.fst :=
      lintegral_lintegral_swap (mG.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)).aemeasurable
    _ = _ := by
      rw [←VisitGainTimeInitialTableScoreRead.point D time.2 u Λ ζ hs]
      apply lintegral_congr;intro x;apply lintegral_congr;intro p
      have hpoint := congrArg (fun N : Measure A=>∫⁻ y,F (((s,x),p),y) ∂N) (eκ ((s,x),p))
      simpa only [G,F,embed,time,VisitInitialEntropyProductParams.x] using hpoint

theorem actual (D : Data d) (H : D.H=h+1) (C : State d (M D.p h)≃State d (M D.p h))
    (hc : ⇑C=chartMap D.frame 0 0) (dJ : ContDiff ℝ 2 (J D))
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction D.p D.H) (u : D.ClockChoice)
    (step : ℕ) (k : ℝ→Joint X→ℝ) (hk : ∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
      (momentumObservedLaw Λ (precisionGain p) (Real.sqrt (1-(precisionGain p)^2))).map (WithLp.toLp 2)=
        densityLaw (stdGaussian (Joint X)) (k p)) :
    let K := fun s p x=>let a : Param d:=((s,x),p)
      ∫⁻ y,squared D H C dJ (k (max 10 p)) ζ s (max 10 p) x y
        ∂(sourceRetainedJoint (Λ.condKernel x) (axis (β a) (e D ζ a)) (β a)).fst
    ENNReal.ofReal ((1/2:ℝ)^2)*(∫⁻ s,∫⁻ p,∫⁻ x,K s p x ∂Λ.fst ∂bracketMeasure D.L ∂survivalMeasure d step)
      ≤D.maximum step Λ := by
  intro K
  have h:=at_length D H C hc dJ Λ ζ u k hk
  rw [lintegral_congr_ae ((VisitCoefficientIntegratedTable.support d step).mono h)]
  exact (le_iSup (fun j : D.Idx=>ENNReal.ofReal ((j.elim (1/2) (ClockScheduledTableAddresses.time D.p D.H))^2)*
    ∫⁻ s,D.Z time.2 u Λ ζ j s ∂survivalMeasure d step) none).trans
    ((le_iSup (fun ζ'=>D.localMaximum step time.2 u Λ ζ') ζ).trans
      ((le_iSup (fun u'=>⨆ ζ',D.localMaximum step time.2 u' Λ ζ') u).trans
        (le_iSup (fun t: Icc (0:ℝ) (1/2)=>⨆ u',⨆ ζ',D.localMaximum step t.2 u' Λ ζ') time)))
end
end ColdStartV13.V0903QuantitativeCurvature
#assert_standard_axioms ColdStartV13.V0903QuantitativeCurvature.row
#assert_standard_axioms ColdStartV13.V0903QuantitativeCurvature.actual
#assert_standard_axioms ColdStartV13.V0903QuantitativeCurvature.at_length
