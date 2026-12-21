import ColdStartV13.VisitStackAuxiliaryBPOldZScore
import ColdStartV13.VisitStackAuxiliaryBPPackedDensityLaw
import ColdStartV13.VisitTerminalNativeWholeScoreVectorProjection

namespace ColdStartV13.VisitStackAuxiliaryBPZCE
open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitTerminalActualUpperLaw ColdStartV13.VisitTerminalNativeUpperScores
open ColdStartV13.VisitTerminalCalibratedDirect ColdStartV13.VisitTerminalOriginalPhaseVectors
open ColdStartV13.VisitTerminalPaddedFrame (ldir rho)
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitStackAuxiliaryBPPackMarks (haar)
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitActualNativeMomentumEnergy ColdStartV13.VisitActualPhaseMomentumL2
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitChartContinuity ColdStartV13.RelativeDeBruijn
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped ENNReal RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 1300000
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (n+1) d
local notation "S" => State d (n+1)
local notation "Y" => X×(Fin n→X)
local notation "B" => Block d n
local notation "γ" => stdGaussian X

/-- The manuscript's β=1 normalized ldir vector conditioned on literal
hi is the genuine finite-p observedMark using the same raw likelihood.
The installed spare remains unchanged by C. This is the exact CE input
of the original terminal cap, not an estimate or a substitute score. -/
theorem actual (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (η : Fin n→ℝ) {p : ℝ} (hp : 10≤p)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x)
    (C : S≃S) (hC : ContDiff ℝ 3 C) (hI : ContDiff ℝ 3 C.symm)
    (hS : ∀x,peek (Fin.last n) (C x)=peek (Fin.last n) x)
    (hT : ∀x w,C (x+atom (Fin.last n) w)=C x+atom (Fin.last n) w)
    (μ : Measure S) [IsProbabilityMeasure μ]
    (f : S→ℝ) (hf : ContDiff ℝ 2 f) (hfP : ∀x,0<f x)
    (hμ : μ=densityLaw (vol d (n+1)) f) :
    let β := precisionGain p
    let σ := spareGain (spareCompletion η) (Fin.last n) β
    let _τ := Real.sqrt (1-σ^2)
    let b := observedColumn (spareCompletion η) (Fin.last n) β
    let g := obs C (raw k b)
    let ν := densityLaw (vol d (n+1)) g
    let O := hi (fun x : S=>x.1) (fun x i=>peek i.castSucc x) (peek (Fin.last n)) η p
    let Z := momentum f (ldir η)
    let W := observedMark k p b C
    (∑i,(η i)^2)≤1/128 →
    (μ.prod γ).map O=ν.map pack →
    Continuous Z → Integrable Z μ → Integrable W ν → Integrable (peek (Fin.last n)) ν →
    (μ.prod γ)[(Z ∘ Prod.fst)|MeasurableSpace.comap O inferInstance]=ᵐ[μ.prod γ] (W ∘ unpack ∘ O) := by
  intro β σ τ b g ν O Z W hη hLaw cZ iZ iW iS
  have hβ := precisionGain_bounds hp
  have hρEq : rho η=Real.sqrt (1-∑i,(η i)^2) := by
    simp only [rho,spareCompletion,Fin.snoc_last]
  have hρ : 0<rho η := by rw [hρEq]; exact Real.sqrt_pos.mpr (by linarith)
  have hρ2 : (rho η)^2=1-∑i,(η i)^2 := by
    rw [hρEq,Real.sq_sqrt (by linarith)]
  have hRad : 0<β^2-(1-(rho η)^2) := by
    rw [hρ2]
    linarith only [hβ.2.1,hη]
  have hσeq : σ=Real.sqrt (β^2-(1-(rho η)^2))/rho η := rfl
  have hσ0 : 0<σ := hσeq.symm ▸ div_pos (Real.sqrt_pos.mpr hRad) hρ
  have hσ : rho η*σ≠0 := mul_ne_zero hρ.ne' hσ0.ne'
  have hσ2 : σ^2≤1 := by
    rw [hσeq,div_pow,Real.sq_sqrt hRad.le]
    exact (div_le_iff₀ (pow_pos hρ 2)).mpr (by linarith only [hβ.2.2])
  let Pp := f ∘ (unpack (d:=d) (m:=n))
  let Qp := g ∘ (unpack (d:=d) (m:=n))
  let m := vol d (n+1)
  let : m.IsAddHaarMeasure := by dsimp [m,vol]; infer_instance
  have rg := raw_jets k hk hkP b
  have hg := VisitFullArrayChart.positive_C2_density_of_chart m C hC hI _ rg.1 rg.2
  have hgC : ContDiff ℝ 2 g := hg.2.1
  have hgP : ∀x,0<g x := hg.2.2
  let T : (B×X)→L[ℝ]B := VisitTerminalNativeUpperScores.read σ τ
  let old := densityLaw (haar d n) Pp
  let new := densityLaw (haar d n) Qp
  let zo := Z ∘ (unpack (d:=d) (m:=n))
  let zn := W ∘ (unpack (d:=d) (m:=n))
  have mp : Measurable (pack (d:=d) (m:=n)) := (equiv d n).continuous.measurable
  have hOld : μ.map pack=old := by rw [hμ]; exact VisitStackAuxiliaryBPPackMarks.density f hf.continuous.measurable
  have hNew : ν.map pack=new := VisitStackAuxiliaryBPPackMarks.density g hgC.continuous.measurable
  let : IsProbabilityMeasure old := hOld ▸ ((Measure.isProbabilityMeasure_map_iff mp.aemeasurable).2 inferInstance)
  have he (w : S) : unpack (pack w)=w := (equiv d n).left_inv w
  have heS (w : S) : (pack w).2=peek (Fin.last n) w := rfl
  have cRead : Continuous (rawRead (d:=d) b) :=
    continuous_fst.prodMk ((lift b).adjoint.continuous.comp continuous_snd)
  have cW : Continuous W := by
    unfold W observedMark
    exact (toDual ℝ X).symm.continuous.comp
      ((continuous_score k hk hkP p).comp (cRead.comp hI.continuous))
  have czo : Continuous zo := cZ.comp (equiv d n).symm.continuous
  have czn : Continuous zn := cW.comp (equiv d n).symm.continuous
  have io : Integrable zo old := by
    rw [←hOld]
    apply (integrable_map_measure czo.stronglyMeasurable.aestronglyMeasurable mp.aemeasurable).mpr
    have eZ : zo ∘ pack=Z := funext (fun w=>congrArg Z (he w))
    rwa [eZ]
  have iw : Integrable zn new := by
    rw [←hNew]
    apply (integrable_map_measure czn.stronglyMeasurable.aestronglyMeasurable mp.aemeasurable).mpr
    have eW : zn ∘ pack=W := funext (fun w=>congrArg W (he w))
    rwa [eW]
  have is : Integrable (Prod.snd : B→X) new := by
    rw [←hNew]
    apply (integrable_map_measure continuous_snd.stronglyMeasurable.aestronglyMeasurable mp.aemeasurable).mpr
    exact iS
  have hRead : (old.prod γ).map T=new :=
    VisitStackAuxiliaryBPPackedDensityLaw.packed μ ν f g hf.continuous.measurable hgC.continuous.measurable hμ rfl η p hLaw
  have hPosOld : ∀y,0<Pp y := fun y=>hfP _
  have hPosNew : ∀y,0<Qp y := fun y=>hgP _
  have hρθ : σ^2+τ^2=1 := by dsimp only [τ];rw [Real.sq_sqrt (sub_nonneg.mpr hσ2)];ring
  have tOld (w : B) (v : X) : ⟪zo w,v⟫_ℝ=VisitTerminalUpperPhysicalMarks.z Pp (rho η) v w :=
    VisitStackAuxiliaryBPOldZScore.actual f hf hfP η w v
  have tNew (w : B) (v : X) : ⟪zn w,v⟫_ℝ=VisitTerminalUpperPhysicalMarks.z Qp (rho η*σ) v w :=
    (VisitStackAuxiliaryBPUpperZScore.actual P hr η hp k hk hkP C hC hI hS hT hσ w v).symm
  have hCE := VisitTerminalNativeBasisProjection.vectors (I:=Fin d) (old.prod γ) T (zo ∘ Prod.fst)
    (io.comp_fst γ) zn 1
  have hv := hCE (by
    intro i
    let v := std (I:=Fin d) i
    have iF : Integrable (VisitTerminalUpperPhysicalMarks.z Pp (rho η) v) old :=
      ((innerSL ℝ v).integrable_comp io).congr (ae_of_all _ (fun w=>(real_inner_comm _ _).trans (tOld w v)))
    have iG : Integrable (VisitTerminalUpperPhysicalMarks.z Qp (rho η*σ) v) new :=
      ((innerSL ℝ v).integrable_comp iw).congr (ae_of_all _ (fun w=>(real_inner_comm _ _).trans (tNew w v)))
    have iB : Integrable (fun w : B=>⟪w.2,(rho η*σ)⁻¹ • v⟫_ℝ) new :=
      ((innerSL ℝ (((rho η*σ)⁻¹ • v) : X)).integrable_comp is).congr (ae_of_all _ (fun w=>by
        change ⟪((rho η*σ)⁻¹ • v : X),w.2⟫_ℝ=⟪w.2,((rho η*σ)⁻¹ • v : X)⟫_ℝ
        exact real_inner_comm _ _))
    have hh := VisitStackAuxiliaryBPSpareProjection.actual (haar d n) Pp Qp
      (hf.comp (equiv d n).symm.contDiff) hPosOld (hgC.comp (equiv d n).symm.contDiff) hPosNew
      (rho η) σ τ (left_ne_zero_of_mul hσ) (right_ne_zero_of_mul hσ) hρθ v hRead iF iG iB
    have eZ : (fun a : B×X=>⟪(zo ∘ Prod.fst) a,std i⟫_ℝ)=
        fun a : B×X=>VisitTerminalUpperPhysicalMarks.z Pp (rho η) v a.1 :=
      funext (fun a=>tOld a.1 v)
    simp only [one_mul,eZ]
    filter_upwards [hh.symm] with a ha
    exact (tNew (T a) v).trans ha)
  have hZ : ((μ.map pack).prod γ)[(zo ∘ Prod.fst)|MeasurableSpace.comap T inferInstance]=ᵐ[
      (μ.map pack).prod γ] (zn ∘ T) := by
    rw [hOld]
    filter_upwards [hv.symm] with a ha
    change (old.prod γ)[(zo ∘ Prod.fst)|MeasurableSpace.comap T inferInstance] a=zn (T a)
    simpa only [one_smul] using ha
  have H := VisitStackAuxiliaryBPPackMarks.marked μ η p zo zn czo.stronglyMeasurable czn.stronglyMeasurable
    ((hOld.symm ▸ io).comp_fst γ) hZ
  have eZ : (fun a : S×X=>zo (pack a.1))=Z ∘ Prod.fst :=
    funext (fun a=>congrArg Z (he a.1))
  change (μ.prod γ)[(fun a : S×X=>zo (pack a.1))|MeasurableSpace.comap O inferInstance]=ᵐ[
    μ.prod γ] (zn ∘ O) at H
  rw [eZ] at H
  exact H
end
end ColdStartV13.VisitStackAuxiliaryBPZCE
#print axioms ColdStartV13.VisitStackAuxiliaryBPZCE.actual
