import ColdStartV13.VisitStackAuxiliaryBPSamePhysicalCE
import ColdStartV13.VisitStackAuxiliaryBPObservedMarks
import ColdStartV13.VisitStackAuxiliaryBPOriginalMarks
import ColdStartV13.VisitStackAuxiliaryBPPackedDensityLaw

namespace ColdStartV13.VisitStackAuxiliaryBPUFCE
open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitTerminalActualUpperLaw ColdStartV13.VisitTerminalCalibratedDirect
open ColdStartV13.VisitTerminalOriginalPhaseVectors (position momentum)
open ColdStartV13.VisitTerminalPaddedFrame (act ldir rho)
open ColdStartV13.VisitTerminalUpperPhysicalMarks (pos residual transverse)
open ColdStartV13.VisitTerminalNativeUpperScores (old up projected)
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitStackAuxiliaryBPPackMarks (haar)
open ColdStartV13.VisitStackAuxiliaryBPObservedMarks
open ColdStartV13.RelativeDeBruijn
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 1300000
variable {d n : ℕ}
local notation "X" => Space d
local notation "S" => State d (n+1)
local notation "Y" => X×(Fin n→X)
local notation "B" => Block d n
local notation "γ" => stdGaussian X

/-- Exact two vector CEs needed for the original B_p endpoint estimates.
The Gaussian-refreshed state density is the same actual packed hi law,
not a different matched conditional distribution. -/
theorem actual (μ ν : Measure S) [IsProbabilityMeasure μ]
    (f g : S→ℝ) (hf : ContDiff ℝ 2 f) (hfp : ∀x,0<f x)
    (hg : ContDiff ℝ 2 g) (hgp : ∀x,0<g x)
    (hμ : μ=densityLaw (vol d (n+1)) f) (hν : ν=densityLaw (vol d (n+1)) g)
    (η : Fin n→ℝ) (hη : ∑j,(η j)^2≤1/128) {p : ℝ} (hp : 10≤p)
    (J : X→ℝ) (hJ : ContDiff ℝ 2 J) :
    let σ := spareGain (spareCompletion η) (Fin.last n) (precisionGain p)
    let _τ := Real.sqrt (1-σ^2)
    let R := rho η*σ
    let O := hi (fun x : S=>x.1) (fun x i=>peek i.castSucc x) (peek (Fin.last n)) η p
    let _P := f ∘ (unpack (d:=d) (m:=n))
    let Q := g ∘ (unpack (d:=d) (m:=n))
    let ZU := position f J
    let ZE := momentum f (act η-ldir η)
    let WU := U Q J
    let WE := F0 Q η R
    (μ.prod γ).map O=ν.map pack →
    Continuous ZU → Continuous ZE → Integrable ZU μ → Integrable ZE μ →
    Integrable WU (ν.map pack) → Integrable WE (ν.map pack) →
    (∀q : X,Integrable (fun y : B=>fderiv ℝ J y.1.1 q) (ν.map pack)) →
    (∀q : X,Integrable (fun y : B=>(∑j,η j*inner ℝ (y.1.2 j) q)+
      inner ℝ y.2 (((-(∑j,η j^2))/R) • q)) (ν.map pack)) →
    (μ.prod γ)[ZU ∘ Prod.fst|MeasurableSpace.comap O inferInstance]=ᵐ[μ.prod γ] (WU ∘ O) ∧
    (μ.prod γ)[ZE ∘ Prod.fst|MeasurableSpace.comap O inferInstance]=ᵐ[μ.prod γ] (WE ∘ O) := by
  intro σ τ R O P Q ZU ZE WU WE hLaw cU cE iU iE iWU iWE iJ iRef
  let β := precisionGain p
  have hβ := precisionGain_bounds hp
  have hρ := (ColdStartV13.VisitTerminalPaddedFrame.rho_price η hη).1
  have hη' : 0≤1-∑j,(η j)^2 := by linarith
  have hρ2 : (rho η)^2=1-∑j,(η j)^2 := by
    simp only [rho,spareCompletion,Fin.snoc_last,Real.sq_sqrt hη']
  have hRad : 0<β^2-(1-(rho η)^2) := by
    rw [hρ2]
    linarith only [hβ.2.1,hη]
  have hσEq : σ=Real.sqrt (β^2-(1-(rho η)^2))/rho η := rfl
  have hσ : 0<σ := hσEq.symm ▸ div_pos (Real.sqrt_pos.mpr hRad) hρ
  have hσ2 : σ^2≤1 := by
    rw [hσEq,div_pow,Real.sq_sqrt hRad.le]
    exact (div_le_iff₀ (pow_pos hρ 2)).mpr (by linarith only [hβ.2.2])
  have hστ : σ^2+τ^2=1 := by dsimp only [τ];rw [Real.sq_sqrt (sub_nonneg.mpr hσ2)]; ring
  let M := densityLaw (haar d n) P
  let N := densityLaw (haar d n) Q
  let T : (B×X)→L[ℝ]B := VisitTerminalNativeUpperScores.read σ τ
  have hM : μ.map pack=M := by rw [hμ]; exact VisitStackAuxiliaryBPPackMarks.density f hf.continuous.measurable
  have hN : ν.map pack=N := by rw [hν]; exact VisitStackAuxiliaryBPPackMarks.density g hg.continuous.measurable
  have iWU' : Integrable WU N := by simpa only [hN] using iWU
  have iWE' : Integrable WE N := by simpa only [hN] using iWE
  have iRef' (q : X) : Integrable (fun y : B=>(∑j,η j*inner ℝ (y.1.2 j) q)+
      inner ℝ y.2 (((-(∑j,η j^2))/R) • q)) N := by simpa only [hN] using iRef q
  have mP : Measurable (pack (d:=d) (m:=n)) := (equiv d n).continuous.measurable
  have hMProb : IsProbabilityMeasure (μ.map (pack (d:=d) (m:=n))) :=
    (Measure.isProbabilityMeasure_map_iff mP.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure M := hM ▸ hMProb
  have hT : (M.prod γ).map T=N := VisitStackAuxiliaryBPPackedDensityLaw.packed μ ν f g
    hf.continuous.measurable hg.continuous.measurable hμ hν η p hLaw
  have hP : ContDiff ℝ 2 P := hf.comp (equiv d n).symm.contDiff
  have hQ : ContDiff ℝ 2 Q := hg.comp (equiv d n).symm.contDiff
  have pP : ∀x,0<P x := fun x=>hfp (unpack x)
  have pQ : ∀x,0<Q x := fun x=>hgp (unpack x)
  have pull (Z : S→X) (c : Continuous Z) (hZ : Integrable Z μ) : Integrable (Z ∘ unpack) M := by
    rw [←hM]
    apply (integrable_map_measure (c.comp (equiv d n).symm.continuous).stronglyMeasurable.aestronglyMeasurable
      mP.aemeasurable).mpr
    change Integrable ((Z ∘ unpack) ∘ pack) μ
    have hE : (Z ∘ unpack) ∘ pack=Z := funext fun x=>congrArg Z ((equiv d n).left_inv x)
    rwa [hE]
  have test (K : B→X) (hK : Integrable K N) (q : X) :
      Integrable (fun w : B=>inner ℝ (K w) q) N := by
    apply ((innerSL ℝ q).integrable_comp hK).congr
    exact ae_of_all _ (fun w=>by
      change inner ℝ q (K w)=inner ℝ (K w) q
      exact real_inner_comm _ _)
  have oldTest (Z : S→X) (c : Continuous Z) (hZ : Integrable Z μ) (q : X) :
      Integrable (fun w : B=>inner ℝ (Z (unpack w)) q) M := by
    apply ((innerSL ℝ q).integrable_comp (pull Z c hZ)).congr
    exact ae_of_all _ (fun w=>by
      change inner ℝ q (Z (unpack w))=inner ℝ (Z (unpack w)) q
      exact real_inner_comm _ _)
  refine ⟨VisitStackAuxiliaryBPSamePhysicalCE.actual μ η p ZU WU cU
    (U_continuous Q hQ pQ J hJ) iU ?_,
    VisitStackAuxiliaryBPSamePhysicalCE.actual μ η p ZE WE cE
      (F0_continuous Q hQ pQ η R) iE ?_⟩
  · intro q
    let Jq := fun w : Y=>fderiv ℝ J w.1 q
    have mJq : Measurable Jq := ((ContinuousLinearMap.apply ℝ ℝ q).continuous.comp
      ((hJ.continuous_fderiv (by norm_num)).comp continuous_fst)).measurable
    have eP : old P Jq (q,0) 0 σ=(fun w : B=>inner ℝ (ZU (unpack w)) q) := by
      funext w
      have H := VisitStackAuxiliaryBPOriginalMarks.position f hf hfp J w q
      change inner ℝ (ZU (unpack w)) q=VisitTerminalUpperPhysicalMarks.pos P (fun y=>fderiv ℝ J y q) q w at H
      rw [H]
      simp only [old,VisitTerminalUpperPhysicalMarks.pos,smul_zero,inner_zero_right,add_zero,Jq]
    have eQ : up Q Jq (q,0) 0=(fun w : B=>inner ℝ (WU w) q) := by
      funext w
      rw [show inner ℝ (WU w) q=_ from pos_test Q J w q]
      simp only [up,VisitTerminalUpperPhysicalMarks.pos,inner_zero_right,add_zero,Jq]
    have iQ : Integrable (fun w : B=>Jq w.1+inner ℝ w.2 (0:X)) N := by
      simpa only [Jq,inner_zero_right,add_zero,←hN] using iJ q
    have H := projected (haar d n) P Q hP pP hQ pQ σ τ hστ Jq mJq (q,0) 0 hT
      (eP.symm ▸ oldTest ZU cU iU q) (eQ.symm ▸ test WU iWU' q) iQ
    change (M.prod γ)[old P Jq (q,0) 0 σ ∘ Prod.fst|MeasurableSpace.comap T inferInstance]
      =ᵐ[M.prod γ] (up Q Jq (q,0) 0 ∘ T) at H
    rw [eP,eQ,←hM] at H
    exact H
  · intro q
    have eP : VisitTerminalUpperPhysicalMarks.residual P η (rho η) q=(fun w : B=>inner ℝ (ZE (unpack w)) q) :=
      funext (fun w=>(VisitStackAuxiliaryBPOriginalMarks.transverse f hf hfp η hη w q).symm)
    have eQ : VisitTerminalUpperPhysicalMarks.residual Q η R q=(fun w : B=>inner ℝ (WE w) q) :=
      funext (fun w=>(trans_test Q η R w q).symm)
    have H := VisitTerminalUpperPhysicalMarks.transverse (haar d n) P Q hP pP hQ pQ η (rho η) σ τ hρ.ne' hσ.ne' hστ q hT
      (eP.symm ▸ oldTest ZE cE iE q) (eQ.symm ▸ test WE iWE' q) (iRef' q)
    change (M.prod γ)[VisitTerminalUpperPhysicalMarks.residual P η (rho η) q ∘ Prod.fst|
      MeasurableSpace.comap T inferInstance] =ᵐ[M.prod γ]
      (VisitTerminalUpperPhysicalMarks.residual Q η R q ∘ T) at H
    rw [eP,eQ,←hM] at H
    exact H

end
end ColdStartV13.VisitStackAuxiliaryBPUFCE
#print axioms ColdStartV13.VisitStackAuxiliaryBPUFCE.actual
