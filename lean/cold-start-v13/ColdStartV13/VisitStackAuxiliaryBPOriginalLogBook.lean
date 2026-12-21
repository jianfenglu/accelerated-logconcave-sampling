import ColdStartV13.VisitStackAuxiliaryBPNativeDeckRead
import ColdStartV13.VisitStackAuxiliaryTerminalGaussianDefect
import ColdStartV13.VisitStackAuxiliaryBPPreshearDeterminant
import ColdStartV13.VisitStackAuxiliaryBPActualRelativeTelescope
import ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector
import ColdStartV13.VisitAmbientGainPDE

namespace ColdStartV13.VisitStackAuxiliaryBPOriginalLogBook
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitTraceExtension
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitTerminalAllLayers ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackAuxiliaryBPNativeShear (shearPack shearAmbient)
open ColdStartV13.VisitStackAuxiliaryBPActualMarkedTelescope (rowRead)
open ColdStartV13.VisitStackAuxiliaryBPTrueRowPull (unobserved)
open ColdStartV13.VisitStackAuxiliaryBPAmbientScore (rel)
open ColdStartV13.VisitStackAuxiliaryBPZeroPairRatio (heat)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitComplementDensity (stdDensity)
open ColdStartV13.VisitFreshPullback ColdStartV13.GaussianObservation ColdStartV13.GaussianPosterior
open ColdStartV13.VisitLocalActualRayEnvelope (rayPath)
open ColdStartV13.ComparisonTableTree (radius radius_bounds)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open scoped ContDiff BigOperators
noncomputable section
set_option maxHeartbeats 850000
variable {d h : ℕ}
local notation "X" => Space d
local notation "P" => X×X

/-- Literal positive raw k and two actual smoothed target
references give the original root-plus-local log book.
The determinant is evaluated before the single final shear;
all uninstalled coordinates retain their exact Gaussian factors. -/
theorem actual (D : Data d) (c : N D.p h→B D.p h d→X) (hc : ∀i,ContDiff ℝ 3 (c i))
    (θ₀ : X→X≃ᵐX) (θ : N D.p h→X→P≃ᵐP)
    (h₀ : ContDiff ℝ 3 (fun z : P=>θ₀ z.1 z.2))
    (h₀I : ContDiff ℝ 3 (fun z : P=>(θ₀ z.1).symm z.2))
    (hf : ∀i,ContDiff ℝ 3 (fun z : X×P=>θ i z.1 z.2))
    (hfi : ∀i,ContDiff ℝ 3 (fun z : X×P=>(θ i z.1).symm z.2))
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀z,0<k z) (b : Fin (M D.p h)→ℝ)
    (J₀ J₁ : X→ℝ) :
    let μ := gibbs (scaledPotential D.U D.a)
    let R := extend (Equiv.refl X) (id : X→X) (fun z=>(θ₀ z).toEquiv)
    let E := (full level c (fun i z=>(θ i z).toEquiv) h).trans
      (Equiv.prodCongr R (Equiv.refl (N D.p h→P)))
    let C₀ := native E
    let C₁ := native (E.trans (shearPack (1/2)))
    let T := State d (M D.p h)
    let C := fun i (x : T)=>c i (earlier level (level i) (pack D.p h d x))
    let f := raw k b
    let g := obs C₁ f
    let r := fun i : N D.p h=>radius D.q i.val.2.1 (rayPath i.val)
    let R₀ := getRow (d:=d) (p:=D.p) (h:=h) none
    (∀x,heat μ 1 x=Real.exp (-J₀ x)) →
    (∀x,heat μ (Real.sqrt (1-(1/2:ℝ)^2)) x=Real.exp (-J₁ x)) →
    ContDiff ℝ 3 C₀ → ContDiff ℝ 3 C₀.symm → ContDiff ℝ 3 C₁ → ContDiff ℝ 3 C₁.symm →
    ∀y,rel g J₁ (shearAmbient (1/2) y)-VisitStackAuxiliaryBPNativeRawCovector.rel J₀ k b (C₀.symm y)=
      VisitCoefficientInitialNativeLag.logChart D (1/2) θ₀ (unobserved C₀ Prod.fst R₀ y)+
        ∑i,VisitCoefficientLocalNativeLag.logChart D (r i) false (θ i) (unobserved C₀ (C i) (rowRead i) y) := by
  intro μ R E C₀ C₁ T C f g r R₀ hJ₀ hJ₁ hC₀ hI₀ hC₁ hI₁
  have hZ : Integrable (fun x=>Real.exp (-scaledPotential D.U D.a x)) volume :=
    scaled_integrable D.pars.1 (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le D.hk))
      D.hsc D.hU.continuous D.x₀ D.hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  have ht : (1/2:ℝ)∈Icc (0:ℝ) (1/2) := ⟨by norm_num,le_rfl⟩
  obtain ⟨hx,hRoot,hRows⟩ := VisitStackAuxiliaryBPNativeDeckRead.actual c
    (fun i z=>(θ i z).toEquiv) (fun z=>(θ₀ z).toEquiv)
  change (∀z : T,R₀ z=θ₀ (C₀.symm z).1 (R₀ (C₀.symm z))) at hRoot
  change (∀i (z : T),rowRead i z=θ i (C i (C₀.symm z)) (rowRead i (C₀.symm z))) at hRows
  have hN (x : T) : (C₀ x).1=x.1 := by
    have hP : pack D.p h d (C₀ x)=E (pack D.p h d x) :=
      read_replace _ _ (right_inv D.p h d) E x
    exact (congrArg (fun z : B D.p h d=>z.1.1) hP).trans (hx _)
  have hr (i : N D.p h) : 0<r i := (radius_bounds D.frame.q_pos D.frame.q_ceil i.val.2.1 (rayPath i.val)).1
  have h₀' (a : X) : Differentiable ℝ (θ₀ a) :=
    (h₀.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide)
  have h₀I' (a : X) : Differentiable ℝ (θ₀ a).symm :=
    (h₀I.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide)
  have hf' (i : N D.p h) (a : X) : Differentiable ℝ (θ i a) :=
    ((hf i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide)
  have hfi' (i : N D.p h) (a : X) : Differentiable ℝ (θ i a).symm :=
    ((hfi i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide)
  obtain ⟨hRaw,hRawP⟩ := raw_jets k hk hkP b
  have hX (y : T) : (shearAmbient (p:=D.p) (h:=h) (1/2) y).1=
      (C₀.symm y).1+(1/2:ℝ) • θ₀ (C₀.symm y).1 (R₀ (C₀.symm y)) := by
    have h := hN (C₀.symm y)
    rw [C₀.apply_symm_apply] at h
    change y.1+(1/2:ℝ) • R₀ y=_
    rw [h,hRoot y]
  intro y
  have H := VisitStackAuxiliaryBPActualRelativeTelescope.actual μ J₀ J₁ ht hJ₀ hJ₁ E f
    hRaw hRawP hC₀ hI₀ hC₁ hI₁ θ₀ θ C r hr h₀' h₀I' hf' hfi'
  have hG' (z : T) := VisitStackAuxiliaryTerminalGaussianDefect.native E (C₀.symm z)
  have hDet (z : T) := VisitStackAuxiliaryBPPreshearDeterminant.actual c hc θ₀ θ h₀ h₀I hf hfi (C₀.symm z)
  specialize H hX
  have hGauss (z : T) := hG' z
  specialize H (fun z=> by
    have v := hGauss z
    dsimp only at v
    rw [show native E (C₀.symm z)=z from C₀.apply_symm_apply z] at v
    change _= (Real.log (gaussianPDF' (R₀ (C₀.symm z)))-Real.log (gaussianPDF' (R₀ z)))+
      ∑i,(Real.log (gaussianPairPDF (rowRead i (C₀.symm z)))-Real.log (gaussianPairPDF (rowRead i z))) at v
    have hRowsAt (i : N D.p h) := hRows i z
    simp_rw [hRoot z,hRowsAt] at v
    exact v)
  specialize H (fun z=>by
    have v := hDet z
    dsimp only at v
    rw [show native E (C₀.symm z)=z from C₀.apply_symm_apply z] at v
    exact v)
  have H' := H y
  change rel g J₁ (shearAmbient (1/2) y)-VisitStackAuxiliaryBPNativeRawCovector.rel J₀ k b (C₀.symm y)=
    VisitCoefficientInitialNativeLag.logChart D (1/2) θ₀ (unobserved C₀ Prod.fst R₀ y)+
      ∑i,VisitCoefficientLocalNativeLag.logChart D (r i) false (θ i) (unobserved C₀ (C i) (rowRead i) y) at H'
  exact H'

end
end ColdStartV13.VisitStackAuxiliaryBPOriginalLogBook
#print axioms ColdStartV13.VisitStackAuxiliaryBPOriginalLogBook.actual
