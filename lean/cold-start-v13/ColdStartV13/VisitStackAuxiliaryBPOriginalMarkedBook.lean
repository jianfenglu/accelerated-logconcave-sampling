import ColdStartV13.VisitStackAuxiliaryBPOriginalLogBook
import ColdStartV13.VisitStackAuxiliaryBPActualRootContinuous
import ColdStartV13.VisitStackAuxiliaryBPActualLocalContinuityBundle

namespace ColdStartV13.VisitStackAuxiliaryBPOriginalMarkedBook
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitTerminalAllLayers ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackAuxiliaryBPNativeShear (shearPack shearAmbient)
open ColdStartV13.VisitStackAuxiliaryBPActualMarkedTelescope (rowRead)
open ColdStartV13.VisitStackAuxiliaryBPTrueRowPull (unobserved observed)
open ColdStartV13.VisitStackAuxiliaryBPRowVectorTest (paidInput)
open ColdStartV13.VisitStackAuxiliaryCompactCoefficientLag (rowVec insertPair)
open ColdStartV13.VisitStackAuxiliaryCompactCoefficientRoot (rootVec)
open ColdStartV13.VisitCoefficientFreshRefresh (port)
open ColdStartV13.VisitFreshPhysicalSplit (twoBlock)
open ColdStartV13.VisitStackAuxiliaryBPAmbientScore (rel)
open ColdStartV13.VisitStackAuxiliaryBPZeroPairRatio (heat)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos stdDensity_contDiff)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitJointPhaseWhite (Joint)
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

/-- Literal all-node surviving covector is the original same-k
root and local hatted bank differentiated in one genuine native
preshear chart. The four directional coefficients are the actual
scaled readouts, not guessed pointwise derivative bounds. -/
theorem actual (D : Data d) (c : N D.p h→B D.p h d→X) (hc : ∀i,ContDiff ℝ 3 (c i))
    (θ₀ : X→X≃ᵐX) (θ : N D.p h→X→P≃ᵐP)
    (h₀ : ContDiff ℝ 3 (fun z : P=>θ₀ z.1 z.2))
    (h₀I : ContDiff ℝ 3 (fun z : P=>(θ₀ z.1).symm z.2))
    (hf : ∀i,ContDiff ℝ 3 (fun z : X×P=>θ i z.1 z.2))
    (hfi : ∀i,ContDiff ℝ 3 (fun z : X×P=>(θ i z.1).symm z.2))
    (hm₀ : VisitCoefficientInitialNativeLag.Matches D (1/2) θ₀)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀z,0<k z) (b : Fin (M D.p h)→ℝ)
    (J₀ J₁ : X→ℝ) (hJ₀ : ContDiff ℝ 2 J₀) (hJ₁ : Differentiable ℝ J₁) :
    let μ := gibbs (scaledPotential D.U D.a)
    let R := extend (Equiv.refl X) (id : X→X) (fun z=>(θ₀ z).toEquiv)
    let E := (full level c (fun i z=>(θ i z).toEquiv) h).trans
      (Equiv.prodCongr R (Equiv.refl (N D.p h→P)))
    let C₀ := native E
    let C₁ := native (E.trans (shearPack (1/2)))
    let T := State d (M D.p h)
    let C := fun i (x : T)=>c i (earlier level (level i) (pack D.p h d x))
    let f := VisitStackAuxiliaryBPNativeRawCovector.rel J₀ k b
    let g := obs C₁ (raw k b)
    let F := (rel g J₁) ∘ shearAmbient (p:=D.p) (h:=h) (1/2)
    let r := fun i : N D.p h=>radius D.q i.val.2.1 (rayPath i.val)
    let R₀ := getRow (d:=d) (p:=D.p) (h:=h) none
    (∀i,
       let hr := radius_bounds D.frame.q_pos D.frame.q_ceil i.val.2.1 (rayPath i.val)
       VisitCoefficientLocalNativeLag.Matches D hr.1 hr.2 false ⟨1,by norm_num⟩ (θ i)) →
    (∀x,heat μ 1 x=Real.exp (-J₀ x)) →
    (∀x,heat μ (Real.sqrt (1-(1/2:ℝ)^2)) x=Real.exp (-J₁ x)) →
    ContDiff ℝ 3 C₀ → ContDiff ℝ 3 C₀.symm → ContDiff ℝ 3 C₁ → ContDiff ℝ 3 C₁.symm →
    ContDiff ℝ 2 g → (∀x,0<g x) →
    ∀y : T,
      let Q := (fderiv ℝ f (C₀.symm y)).comp (ContinuousLinearMap.inr ℝ X (ArraySpace (M D.p h) d))
      let m₀ := rootVec D (1/2) θ₀ (unobserved C₀ Prod.fst R₀ y) (Q.comp (port (slot (p:=D.p) (h:=h) none)))
      let m := fun i=>rowVec D (r i) false (θ i) (unobserved C₀ (C i) (rowRead i) y) (Q.comp (insertPair i))
      let A₀ := fderiv ℝ (observed C₀ Prod.fst R₀) y
      let A := fun i=>fderiv ℝ (observed C₀ (C i) (rowRead i)) y
      ∀v,fderiv ℝ F y v-fderiv ℝ f (C₀.symm y) v=
        inner ℝ m₀ (twoBlock (A₀ v))+∑i,inner ℝ (m i) (paidInput (r i) (A i v)) := by
  intro μ R E C₀ C₁ T C f g F r R₀ hm hT₀ hT₁ hC₀ hI₀ hC₁ hI₁ hg hgp
  have ht : (1/2:ℝ)∈Icc (0:ℝ) (1/2) := ⟨by norm_num,le_rfl⟩
  obtain ⟨hX,hR,hP⟩ := VisitStackAuxiliaryBPNativeDeckRead.actual c
    (fun i z=>(θ i z).toEquiv) (fun z=>(θ₀ z).toEquiv)
  obtain ⟨_,hj₀,hL₀⟩ := VisitStackAuxiliaryBPActualRootContinuous.fit D ht θ₀ hm₀
  have hL (i : N D.p h) := VisitStackAuxiliaryBPRowViewContinuity.fit_zero D
    (radius_bounds D.frame.q_pos D.frame.q_ceil i.val.2.1 (rayPath i.val)).1
    (radius_bounds D.frame.q_pos D.frame.q_ceil i.val.2.1 (rayPath i.val)).2
    ⟨1,by norm_num⟩ (θ i) (hm i)
  have hC (i : N D.p h) : Differentiable ℝ (C i) :=
    (((hc i).comp (earlier_C level (level i))).comp (pack D.p h d).contDiff).differentiable (by decide)
  have hF₀ : Differentiable ℝ f :=
    (VisitStackAuxiliaryBPActualLocalContinuous.raw J₀ hJ₀ k hk hkP b).differentiable (by decide)
  let A : T→L[ℝ]T :=
    ((ContinuousLinearMap.fst ℝ X (ArraySpace (M D.p h) d))+
        (1/2:ℝ) • peek (slot (p:=D.p) (h:=h) none)).prod
      (ContinuousLinearMap.snd ℝ X (ArraySpace (M D.p h) d))
  have hGauss : Differentiable ℝ (fun a : ArraySpace (M D.p h) d=>Real.log (stdDensity a)) :=
    (stdDensity_contDiff.log (fun a : ArraySpace (M D.p h) d=>(stdDensity_pos a).ne')).differentiable (by norm_num)
  have hgRel : Differentiable ℝ (rel g J₁) :=
    (((hg.log (fun x=>(hgp x).ne')).differentiable (by norm_num)).add
      (hJ₁.comp differentiable_fst)).sub (hGauss.comp differentiable_snd)
  have hgC : Differentiable ℝ F := hgRel.comp A.differentiable
  have hLog := VisitStackAuxiliaryBPOriginalLogBook.actual D c hc θ₀ θ h₀ h₀I hf hfi k hk hkP b
    J₀ J₁ hT₀ hT₁ hC₀ hI₀ hC₁ hI₁
  intro y
  exact VisitStackAuxiliaryBPActualMarkedTelescope.actual D E hX C r
    (fun i=>(radius_bounds D.frame.q_pos D.frame.q_ceil i.val.2.1 (rayPath i.val)).1)
    θ₀ θ (1/2) hR hP
    (h₀.differentiable (by decide)) (h₀I.differentiable (by decide)) hj₀
    (fun i=>(hf i).differentiable (by decide)) (fun i=>(hfi i).differentiable (by decide))
    (fun i=>(hL i).2.1) f F y (hI₀.differentiable (by decide) y) (hF₀ _) (hgC y)
    (fun i=>hC i _) (hL₀.differentiable (by decide)) (fun i=>(hL i).2.2.differentiable (by decide))
    (funext hLog)

end
end ColdStartV13.VisitStackAuxiliaryBPOriginalMarkedBook
#print axioms ColdStartV13.VisitStackAuxiliaryBPOriginalMarkedBook.actual
