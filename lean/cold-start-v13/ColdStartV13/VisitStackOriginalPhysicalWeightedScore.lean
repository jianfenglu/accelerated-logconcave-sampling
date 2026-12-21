import ColdStartV13.VisitStackOriginalWholeWeightedOpsBundle
import ColdStartV13.VisitStackOriginalPaidEnteringBundle
import ColdStartV13.VisitStackAuxiliaryBPOriginalMarkedBook
import ColdStartV13.VisitStackAuxiliaryBPPreshearView
import ColdStartV13.VisitStackAuxiliaryBPActualGeometryPrice
import ColdStartV13.VisitTerminalRoughLagCard

namespace ColdStartV13.VisitStackOriginalPhysicalWeightedScore
open ContinuousLinearMap InnerProductSpace MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitTerminalAllNodeTape (B N level)
open ColdStartV13.VisitTerminalAllLayers
open ColdStartV13.VisitStackAuxiliaryFullLabels (slot M)
open ColdStartV13.VisitTerminalFullArrayPack (native pack getRow)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitFiniteRayEnvelope (centerRay)
open ColdStartV13.VisitLocalActualRayEnvelope (rayPath)
open ColdStartV13.VisitTriangularTrace (extend)
open ColdStartV13.VisitStackAuxiliaryBPNativeShear (shearPack shearAmbient)
open ColdStartV13.VisitStackAuxiliaryBPActualMarkedTelescope (rowRead)
open ColdStartV13.VisitStackAuxiliaryBPTrueRowPull (observed unobserved)
open ColdStartV13.VisitStackAuxiliaryBPRowVectorTest (paidInput)
open ColdStartV13.VisitStackAuxiliaryCompactCoefficientLag (rowVec insertPair)
open ColdStartV13.VisitStackAuxiliaryCompactCoefficientRoot (rootVec)
open ColdStartV13.VisitCoefficientFreshRefresh (port)
open ColdStartV13.VisitFreshPhysicalSplit (twoBlock)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitStackWholeTreePhysicalRadius (physicalRadius at_slot bounds)
open ColdStartV13.VisitStackOriginalWholeWeightedCovector (dx dA undo)
open ColdStartV13.VisitStackOriginalWholePaidOps (row)
open ColdStartV13.ComparisonTableTree (radius radius_bounds)
open ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitStackAuxiliaryBPAmbientScore (rel)
open ColdStartV13.GibbsCurvature
open ColdStartV13.VisitStackAuxiliaryBPZeroPairRatio (heat)
open scoped RealInnerProductSpace NNReal ContDiff BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "P" => X×X

set_option maxHeartbeats 600000 in
/-- The native all-node marked telescope tested against the *full*
radius-paid observed tangent. The output is the actual position
difference and full inverse-diagonal array mark, not a test of
a single physical column. No independence of the marked rows
or dimension-based norm conversion is used. -/
theorem actual (D : Data d) (height : D.H=h+1) (g₁ g₂ : ℝ)
    (c : N D.p h→B D.p h d→X) (hc : ∀w,ContDiff ℝ 3 (c w))
    (θ₀ : X→X≃ᵐX) (θ : N D.p h→X→P≃ᵐP)
    (h₀ : ContDiff ℝ 3 (fun z : P=>θ₀ z.1 z.2))
    (h₀I : ContDiff ℝ 3 (fun z : P=>(θ₀ z.1).symm z.2))
    (hf : ∀w,ContDiff ℝ 3 (fun z : X×P=>θ w z.1 z.2))
    (hfi : ∀w,ContDiff ℝ 3 (fun z : X×P=>(θ w z.1).symm z.2))
    (hm₀ : VisitCoefficientInitialNativeLag.Matches D (1/2) θ₀)
    (hm : ∀w,let hr:=radius_bounds D.frame.q_pos D.frame.q_ceil w.val.2.1 (rayPath w.val)
      VisitCoefficientLocalNativeLag.Matches D hr.1 hr.2 false ⟨1,by norm_num⟩ (θ w))
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀z,0<k z) (b : Fin (M D.p h)→ℝ)
    (J₀ J₁ : X→ℝ) (hJ₀ : ContDiff ℝ 2 J₀) (hJ₁ : Differentiable ℝ J₁) :
    let μ := gibbs (scaledPotential D.U D.a)
    let R := extend (Equiv.refl X) (id : X→X) (fun z=>(θ₀ z).toEquiv)
    let E := (full level c (fun w z=>(θ w z).toEquiv) h).trans
      (Equiv.prodCongr R (Equiv.refl (N D.p h→P)))
    let T := State d (M D.p h)
    let C₀ : T≃T := native E
    let C₁ : T≃T := native (E.trans (shearPack (1/2)))
    let C := fun w (y : T)=>c w (earlier level (level w) (pack D.p h d y))
    let s := physicalRadius D.q (p:=D.p) (h:=h)
    let hs := fun i=>(bounds D.frame i).1.ne'
    let L := (ContinuousLinearEquiv.refl ℝ X).prodCongr (scale (d:=d) s hs)
    let f : T→ℝ := VisitStackAuxiliaryBPNativeRawCovector.rel (d:=d) (m:=M D.p h) J₀ k b
    let g : T→ℝ := obs C₁ (raw k b)
    let F : T→ℝ := (rel g J₁) ∘ shearAmbient (d:=d) (p:=D.p) (h:=h) (1/2)
    (∀x,heat μ 1 x=Real.exp (-J₀ x)) →
    (∀x,heat μ (Real.sqrt (1-(1/2:ℝ)^2)) x=Real.exp (-J₁ x)) →
    ContDiff ℝ 3 C₀ → ContDiff ℝ 3 C₀.symm → ContDiff ℝ 3 C₁ → ContDiff ℝ 3 C₁.symm →
    ContDiff ℝ 2 g → (∀x,0<g x) → (∀y : T,(C₀ y).1=y.1) →
    LipschitzWith 2 ((L.symm.toEquiv.trans C₀).trans L.toEquiv).symm →
    (∀ w y,C w y=centerRay D.frame g₁ g₂ w.val (draw g₁ g₂ (pack D.p h d y))) →
    ∀y : T,
      let K : T→L[ℝ]ℝ := (fderiv ℝ (F : T→ℝ) y)-(fderiv ℝ (f : T→ℝ) (C₀.symm y))
      let z := ColdStartV13.VisitTerminalActualUpperLaw.pack
        (d:=d) (m:=M D.p h-1) y
      let v₀ : V (Bool×Fin d) := VisitStackAuxiliaryBPActualRootView.rootView D (1/2) C₀ θ₀ f z
      let v : N D.p h→V (Option Bool×Fin d) :=
        fun w=>VisitStackAuxiliaryBPActualRowView.localView D w g₁ g₂ C₀ (θ w) false f z
      ‖dx (d:=d) K‖^2+‖(scale (d:=d) s hs).symm (dA (d:=d) K)‖^2≤D.q⁻¹^8*(‖v₀‖^2+∑w,‖v w‖^2) := by
  intro μ R E T C₀ C₁ C s hs L f g F hT₀ hT₁ hC₀ hI₀ hC₁ hI₁ hg hgp hPos hInv hCenter y K z v₀ v
  have hH : h=D.H-1 := by omega
  subst h
  let A := ArraySpace (M D.p (D.H-1)) d
  let r := fun w : N D.p (D.H-1)=>radius D.q w.val.2.1 (rayPath w.val)
  let R₀ := getRow (d:=d) (p:=D.p) (h:=D.H-1) none
  let Q := (fderiv ℝ f (C₀.symm y)).comp (ContinuousLinearMap.inr ℝ X A)
  let m₀ := rootVec D (1/2) θ₀ (unobserved C₀ Prod.fst R₀ y) (Q.comp (port (slot (p:=D.p) (h:=D.H-1) none)))
  let m := fun w=>rowVec D (r w) false (θ w) (unobserved C₀ (C w) (rowRead w) y) (Q.comp (insertPair w))
  let J : WithLp 2 T→L[ℝ]T := (undo (d:=d) s hs).toContinuousLinearMap
  let A₀ := (twoBlock (ι:=Fin d)).comp (fderiv ℝ (observed C₀ Prod.fst R₀) y)
  let O := fun w=>(paidInput (r w)).comp (fderiv ℝ (observed C₀ (C w) (rowRead w)) y)
  have hMark (v : T) : K v=inner ℝ m₀ (A₀ v)+∑w,inner ℝ (m w) (O w v) :=
    VisitStackAuxiliaryBPOriginalMarkedBook.actual D c hc θ₀ θ h₀ h₀I hf hfi hm₀ k hk hkP b
      J₀ J₁ hJ₀ hJ₁ hm hT₀ hT₁ hC₀ hI₀ hC₁ hI₁ hg hgp y v
  have hI := (hI₀.differentiable (by norm_num) y)
  have hRootScale : s (slot (p:=D.p) (h:=D.H-1) none)=1 := at_slot D.q none
  have hRoot : ‖A₀.comp J‖≤2 :=
    VisitStackOriginalWholeRootPaidOp.actual C₀ hPos (slot none) s hs hRootScale y hI
  let T₁ : NNReal := 4*(2+2*(D.k:NNReal))
  have hEntering (w : N D.p (D.H-1)) : LipschitzWith T₁
      (fun y : T=>C w (C₀.symm (L.symm y))) := by
    have hF : (fun y : T=>C w (C₀.symm (L.symm y)))=
        fun y : T=>centerRay D.frame g₁ g₂ w.val (draw g₁ g₂ (pack D.p (D.H-1) d (C₀.symm (L.symm y)))) :=
      funext (fun y=>hCenter w _)
    rw [hF]
    exact VisitStackOriginalPaidEntering.actual D g₁ g₂ C₀ hInv w
  have hLocal (w : N D.p (D.H-1)) : ‖(O w).comp J‖≤3*max (T₁:ℝ) 1 := by
    let j₁ := slot (some (.inl w))
    let j₂ := slot (some (.inr w))
    have h₁ : s j₁=r w := at_slot D.q (some (.inl w))
    have h₂ : s j₂=r w := at_slot D.q (some (.inr w))
    have hd : DifferentiableAt ℝ (C w) (C₀.symm y) :=
      ((((hc w).comp (earlier_C level (level w))).comp (pack D.p (D.H-1) d).contDiff).differentiable
        (by norm_num)) _
    have h := VisitStackOriginalWholePaidOps.local_bound C₀ (C w) j₁ j₂ s hs (h₂.trans h₁.symm)
      (hEntering w) y hI hd
    rw [h₁] at h
    exact h
  let q := D.q⁻¹
  have hq : (16:ℝ)≤q := VisitStackAuxiliaryBPActualGeometryPrice.qInv_ge_sixteen D
  have hk₀ : (D.k:ℝ)≤q := VisitStackAuxiliaryBPActualGeometryPrice.k_le_qInv D
  have hQ₀ : 0≤q := by linarith
  have hQ₁ : 1≤q := by linarith
  have hT₁ : 1≤(T₁:ℝ) := by
    simp only [T₁,NNReal.coe_mul,NNReal.coe_add,NNReal.coe_ofNat,NNReal.coe_natCast]
    linarith [show (0:ℝ)≤D.k by positivity]
  have h48 : (48:ℝ)≤q^2 := (by norm_num : (48:ℝ)≤16^2).trans (pow_le_pow_left₀ (by norm_num) hq 2)
  have hCub : 3*max (T₁:ℝ) 1≤q^3 := by
    rw [max_eq_left hT₁]
    calc
      _≤48*q := by
        simp only [T₁,NNReal.coe_mul,NNReal.coe_add,NNReal.coe_ofNat,NNReal.coe_natCast]
        linarith only [hk₀,hQ₁]
      _≤q^2*q := mul_le_mul_of_nonneg_right h48 hQ₀
      _=_ := by ring
  have hR₂ : (2:ℝ)≤q^3 := (show 2≤q by linarith).trans (le_self_pow₀ hQ₁ (by decide))
  have hCard : (Fintype.card (Option (N D.p (D.H-1))):ℝ)≤q^2 := (VisitTerminalRoughLagCard.actual D).2.1
  have hPaid : ‖A₀.comp J‖^2+∑w,‖(O w).comp J‖^2≤q^8 := by
    calc
      _≤(q^3)^2+∑_ : N D.p (D.H-1),(q^3)^2 :=
        add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hRoot.trans hR₂) 2)
          (Finset.sum_le_sum (fun w _=>pow_le_pow_left₀ (norm_nonneg _) ((hLocal w).trans hCub) 2))
      _=(Fintype.card (Option (N D.p (D.H-1))):ℝ)*(q^3)^2 := by
        rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_option,Nat.cast_add,Nat.cast_one]
        ring
      _≤q^2*(q^3)^2 := mul_le_mul_of_nonneg_right hCard (sq_nonneg _)
      _=_ := by ring
  have hViews := VisitStackAuxiliaryBPPreshearView.actual D g₁ g₂ C₀ C₀ θ₀ θ (1/2) f C
    (C₀.symm y) (fun w=>hCenter w _)
  have hV₀ : v₀=m₀ := by
    have hp := hViews.1
    simp only [Equiv.apply_symm_apply] at hp
    change v₀=m₀ at hp
    exact hp
  have hV (w : N D.p (D.H-1)) : v w=m w := by
    have hp := hViews.2 w
    simp only [Equiv.apply_symm_apply] at hp
    change v w=m w at hp
    exact hp
  calc
    _≤q^8*(‖m₀‖^2+∑w,‖m w‖^2) :=
      VisitStackOriginalWholeWeightedCovector.actual s hs K A₀ O m₀ m (q^8) hMark hPaid
    _=_ := by simp only [hV₀,hV,q]

end
end ColdStartV13.VisitStackOriginalPhysicalWeightedScore
#print axioms ColdStartV13.VisitStackOriginalPhysicalWeightedScore.actual
