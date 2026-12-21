import ColdStartV13.VisitStackAuxiliaryBPActualDeck
import ColdStartV13.VisitStackAuxiliaryBPDeckFits
import ColdStartV13.VisitStackAuxiliaryActualRawCenterPrice
import ColdStartV13.VisitStackAuxiliaryBPSamePreshearPrice
import ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress

namespace ColdStartV13.VisitStackAuxiliaryBPSelectedDeck
open Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitTriangularTrace
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLayers
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitTerminalRealizeInput ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitFiniteRayEnvelope ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
open ColdStartV13.VisitTerminalAllVisitChart (zeroGain)
open ColdStartV13.VisitStackAuxiliaryBPNativeShear (shearPack)
open ColdStartV13.VisitStackAuxiliaryBPDeckFits (measurableFibre oneClock)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.ComparisonTableTree (radius_bounds)
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 850000
variable {d h : ℕ}
local notation "X" => Space d
local notation "P" => X×X

/-- Expose the actual complete root/zero-clock fitted family on
the single already selected original terminal C. The two
quantitative derivative envelopes are the original ambient
native inverse and original entering-centre derivative bounds. -/
theorem actual (D : Data d) (H : D.H=h+1) (hh : h≤D.k) (g₁ g₂ : ℝ)
    (C : State d (M D.p h)≃State d (M D.p h))
    (hNative : ∃E : B D.p h d≃B D.p h d,C=native E)
    (hY : ∀x,(C x).1=rootReadout D.frame g₁ g₂ 1 (draw g₁ g₂ (pack D.p h d x)))
    (hZ : ∀x,(C x).1=x.1+(1/2:ℝ) • peek (slot none) (C x))
    (hRows : ∀x (i : N D.p h),
      (peek (slot (some (.inl i))) (C x),peek (slot (some (.inr i))) (C x))=
        actualLocalReadout D.frame g₁ g₂ i.val zeroGain (draw g₁ g₂ (pack D.p h d x)))
    (hI : ContDiff ℝ 3 C.symm)
    (hInv : ∀x,‖fderiv ℝ C.symm x‖≤1+9*((M D.p h:ℝ)+1)) :
    ∃(c : N D.p h→B D.p h d→X) (θ₀ : X→X≃ᵐX) (θ : N D.p h→X→P≃ᵐP),
      let R := extend (Equiv.refl X) (id : X→X) (fun z=>(θ₀ z).toEquiv)
      let E₀ := (full level c (fun i z=>(θ i z).toEquiv) h).trans (Equiv.prodCongr R (Equiv.refl (N D.p h→P)))
      let C₀ := native E₀
      let c' := fun i (x : State d (M D.p h))=>c i (earlier level (level i) (pack D.p h d x))
      C=native (E₀.trans (shearPack (1/2))) ∧ ContDiff ℝ 3 C₀ ∧ ContDiff ℝ 3 C₀.symm ∧
      (∀y,‖fderiv ℝ C₀.symm y‖≤(1+9*((M D.p h:ℝ)+1))*(1+(1/2:ℝ))) ∧
      (∀i,ContDiff ℝ 3 (c i)) ∧
      ContDiff ℝ 3 (fun x : P=>θ₀ x.1 x.2) ∧ ContDiff ℝ 3 (fun x : P=>(θ₀ x.1).symm x.2) ∧
      (∀i,ContDiff ℝ 3 (fun x : X×P=>θ i x.1 x.2)) ∧
      (∀i,ContDiff ℝ 3 (fun x : X×P=>(θ i x.1).symm x.2)) ∧
      VisitCoefficientInitialNativeLag.Matches D (1/2) θ₀ ∧
      (∀i,let hr:=radius_bounds D.frame.q_pos D.frame.q_ceil i.val.2.1 (rayPath i.val)
        VisitCoefficientLocalNativeLag.Matches D hr.1 hr.2 false ⟨1,by norm_num⟩ (θ i)) ∧
      (∀w,let i:=root D w
          let a:=branch D H w
          let hr:=radius_bounds D.frame.q_pos D.frame.q_ceil i.val (List.ofFn a.2)
          VisitCoefficientLocalNativeLag.Matches D hr.1 hr.2 false (oneClock D i a) (θ w)) ∧
      (∀i x,c' i x=centerRay D.frame g₁ g₂ i.val (draw g₁ g₂ (pack D.p h d x))) ∧
      (∀i x,‖fderiv ℝ (c' i) x‖≤4*((D.k:ℝ)+1)) := by
  obtain ⟨c,φ,θ,hSame,hE,hEi,hc,hφ,hφI,hθ,hθI,hForm₀,hFormL,hCenter⟩ :=
    VisitStackAuxiliaryBPActualDeck.actual D g₁ g₂ C hNative hY hZ hRows
  let θ₀ := measurableFibre θ hθ.continuous hθI.continuous
  let F := fun i=>measurableFibre (φ i) (hφ i).continuous (hφI i).continuous
  let R := extend (Equiv.refl X) (id : X→X) (fun z=>(θ₀ z).toEquiv)
  let E₀ := (full level c (fun i z=>(F i z).toEquiv) h).trans (Equiv.prodCongr R (Equiv.refl (N D.p h→P)))
  have hSame' : C=native (E₀.trans (shearPack (1/2))) := hSame
  obtain ⟨hC₀,hI₀,_,_,_⟩ := VisitTerminalFullArrayPack.actual E₀ hE hEi
  have hI₀R := VisitStackAuxiliaryBPSamePreshearPrice.actual E₀ C hSame' hI hInv
  have hm₀ := VisitStackAuxiliaryBPDeckFits.root D θ hθ.continuous hθI.continuous hForm₀
  have hmf (w : N D.p h) :
      let hr:=radius_bounds D.frame.q_pos D.frame.q_ceil w.val.2.1 (rayPath w.val)
      VisitCoefficientLocalNativeLag.Matches D hr.1 hr.2 false ⟨1,by norm_num⟩ (F w) :=
    VisitStackAuxiliaryBPDeckFits.at_local D _ _ (φ w) (hφ w).continuous (hφI w).continuous
      (hFormL w) (root D w) (branch D H w)
  have hmf' (w : N D.p h) :
      let i:=root D w
      let a:=branch D H w
      let hr:=radius_bounds D.frame.q_pos D.frame.q_ceil i.val (List.ofFn a.2)
      VisitCoefficientLocalNativeLag.Matches D hr.1 hr.2 false (oneClock D i a) (F w) :=
    hmf w
  have hA : 90≤D.A := by have := D.hA; omega
  refine ⟨c,θ₀,F,hSame',hC₀,hI₀,hI₀R,hc,hθ,hθI,hφ,hφI,hm₀,hmf,hmf',fun i x=>hCenter x i,?_⟩
  intro i
  obtain ⟨v,_,hV,hPhysical⟩ := VisitStackAuxiliaryActualRawCenterPrice.actual hA D.k16 rfl D.cut
    D.hk D.hsc D.hU D.hlip D.x₀ D.hmode h hh i
  have he : (fun x : State d (M D.p h)=>c i (earlier level (level i) (pack D.p h d x)))=v :=
    funext fun x=>(hCenter x i).trans ((hPhysical g₁ g₂ x).symm)
  change ∀x,‖fderiv ℝ (fun y : State d (M D.p h)=>c i (earlier level (level i) (pack D.p h d y))) x‖≤_
  rw [he]
  exact hV

end
end ColdStartV13.VisitStackAuxiliaryBPSelectedDeck
#print axioms ColdStartV13.VisitStackAuxiliaryBPSelectedDeck.actual
