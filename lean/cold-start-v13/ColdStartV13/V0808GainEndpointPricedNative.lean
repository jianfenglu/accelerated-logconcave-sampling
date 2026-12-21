import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainEndpointLayerPrice
import ColdStartV13.VisitActualFixedAncestralThird
import ColdStartV13.VisitTerminalFullArrayPack
import ColdStartV13.VisitTerminalRealizeInput
import ColdStartV13.ClockScheduledHstarPrice

/-! Finite native endpoint pricing without the auxiliary density Book.
Every compared equivalence has the literal original root and all local
stamps on the raw tape. Surjectivity of the original realization
makes this equality of the full equivalences, so the existing selected
E and its actual inverse are unchanged. -/
namespace ColdStartV13.V0808GainEndpointPricedNative
open Set ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitTerminalAllLayers (earlier full unchanged every_row)
open ColdStartV13.VisitTerminalFullArrayPack (M pack fill native right_inv)
open ColdStartV13.VisitTerminalRealizeInput (draw realized)
open ColdStartV13.VisitTerminalAllVisitChart (zeroGain)
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
open ColdStartV13.VisitFiniteRayEnvelope (centerRay)
open ColdStartV13.VisitLocalActualRayEnvelope (rayPath actualLocalReadout)
open ColdStartV13.VisitController (rootIndices)
open ColdStartV13.VisitGrid (Clock)
open ColdStartV13.VisitAncestralStack (rawTrace rawCenter)
open ColdStartV13.VisitFixedAncestralStack (actual_ancestral_stack_third_price)
open ColdStartV13.VisitRootMomentumInverse
  (primitiveWeight actual_initial_momentum_diffeomorphism_three_third_price)
open ColdStartV13.VisitLocalRankTwoInverse (actual_local_block_diffeomorphism_three_third_price)
open ColdStartV13.VisitTriangularTrace (Tape extend)
open ColdStartV13.ComparisonTableTree (rootRadius)
open ColdStartV13.ComparisonPhysicalDraws (Input comparisonZ)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitStackThirdCalculus
open ColdStartV13.VisitStackPriceCalculus
open scoped ContDiff BigOperators
noncomputable section
variable {d p h : ℕ}
local notation "X" => Space d
local notation "P" => X×X

def gatherMap (i : Clock p) (hi : i∈rootIndices p) :
    (l : List (Clock p)) → l.length≤h → B p h d→L[ℝ]Tape X l.length
  | [],_ => ContinuousLinearMap.fst ℝ P (N p h→P)
  | _::l,hl =>
    let hs : l.length<h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    (gatherMap i hi l hs.le).prod
      ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : N p h=>P) (atNode i hi l hs)).comp
        (ContinuousLinearMap.snd ℝ P (N p h→P)))

theorem gatherMap_apply (i : Clock p) (hi : i∈rootIndices p) (l : List (Clock p))
    (hl : l.length≤h) (a : B p h d) :
    gatherMap i hi l hl a=gather i hi l hl a := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hs : l.length<h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    change (gatherMap i hi l hs.le a,a.2 (atNode i hi l hs))=
      (gather i hi l hs.le a,a.2 (atNode i hi l hs))
    rw [ih hs.le]

def Stamps (D : Data d) (E : B D.p h d≃B D.p h d) : Prop :=
  ∀ g₁ g₂ (z : Input D.p (h+1) d),
    let y := E (source g₁ g₂ z)
    y.1.1=z.1.1 ∧
    y.1.2=comparisonZ g₁ g₂ z-∑j,primitiveWeight D.p D.p1 1 j •
      D.frame.force (rootRadius D.p j) (D.frame.rootSolve z.1.1 (comparisonZ g₁ g₂ z) j) ∧
    (∀ w : N D.p h,y.2 w=actualLocalReadout D.frame g₁ g₂ w.val zeroGain z)

set_option maxHeartbeats 1000000 in
theorem raw (D : Data d) (E₀ : B D.p h d≃B D.p h d) (hStamp : Stamps D E₀) :
    PricedThird E₀ ∧ Priced E₀.symm := by
  have hA : 90≤D.A := by have := D.hA;omega
  have center_exists (w : N D.p h) :
      ∃ C : B D.p h d→X, PricedThird (fun a=>C (earlier level (level w) a)) ∧
        ∀ g₁ g₂ (z : Input D.p (h+1) d),
        C (earlier level (level w) (source g₁ g₂ z))=centerRay D.frame g₁ g₂ w.val z := by
    let l := rayPath w.val
    let i := w.val.2.1
    have hL : l.length=level w := by simp [l,rayPath,level]
    have hl : l.length≤h := hL ▸ w.property.1.le
    obtain ⟨E,C,_,_,_,⟨hEF,_,hC⟩,_,hObs⟩ :=
      actual_ancestral_stack_third_price hA D.k16 rfl D.cut D.hk D.hsc D.hU D.hlip
        D.x₀ D.hmode h i l hl
    let J := gatherMap (d:=d) i w.property.2 l hl
    have hEarlier (a : B D.p h d) : J (earlier level (level w) a)=J a := by
      simp only [J,gatherMap_apply]
      exact gather_earlier i w.property.2 l hl (level w) hL.le a
    refine ⟨C ∘ E ∘ J,?_,?_⟩
    · have hEq : (fun a : B D.p h d=>(C ∘ E ∘ J) (earlier level (level w) a))=
          C ∘ E ∘ J := by
        funext a
        exact congrArg (fun x=>C (E x)) (hEarlier a)
      rw [hEq]
      exact hC.comp (hEF.comp (PricedThird.linear J))
    · intro g₁ g₂ z
      change C (E (J (earlier level (level w) (source g₁ g₂ z))))=_
      rw [hEarlier]
      change C (E (gatherMap i w.property.2 l hl (source g₁ g₂ z)))=_
      rw [gatherMap_apply,gather_source]
      let O : Tape X l.length := VisitAncestralStack.obsTrace D.frame D.p1 g₁ g₂ i z l hl
      have hTape : E (rawTrace g₁ g₂ i z l)=O := (hObs g₁ g₂ z).1
      have hCentre : C O=centerRay D.frame g₁ g₂ w.val z := (hObs g₁ g₂ z).2
      exact (congrArg (fun v : Tape X l.length=>C v) hTape).trans hCentre
  choose c hc hCenter using center_exists
  have hEach (w : N D.p h) :=
    actual_local_block_diffeomorphism_three_third_price hA D.k16 rfl D.cut
      D.hk D.hsc D.hU D.hlip D.x₀ D.hmode w.val zeroGain
  choose f hFit _ _ _ hf hi using hEach
  let L := full level c f h
  have hL : PricedThird L ∧ Priced L.symm :=
    V0808GainEndpointLayerPrice.full level c f h hc hf hi
  obtain ⟨e,hForm,_,_,_,heF,heI⟩ :=
    actual_initial_momentum_diffeomorphism_three_third_price (depth:=h)
      hA D.k16 rfl D.cut D.hk D.hsc D.hU D.hlip D.x₀ D.hmode 1 ⟨by norm_num,le_rfl⟩
  let R := extend (Equiv.refl X) (id : X→X) e
  let H := Equiv.prodCongr R (Equiv.refl (N D.p h→P))
  let F := L.trans H
  have hId : PricedThird (id : X→X) := PricedThird.linear (ContinuousLinearMap.id ℝ X)
  have hR : PricedThird R := extend_priced_third (Equiv.refl X) id _ hId hId heF
  have hRI : Priced R.symm :=
    (extend_priced (Equiv.refl X) id _ hId.price hId.price hId.price heF.price heI).2
  let fst := ContinuousLinearMap.fst ℝ P (N D.p h→P)
  let snd := ContinuousLinearMap.snd ℝ P (N D.p h→P)
  have hH : PricedThird H := (hR.comp (PricedThird.linear fst)).pair (PricedThird.linear snd)
  have hHI : Priced H.symm := (hRI.comp (Priced.linear fst)).pair (Priced.linear snd)
  have hF : PricedThird F := hH.comp hL.1
  have hFI : Priced F.symm := hL.2.comp hHI
  have hFirst (a : B D.p h d) : (F a).1=(a.1.1,e a.1.1 a.1.2) := by
    change ((L a).1.1,e (L a).1.1 (L a).1.2)=_
    rw [show (L a).1=a.1 from unchanged level c f h a]
  have hRows (g₁ g₂ : ℝ) (z : Input D.p (h+1) d) (w : N D.p h) :
      (F (source g₁ g₂ z)).2 w=actualLocalReadout D.frame g₁ g₂ w.val zeroGain z := by
    change (L (source g₁ g₂ z)).2 w=_
    change (full level c f h (source g₁ g₂ z)).2 w=_
    rw [every_row]
    simp only [show level w<h from w.property.1,ite_true,hCenter]
    exact (hFit w g₁ g₂ z).symm
  have hEq : E₀=F := by
    apply Equiv.ext
    intro a
    let z := draw 0 0 a
    have hz : source 0 0 z=a := realized 0 0 a
    rw [←hz]
    obtain ⟨hx,hr,hw⟩ := hStamp 0 0 z
    have hFst : (F (source 0 0 z)).1=(z.1.1,e z.1.1 (comparisonZ 0 0 z)) :=
      hFirst (source 0 0 z)
    have hfx := congrArg (fun v : P=>v.1) hFst
    have hfr := congrArg (fun v : P=>v.2) hFst
    apply Prod.ext (Prod.ext (hx.trans hfx.symm) (hr.trans (hfr.trans (hForm _ _)).symm))
    funext w
    exact (hw w).trans (hRows 0 0 z w).symm
  have hPrice : PricedThird F ∧ Priced F.symm := ⟨hF,hFI⟩
  exact hEq.symm ▸ hPrice

theorem actual (D : Data d) (E : B D.p h d≃B D.p h d) (hStamp : Stamps D E) :
    PricedThird (native E) ∧ Priced (native E).symm := by
  obtain ⟨hF,hI⟩ := raw D E hStamp
  exact ⟨parallel_priced_third _ _ (right_inv D.p h d) E hF,
    (parallel_priced _ _ (right_inv D.p h d) E hF.price hI).2⟩
end
end ColdStartV13.V0808GainEndpointPricedNative
#assert_standard_axioms ColdStartV13.V0808GainEndpointPricedNative.raw
#assert_standard_axioms ColdStartV13.V0808GainEndpointPricedNative.actual
#print axioms ColdStartV13.V0808GainEndpointPricedNative.actual
