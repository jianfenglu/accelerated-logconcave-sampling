import ColdStartV13.VisitStackWholeTreeScaledRestrict
import ColdStartV13.VisitStackWholeTreeScaledInverse
import ColdStartV13.VisitStackWholeTreeRestriction
import ColdStartV13.VisitStackWholeTreePhysicalRadius
import ColdStartV13.VisitMeanForceAncestralLiteralChronology
import ColdStartV13.VisitStackScheduledRoutedBudget

namespace ColdStartV13.VisitStackWholeTreePaidRead
open ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackTapeIso
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackArrayRows
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackArrayScale ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackScaledObservedRead
open ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackDisplacement
open ColdStartV13.VisitNativeChronologicalBridge ColdStartV13.VisitPhysicalDiagonalMark
open ColdStartV13.VisitStackWholeTreeScaledRestrict
open scoped NNReal
noncomputable section
variable {d m n : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "S" => State d m

/-- True entering center along the original paid path. The scale on the
assembled inverse is the global physical diagonal, whereas the center
sees only its actual ancestor ports. -/
theorem entering (r : Slots m n) (R : Radii n) (P : Program X n)
    (s : Fin m→ℝ) (hs : ∀j,s j≠0) (hMatch : ∀i,s (label r i)=relativeRadius R i)
    (c : S→X) (hc : ∀y,c y=center P (chart P (r.pack y)))
    (C : S≃S) {A₀ B₀ : NNReal}
    (hCenter : LipschitzWith A₀ (center (scaled R P)))
    (hChart : LipschitzWith B₀ (chart (scaled R P))) :
    let L := (ContinuousLinearEquiv.refl ℝ X).prodCongr (scale (d:=d) s hs)
    let C₀ := (L.symm.toEquiv.trans C).trans L.toEquiv
    LipschitzWith 2 C₀.symm →
    LipschitzWith ((A₀*B₀)*2) (fun y : S=>c (C.symm (L.symm y))) := by
  intro L C₀ hI
  let Q : S→L[ℝ]Tape X n := (packCLM n).comp (selectPair r)
  have hQ : ‖Q‖≤1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (packCLM_norm_le n) (select_norm r) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hQL : LipschitzWith 1 Q := Q.lipschitzWith.weaken (NNReal.coe_le_coe.mp hQ)
  have he (w : S) : Q (L w)=scaleTape R (r.pack w) := by
    have h := scale_pull r R s hs hMatch w.1 w.2
    change selectPair r (L w)=scalePair R (selectPair r w) at h
    change packCLM n (selectPair r (L w))=_
    rw [h,packCLM_apply]
    change pack (selectPair r w).1 (forward R (selectPair r w).2)=_
    rw [pack_forward]
    have hPack : pack (selectPair r w).1 (selectPair r w).2 = r.pack w := by
      calc
        _=packCLM n (selectPair r w) := (packCLM_apply n _ _).symm
        _=(tapeIso (E:=X) n) ((tapeIso (E:=X) n).symm (r.pack w)) := rfl
        _=_ := ContinuousLinearEquiv.apply_symm_apply _ _
    rw [hPack]
  have hEq : (fun y : S=>c (C.symm (L.symm y)))=
      center (scaled R P) ∘ chart (scaled R P) ∘ Q ∘ ⇑C₀.symm := by
    funext y
    let w := C.symm (L.symm y)
    change c w=center (scaled R P) (chart (scaled R P) (Q (L w)))
    rw [hc,he,(center_and_chart_conjugate R P).2,(center_and_chart_conjugate R P).1]
  rw [hEq]
  simpa only [one_mul,mul_one,mul_assoc] using hCenter.comp (hChart.comp (hQL.comp hI))

/-- The paid observed-array part of a row reads exactly the same
scaled output coordinates, not the unscaled physical inverse. -/
theorem output_lip (s : Fin m→ℝ) (hs : ∀j,s j≠0) (k : Fin m) :
    LipschitzWith 1
      (fun y : S=>s k • readBlock k ((scale (d:=d) s hs).symm y.2)) := by
  have hEq : (fun y : S=>s k • readBlock k ((scale (d:=d) s hs).symm y.2))=
      fun y=>readBlock k y.2 := by
    funext y
    have h := scaled_read s hs ((scale (d:=d) s hs).symm y.2) k
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    exact h.symm
  rw [hEq]
  let P : S→L[ℝ]X := (readBlock k).comp (ContinuousLinearMap.snd ℝ X Y)
  have hP : ‖P‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    rw [one_mul]
    change ‖readBlock k y.2‖≤‖y‖
    have hNorm : ‖readBlock k y.2‖≤‖y.2‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [full_energy]
      exact Finset.single_le_sum (fun j _=>sq_nonneg ‖readBlock j y.2‖) (Finset.mem_univ k)
    exact hNorm.trans (norm_snd_le y)
  exact P.lipschitzWith.weaken (NNReal.coe_le_coe.mp hP)

end
end ColdStartV13.VisitStackWholeTreePaidRead
#print axioms ColdStartV13.VisitStackWholeTreePaidRead.entering
#print axioms ColdStartV13.VisitStackWholeTreePaidRead.output_lip

namespace ColdStartV13.VisitStackOriginalPaidEntering
open Set ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitAncestralStack (rayAt rayPath_rayAt rawCenter centerRay_eq_raw rawTrace obsTrace)
open ColdStartV13.VisitFiniteRayEnvelope (centerRay)
open ColdStartV13.VisitLocalActualRayEnvelope (rayPath)
open ColdStartV13.VisitStackScaledPath (center chart center_affine_price uniform_prefix)
open ColdStartV13.VisitStackScaleConjugacy (scaled)
open ColdStartV13.VisitStackDisplacement (displacement)
open ColdStartV13.VisitStackScheduleNativeProbe (rowPrice)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M key_injective)
open ColdStartV13.VisitStackAuxiliaryFullChronology (fullSlots atNode)
open ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitNativeChronologicalBridge (label relativeRadius)
open ColdStartV13.VisitStackWholeTreePhysicalRadius (physicalRadius bounds on_path)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitTerminalFullArrayPack (pack)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open scoped NNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- The actual entering center on every original full-tree observation
has bounded slope with respect to the exact diagonal-paid observed
array. The true ancestor tags certify the radii, including repeated
physical Z coordinates; no reciprocal minimum radius is charged. -/
theorem actual (D : Data d) (g₁ g₂ : ℝ) :
    let h := D.H-1
    let S := State d (M D.p h)
    let r := physicalRadius D.q (p:=D.p) (h:=h)
    let hr := fun j=>(bounds D.frame j).1.ne'
    let L := (ContinuousLinearEquiv.refl ℝ X).prodCongr (scale (d:=d) r hr)
    ∀ (C : S≃S),
      LipschitzWith 2 ((L.symm.toEquiv.trans C).trans L.toEquiv).symm →
      ∀ w : N D.p h,
        LipschitzWith (4*(2+2*(D.k:NNReal)))
          (fun y : S=>centerRay D.frame g₁ g₂ w.val (draw g₁ g₂ (pack D.p h d (C.symm (L.symm y))))) := by
  intro h S r hr L C hInv w
  let i := w.val.2.1
  let l := rayPath w.val
  have hi : i∈VisitController.rootIndices D.p := w.property.2
  have hl : l.length<h := by simpa only [l,rayPath,List.length_ofFn] using w.property.1
  have hh : h≤D.k := (Nat.sub_le D.H 1).trans (show D.H≤D.k from Nat.div_le_self _ _)
  have hA : 90≤D.A := by have := D.hA; omega
  have hn : l.length≤D.k := hl.le.trans hh
  obtain ⟨R,P,_,_,_,_,hW,hSmall,_,_,_,hTag,hReads⟩ :=
    VisitActualStackFullWitness.actual_ancestral_fibre_with_literal_chronology
      (A:=D.A) (K:=D.k) (s:=D.s) hA D.k16 rfl D.cut D.hk D.hsc D.hU D.hlip D.x₀ D.hmode h i l hl.le
  let P₀ := scaled R P
  let Q := rowPrice D.A D.k D.k16
  have hSmall' : VisitStackScaledPath.smallBlocks Q P₀ := hSmall
  have hK : (Q:ℝ)*(2*(2+2*(D.k:ℝ)))≤1/4 :=
    (VisitStackScheduledRoutedBudget.actual_budget hA D.k16 rfl D.cut hn).2.1
  have hCap : Q*(2*(2+2*(D.k:NNReal)))≤1/4 := by exact_mod_cast hK
  have hQ : Q≤(1/4:NNReal) := by
    have h₁ : (1:ℝ)≤2*(2+2*(D.k:ℝ)) := by
      linarith [show (0:ℝ)≤D.k by positivity]
    exact NNReal.coe_le_coe.mp ((le_mul_of_one_le_right Q.coe_nonneg h₁).trans hK)
  have hD := uniform_prefix P₀ hn hW hSmall' (NNReal.coe_le_coe.mp (by norm_num : ((1/4:NNReal):ℝ)≤1)) hQ hCap
  have hChart : LipschitzWith 2 (chart P₀) := by
    have hT : (fun y=>y+displacement (chart P₀) y)=chart P₀ := by
      funext y
      unfold displacement
      abel
    have hL := LipschitzWith.id.add hD
    change LipschitzWith (1+1/4:NNReal) (fun y=>y+displacement (chart P₀) y) at hL
    rw [hT] at hL
    exact hL.weaken (NNReal.coe_le_coe.mp (by norm_num : ((1+1/4:NNReal):ℝ)≤2))
  have hm : ∀j,r (label (fullSlots i hi l hl.le) j)=relativeRadius R j :=
    on_path hi hTag hl.le
  let c := fun y : S=>centerRay D.frame g₁ g₂ w.val (draw g₁ g₂ (pack D.p h d y))
  have hc (y : S) : c y=center P (chart P ((fullSlots i hi l hl.le).pack y)) := by
    let z := draw g₁ g₂ (pack D.p h d y)
    have hw₀ : atNode i hi l hl=w := by
      apply key_injective
      change ComparisonTableTree.Frame.nodePath i (rayPath (rayAt i l hl.le))=
        ComparisonTableTree.Frame.nodePath i (rayPath w.val)
      rw [rayPath_rayAt]
    have hw : rayAt i l hl.le=w.val := congrArg Subtype.val hw₀
    have hTape : (fullSlots i hi l hl.le).pack y=rawTrace g₁ g₂ i z l :=
      VisitStackWholeTreeNativeRestriction.pack_draw i hi l hl.le g₁ g₂ y
    have hObs : chart P (rawTrace g₁ g₂ i z l)=obsTrace D.frame D.p1 g₁ g₂ i z l hl.le :=
      (hReads g₁ g₂ z).1
    have hC : center P (obsTrace D.frame D.p1 g₁ g₂ i z l hl.le)=rawCenter D.frame g₁ g₂ i l z :=
      (hReads g₁ g₂ z).2
    calc
      _=centerRay D.frame g₁ g₂ (rayAt i l hl.le) z := by rw [hw]
      _=rawCenter D.frame g₁ g₂ i l z := centerRay_eq_raw D.frame g₁ g₂ i l hl.le z
      _=_ := hC.symm.trans (congrArg (center P) ((congrArg (chart P) hTape).trans hObs)).symm
  have hPrice := VisitStackWholeTreePaidRead.entering (fullSlots i hi l hl.le) R P r hr hm
    c hc C (center_affine_price P₀ hW) hChart hInv
  have hMon : ((2+2*(l.length:NNReal))*2)*2≤4*(2+2*(D.k:NNReal)) := by
    have hLen : (l.length:NNReal)≤(D.k:NNReal) := by exact_mod_cast hn
    calc
      _=4*(2+2*(l.length:NNReal)) := by ring
      _≤_ := by gcongr
  exact hPrice.weaken hMon

end
end ColdStartV13.VisitStackOriginalPaidEntering
#print axioms ColdStartV13.VisitStackOriginalPaidEntering.actual
