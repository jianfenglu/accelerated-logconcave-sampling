import ColdStartV13.VisitPostChartAbsoluteCompletion
import ColdStartV13.VisitTerminalSharpTree
import ColdStartV13.VisitTerminalRawCenter
import ColdStartV13.VisitTerminalDeltaChart
import ColdStartV13.VisitTerminalRadiusFloor
import ColdStartV13.VisitTerminalRootPrice
import ColdStartV13.VisitTerminalActualTreeShear
import ColdStartV13.VisitTerminalSharpAll
namespace ColdStartV13.VisitPostChartGatedTree
open Set
open ColdStartV13.VisitTerminalBlockPrice ColdStartV13.VisitTerminalCenterBudget ColdStartV13.VisitTerminalDeltaChart
open ColdStartV13.VisitFreshRootHigher ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshPhysicalTriple
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLayers ColdStartV13.VisitTerminalTreePrice
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitTriangularTrace ColdStartV13.VisitAncestralStack
open ColdStartV13.VisitFiniteRayEnvelope ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitLocalRankTwoInverse
open ColdStartV13.GainActualForwardClock ColdStartV13.GibbsCurvature ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitTerminalAllVisitChart ColdStartV13.VisitTerminalWholePrice
open ColdStartV13.VisitShift ColdStartV13.Quadrature ColdStartV13.QuadratureError
open scoped NNReal
noncomputable section
set_option maxHeartbeats 750000
open ColdStartV13.VisitTerminalSharpTree
theorem actual {d A K s:ℕ} {κ:ℝ} (hA:90≤A) (hK:16≤K) (hdy:K=2^s) (hCut:A^2≤K)
    {U:Space d→ℝ} (hk:1≤κ) (hsc:StrongConvexOn univ κ⁻¹ U) (hU:ContDiff ℝ 1 U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀:Space d) (hm:∀x,U x₀≤U x)
    (depth:ℕ) (hd:depth≤K) (mask:N (s*A) depth→Option UBox) :
    let F := posteriorFrame hA hK hdy hCut hk hsc hU hLip x₀ hm
    ∃ E:B (s*A) depth d≃B (s*A) depth d,ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm ∧
      Price E 2 (hcap A K hK) ∧ LipschitzWith 2 E.symm ∧ (∀x,(E x).1=x.1) ∧
      ∀ g₁ g₂ (z:Input (s*A) (depth+1) d) (w:N (s*A) depth),
        (E (source g₁ g₂ z)).2 w=match mask w with
          | none => (source g₁ g₂ z).2 w
          | some u => actualLocalReadout F g₁ g₂ w.val u z := by
  intro F
  let p := s*A
  let b := D A K hK
  have hq := (scheduled_row_inputs hA hK hdy hCut).2
  have center (w:N p depth) : ∃ C:B p depth d→Space d,ContDiff ℝ 3 C ∧ Price C (lg K) (hs K K b) ∧
      ∀g₁ g₂ (z:Input p (depth+1) d),C (earlier level (level w) (source g₁ g₂ z))=centerRay F g₁ g₂ w.val z := by
    let l := rayPath w.val
    have hL : l.length=level w := by simp [l,rayPath,level]
    have hl : l.length≤depth := hL ▸ w.property.1.le
    obtain ⟨C,hC,hP,hE,hR⟩ := VisitTerminalRawCenter.actual hA hK hdy hCut hk hsc hU hLip x₀ hm depth hd w.val.2.1 w.property.2 l hl
    have H : (l.length:ℝ≥0)≤K := by exact_mod_cast hl.trans hd
    refine ⟨C,hC,hP.enlarge (by unfold lg; gcongr) (by unfold hs; gcongr),?_⟩
    intro g₁ g₂ z; rw [hE _ hL.le _,hR]; rfl
  choose C hC hP hR using center
  have block (w:N p depth) : ∀ mode:Option UBox,∃ f:Space d→(Space d×Space d)≃(Space d×Space d),
      ContDiff ℝ 3 (fun x:Space d×(Space d×Space d)=>f x.1 x.2) ∧
      ContDiff ℝ 3 (fun x:Space d×(Space d×Space d)=>(f x.1).symm x.2) ∧
      Price (fun x:Space d×(Space d×Space d)=>f x.1 x.2-x.2) b (vcap A K hK) ∧
      ∀g₁ g₂ (z:Input p (depth+1) d),
        f (centerRay F g₁ g₂ w.val z) ((source g₁ g₂ z).2 w) =
          match mode with
            | none => (source g₁ g₂ z).2 w
            | some u => actualLocalReadout F g₁ g₂ w.val u z := by
    intro mode
    cases mode with
    | none =>
      refine ⟨fun _=>Equiv.refl _,contDiff_snd,contDiff_snd,?_,fun _ _ _=>rfl⟩
      have he:(fun x:Space d×(Space d×Space d)=>((Equiv.refl _) x.2)-x.2)=fun _=>0 := by funext x;simp
      rw [he]
      exact (Price.linear (0:(Space d×(Space d×Space d))→L[ℝ](Space d×Space d)) (L:=0) (by simp)).enlarge zero_le zero_le
    | some u =>
      obtain ⟨f,hfit,hFor,hf,hi⟩:=actual_local_block_diffeomorphism_three hA hK hdy hCut hk hsc hU hLip x₀ hm w.val u
      refine ⟨f,hf,hi,?_,fun g₁ g₂ z=>(hfit g₁ g₂ z).symm⟩
      let l := rayPath w.val
      let r := radius (Precision.q A K) w.val.2.1 l
      have hr := radius_bounds F.q_pos F.q_ceil w.val.2.1 l
      let φ := fun z:Triple (Fin d)=>correction F hr.1 hr.2 u z.1 z.2
      have hfP := (raw_pair hA hK hdy hCut hk hr.1 hr.2 hU hsc hLip x₀ hm u).2
      have he : (fun x:Space d×(Space d×Space d)=>f x.1 x.2-x.2)=φ := by
        funext x
        have h : f x.1 x.2=x.2+φ x := by rw [hFor];rfl
        rw [h,add_sub_cancel_left]
      rw [he]; apply hfP.enlarge le_rfl
      have hh : l.length≤K := (show l.length=level w by simp [l,rayPath,level]) ▸ w.property.1.le.trans hd
      have hl := VisitTerminalRadiusFloor.price hq.1 (hq.2.1.trans (by norm_num)) w.val.2.1 l hh
      apply NNReal.coe_le_coe.mp
      change 6*(b:ℝ)/r≤12*(b:ℝ)*((Precision.q A K)⁻¹^2)^K
      rw [div_eq_mul_inv]
      nlinarith only [mul_le_mul_of_nonneg_left hl b.coe_nonneg]
  choose f hf hi hQ hfit using fun w=>block w (mask w)
  let E := full level C f depth
  have hj := jets level C hC f hf hi depth
  have H := delta level C f hP hQ depth
  have hL : 1≤lg K := by apply NNReal.coe_le_coe.mp; push_cast [lg];linarith only [show 0≤(K:ℝ) by positivity]
  have hb : ((b*max (lg K) 1:ℝ≥0):ℝ)≤1/2 := by
    rw [max_eq_left hL]; change (b:ℝ)*(4*((K:ℝ)+1))≤1/2; linarith only [small hA hK hdy hCut]
  have hId : Price (id:B p depth d→B p depth d) 1 0 := Price.linear (ContinuousLinearMap.id ℝ _) ContinuousLinearMap.norm_id_le
  have hpE : Price E 2 (hcap A K hK) := by
    have hh := hId.add H
    have he : ⇑E=id+(fun x=>E x-x) := by funext x; simp
    rw [he]; apply hh.enlarge _ (by simp [hcap,b])
    apply NNReal.coe_le_coe.mp; change 1+((b*max (lg K) 1:ℝ≥0):ℝ)≤2; linarith only [hb]
  refine ⟨E,hj.1,hj.2,hpE,inv_two E hb H.lip,unchanged level C f depth,?_⟩
  intro g₁ g₂ z w
  rw [every_row]; simp only [show level w<depth from w.property.1,ite_true,hR]
  exact hfit w g₁ g₂ z
end
end ColdStartV13.VisitPostChartGatedTree
#print axioms ColdStartV13.VisitPostChartGatedTree.actual

namespace ColdStartV13.VisitPostChartGatedHead
open Set
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitAncestralStack ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.VisitFiniteRayEnvelope ColdStartV13.VisitLocalReadoutGrowth ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllVisitChart
open ColdStartV13.GainActualForwardClock ColdStartV13.GibbsCurvature ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitContinuousReadoutGrowth
noncomputable section
set_option maxHeartbeats 900000
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
open ColdStartV13.VisitTerminalActualTreeShear ColdStartV13.VisitStackPriceCalculus
open ColdStartV13.VisitFreshRootHigher ColdStartV13.VisitTerminalBlockPrice ColdStartV13.VisitTerminalCenterBudget ColdStartV13.VisitTerminalSharpTree
open scoped NNReal
open ColdStartV13.VisitTerminalSharpShear ColdStartV13.VisitTerminalCenterBase ColdStartV13.VisitTerminalTreePrice
theorem actual {d A K s : ℕ} {κ : ℝ} (hA : 90≤A) (hK : 16≤K) (hdy:K=2^s) (hCut:A^2≤K)
    {U:Space d→ℝ} (hk:1≤κ) (hSC:StrongConvexOn univ κ⁻¹ U) (hU:ContDiff ℝ 1 U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀:Space d) (hmode:∀x,U x₀≤U x) (depth:ℕ) (hd:depth≤K)
    (v:ℝ) (hv:v∈Icc (0:ℝ) 1) (mask:N (s*A) depth→Option UBox) :
    let p:=s*A
    let F:=posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp:=(scheduled_row_inputs hA hK hdy hCut).1
    ∃ E:B p depth d≃B p depth d,ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm ∧
      Price E 8 (cap A K hK) ∧ LipschitzWith 8 E.symm ∧ ∀ g₁ g₂ (z:Input p (depth+1) d),
        let y:=E (source g₁ g₂ z)
        y.1.1=z.1.1 ∧ y.1.2=comparisonZ g₁ g₂ z-∑j,primitiveWeight p hp v j • F.force (rootRadius p j)
          (F.rootSolve z.1.1 (comparisonZ g₁ g₂ z) j) ∧
        rootReadout F g₁ g₂ v z=z.1.1+(v/2) • y.1.2 ∧
        ∀w:N p depth,y.2 w=match mask w with
          | none => (source g₁ g₂ z).2 w
          | some u => actualLocalReadout F g₁ g₂ w.val u z := by
  intro p F hp
  obtain ⟨L,hL,hLi,hLF,hLI,hbase,hfit⟩ := VisitPostChartGatedTree.actual hA hK hdy hCut hk hSC hU hLip x₀ hmode depth hd mask
  obtain ⟨e,hout,hread,he,hei,_,_⟩ := actual_initial_momentum_diffeomorphism_three_price (depth:=depth) hA hK hdy hCut hk hSC hU hLip x₀ hmode v hv
  let R := extend (Equiv.refl (Space d)) (id : Space d→Space d) e
  have hR := extend_jets (Equiv.refl (Space d)) id e contDiff_id contDiff_id contDiff_id he hei
  let P := Equiv.prodCongr R (Equiv.refl (N p depth→Space d×Space d))
  have hP : ContDiff ℝ 3 P := (hR.1.comp contDiff_fst).prodMk contDiff_snd
  have hPi : ContDiff ℝ 3 P.symm := (hR.2.comp contDiff_fst).prodMk contDiff_snd
  let b := VisitTerminalBlockPrice.D A K hK
  let δ := fun y:Space d×Space d=> -(∑j,primitiveWeight p hp v j • F.force (rootRadius p j) (F.rootSolve y.1 y.2 j))
  have hδ := (VisitTerminalRootPrice.raw_root hA hK hdy hCut hk hU hSC hLip x₀ hmode v hv).2
  have heq (x z:Space d) : e x z=z+δ (x,z) := by rw [hout]; rfl
  have hs := small hA hK hdy hCut
  have hb : (b:ℝ)≤1/2 := by
    change (b:ℝ)*((K:ℝ)+1)≤1/8 at hs
    nlinarith only [hs,mul_nonneg b.coe_nonneg (show 0≤(K:ℝ) by positivity)]
  obtain ⟨hr,hir⟩:=VisitTerminalTerminalHead.core e δ heq hb hδ
  have hrow : Price (fun x:B p depth d=>R x.1) 2 (3*b) := by simpa [Function.comp_def] using hr.comp (fst_price (E:=Space d×Space d) (F:=N p depth→Space d×Space d))
  have hPP : Price P 4 (6*b) := by
    have hp₂ : Price (fun x:B p depth d=>((R x.1),x.2)) 2 (3*b) :=by simpa using pair hrow (snd_price (E:=Space d×Space d) (F:=N p depth→Space d×Space d))
    exact hp₂.enlarge (by norm_num) (mul_le_mul_of_nonneg_right (by norm_num) (show (0:ℝ≥0)≤b from zero_le))
  have hPiP : LipschitzWith 4 P.symm := by
    have ht : LipschitzWith 2 (fun x:B p depth d=>R.symm x.1) :=by simpa [Function.comp_def] using hir.comp (fst_price (E:=Space d×Space d) (F:=N p depth→Space d×Space d)).lip
    have h' : LipschitzWith 2 (fun x:B p depth d=>(R.symm x.1,x.2)) :=by simpa using ht.prodMk (snd_price (E:=Space d×Space d) (F:=N p depth→Space d×Space d)).lip
    exact h'.weaken (by norm_num)
  have hff : Price (L.trans P) 8 (cap A K hK) := by
    change Price (⇑P ∘ ⇑L) 8 _
    rw [show cap A K hK=4*hcap A K hK+(6*b)*(2:ℝ≥0)^2 by unfold cap;dsimp only [b];ring]
    simpa only [show (4:ℝ≥0)*2=8 by norm_num] using hPP.comp hLF
  have hii : LipschitzWith 8 (L.trans P).symm := by
    change LipschitzWith 8 (⇑L.symm ∘ ⇑P.symm)
    simpa only [show (2:ℝ≥0)*4=8 by norm_num] using hLI.comp hPiP
  refine ⟨L.trans P,hP.comp hL,hLi.comp hPi,hff,hii,?_⟩
  intro g₁ g₂ z y
  have hZ : y.1.2=e z.1.1 (comparisonZ g₁ g₂ z) := by
    change e (L (source g₁ g₂ z)).1.1 (L (source g₁ g₂ z)).1.2=_
    rw [hbase];rfl
  have hX : y.1.1=z.1.1 := by change (L (source g₁ g₂ z)).1.1=z.1.1;rw [hbase];rfl
  exact ⟨hX,hZ.trans (hout _ _),(hread g₁ g₂ z).trans (by rw [hZ]),hfit g₁ g₂ z⟩
end
end ColdStartV13.VisitPostChartGatedHead
#print axioms ColdStartV13.VisitPostChartGatedHead.actual

namespace ColdStartV13.VisitPostChartGatedNative
open ColdStartV13.VisitFiniteRayEnvelope ColdStartV13.VisitLocalReadoutGrowth ColdStartV13.VisitRootMomentumInverse ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open Set MeasureTheory
open ColdStartV13.VisitStackPriceCalculus
open scoped NNReal
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitTerminalActualTreeShear ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitTerminalRealizeInput
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitTerminalAllVisitChart
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableBounds ColdStartV13.GibbsCurvature
open ColdStartV13.GainActualForwardClock ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitContinuousReadoutGrowth
open ColdStartV13.ExponentialSquareMoment ColdStartV13.RelativeDeBruijn

open ColdStartV13.VisitPostChartFourthTransport ColdStartV13.VisitPostChartPhysicalRaw ColdStartV13.VisitPostChartSpatial
open Module InnerProductSpace
open scoped ENNReal Gradient
noncomputable section
set_option maxHeartbeats 1100000
open ColdStartV13.VisitPostChartEveryStep ColdStartV13.VisitPostChartManuscriptCost ColdStartV13.VisitPostChartGeometricCost
open ColdStartV13.QuadratureError ColdStartV13.Quadrature ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitTriangularTrace ColdStartV13.VisitAncestralStack
open ColdStartV13.VisitTerminalSharpShear ColdStartV13.VisitTerminalSharpTree ColdStartV13.VisitTerminalBlockPrice
theorem actual {d A K s : ℕ} {κ : ℝ} (hA : 90≤A) (hK : 16≤K) (hdy:K=2^s) (hCut:A^2≤K)
    {U:Space d→ℝ} (hk:1≤κ) (hSC:StrongConvexOn univ κ⁻¹ U) (hU:ContDiff ℝ 1 U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀:Space d) (hmode:∀x,U x₀≤U x) (depth:ℕ) (hd:depth≤K)
    (v:ℝ) (hv:v∈Icc (0:ℝ) 1) (mask:N (s*A) depth→Option UBox) :
    let p := s*A
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp:=(scheduled_row_inputs hA hK hdy hCut).1
    let n := M p depth
    let last := Fin.last (physicalCount p depth+VisitTerminalAllLabels.size p depth)
    ∃ C:State d n≃State d n,ContDiff ℝ 3 C ∧ ContDiff ℝ 3 C.symm ∧
      (∀x,‖fderiv ℝ (⇑C.symm) x‖≤1+9*((n:ℝ)+1)) ∧ (∀x,‖fderiv ℝ (fderiv ℝ (⇑C)) x‖≤((n:ℝ)+1)*(cap A K hK:ℝ)) ∧
      (∀x,peek last (C x)=peek last x) ∧ (∀x w,C (x+atom last w)=C x+atom last w) ∧
      ∀ g₁ g₂ x,let z := draw g₁ g₂ (pack p depth d x)
        (C x).1=x.1 ∧ peek (slot none) (C x)=comparisonZ g₁ g₂ z-∑j,primitiveWeight p hp v j • F.force (rootRadius p j)
            (F.rootSolve z.1.1 (comparisonZ g₁ g₂ z) j) ∧
          rootReadout F g₁ g₂ v z=x.1+(v/2) • peek (slot none) (C x) ∧
          ∀w:N p depth,(peek (slot (some (.inl w))) (C x),peek (slot (some (.inr w))) (C x)) =
            match mask w with
            | none => (peek (slot (some (.inl w))) x,peek (slot (some (.inr w))) x)
            | some u => actualLocalReadout F g₁ g₂ w.val u z := by
  intro p F hp n last
  obtain ⟨E,he,hi,heP,hiP,himp⟩ := VisitPostChartGatedHead.actual hA hK hdy hCut hk hSC hU hLip x₀ hmode depth hd v hv mask
  obtain ⟨hC,hI,hR,hS,hT⟩ := VisitTerminalFullArrayPack.actual E he hi
  obtain ⟨hF,hInv⟩ := VisitTerminalAmbientPrice.ambient E heP hiP
  have hH (x:State d n) := ((hC.fderiv_right (m:=1) (by norm_num)).differentiable_one x).hasFDerivAt.le_of_lipschitz hF.dlip
  refine ⟨VisitTerminalFullArrayPack.native E,hC,hI,fun x=>(hI.differentiable (by norm_num) x).hasFDerivAt.le_of_lipschitz hInv,hH,hS,hT,?_⟩
  intro g₁ g₂ x z
  obtain ⟨hx,hb,hr,hAll⟩ := himp g₁ g₂ z
  have hz : source g₁ g₂ z=pack p depth d x := realized g₁ g₂ _
  rw [hz,← hR] at hx hb hr hAll
  exact ⟨hx,hb,hr,hAll⟩
end
end ColdStartV13.VisitPostChartGatedNative
#print axioms ColdStartV13.VisitPostChartGatedNative.actual

