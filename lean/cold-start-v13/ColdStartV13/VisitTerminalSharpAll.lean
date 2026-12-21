import ColdStartV13.VisitTerminalShearPrice
import ColdStartV13.VisitTerminalCenterBase
import ColdStartV13.VisitTerminalDeltaChart
import ColdStartV13.VisitTerminalArrayNorm
import ColdStartV13.VisitTerminalPhysicalPrice
import ColdStartV13.VisitTerminalUnitMoment
import ColdStartV13.VisitTerminalSharpTree
import ColdStartV13.VisitTerminalRootPrice
import ColdStartV13.VisitTerminalActualTreeShear
import ColdStartV13.VisitTerminalFullArrayPack
import ColdStartV13.VisitTerminalRealizeInput
import ColdStartV13.VisitTerminalOriginalRead
namespace ColdStartV13.VisitTerminalTerminalHead
open ColdStartV13.VisitTerminalActualTreeShear ColdStartV13.VisitTerminalCenterBase
open ColdStartV13.VisitTerminalDeltaChart ColdStartV13.VisitFreshRootHigher ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitTerminalTreePrice
open scoped NNReal
noncomputable section
set_option maxHeartbeats 400000
variable {D T:Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup T] [NormedSpace ℝ T]
def L (c:ℝ) : (D×D)→L[ℝ](D×D) := ((ContinuousLinearMap.fst ℝ D D)+c • ContinuousLinearMap.snd ℝ D D).prod (ContinuousLinearMap.snd ℝ D D)
theorem normL (c:ℝ) (hc:|c|≤1) : ‖L (D:=D) c‖≤2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num); intro x
  change max ‖x.1+c • x.2‖ ‖x.2‖≤_
  have h1 : ‖x.1‖≤‖x‖ := le_max_left _ _
  have h2 : ‖x.2‖≤‖x‖ := le_max_right _ _
  apply max_le
  · refine (norm_add_le _ _).trans ?_; rw [norm_smul,Real.norm_eq_abs]
    linarith only [h1,h2,mul_le_mul_of_nonneg_right hc (norm_nonneg x.2)]
  · linarith only [h2,norm_nonneg x]
def head (f:D→D≃D) : (D×D)≃(D×D) := (extend (Equiv.refl D) id f).trans (shear (1/2))
def pad (f:D→D≃D) : ((D×D)×T)≃((D×D)×T) := Equiv.prodCongr (head f) (Equiv.refl T)
theorem core (f:D→D≃D) (δ:D×D→D) (h:∀x z, f x z=z+δ (x,z)) {b:ℝ≥0} (hb:(b:ℝ)≤1/2)
    (hp:Price δ b (3*b)) :
    let J := extend (Equiv.refl D) (id:D→D) f
    Price (fun x:D×D=>J x) 2 (3*b) ∧ LipschitzWith 2 (fun x:D×D=>J.symm x) := by
  intro J
  have hzero : Price (fun _:D×D=>(0:D)) 0 0 := Price.linear (0:(D×D)→L[ℝ]D) (by simp)
  have he (x:D×D) : J x-x=(0,δ x) := by
    refine Prod.ext (sub_self _) ?_
    change f x.1 x.2-x.2=_; rw [h,add_sub_cancel_left]
  have hD : Price (fun x:D×D=>J x-x) b (3*b) := by rw [funext he]; simpa using pair hzero hp
  have hId : Price (id:D×D→D×D) 1 0 := Price.linear (ContinuousLinearMap.id ℝ _) ContinuousLinearMap.norm_id_le
  refine ⟨?_,inv_two J hb hD.lip⟩
  have hh : (fun x:D×D=>J x)=id+(fun x=>J x-x) := by funext x; change J x=x+(J x-x);abel
  rw [hh]
  apply (hId.add hD).enlarge _ (by simp)
  apply NNReal.coe_le_coe.mp; change 1+(b:ℝ)≤2;linarith
theorem shears : Price (fun x:D×D=>shear (1/2) x) 2 0 ∧ LipschitzWith 2 (fun x:D×D=>(shear (1/2)).symm x) := by
  have heF : (fun x:D×D=>shear (1/2) x)= ⇑(L (D:=D) (1/2)) := by funext x; rfl
  rw [heF]
  refine ⟨Price.linear (L (D:=D) (1/2)) (normL (D:=D) (1/2) (by norm_num)),?_⟩
  have hpN : Price (L (D:=D) (-(1/2:ℝ))) 2 0 := Price.linear (L (D:=D) (-(1/2:ℝ))) (normL (D:=D) (-(1/2:ℝ)) (by norm_num))
  have hl := hpN.lip
  have he (x:D×D) : (shear (1/2)).symm x=L (-(1/2)) x := by
    refine Prod.ext ?_ rfl; change x.1-(1/2:ℝ) • x.2=x.1+(-(1/2:ℝ)) • x.2; rw [neg_smul,sub_eq_add_neg]
  rw [funext he]; exact hl
theorem fixed (f:D→D≃D) (δ:D×D→D) (h:∀x z, f x z=z+δ (x,z)) {b:ℝ≥0} (hb:(b:ℝ)≤1/2)
    (hp:Price δ b (3*b)) : Price (fun x:D×D=>head f x) 4 (6*b) ∧ LipschitzWith 4 (fun x:D×D=>(head f).symm x) := by
  obtain ⟨hJ,hJi⟩ := core f δ h hb hp
  obtain ⟨hS,hSi⟩ := shears (D:=D)
  constructor
  · change Price (⇑(shear (D:=D) (1/2)) ∘ ⇑(extend (Equiv.refl D) (id:D→D) f)) 4 (6*b)
    simpa only [show (2:ℝ≥0)*2=4 by norm_num,zero_mul,add_zero,←mul_assoc,show (2:ℝ≥0)*3=6 by norm_num] using hS.comp hJ
  · change LipschitzWith 4 (⇑(extend (Equiv.refl D) (id:D→D) f).symm ∘ ⇑(shear (D:=D) (1/2)).symm)
    simpa only [show (2:ℝ≥0)*2=4 by norm_num] using hJi.comp hSi
theorem head_price (f:D→D≃D) (δ:D×D→D) (h:∀x z, f x z=z+δ (x,z)) {b:ℝ≥0} (hb:(b:ℝ)≤1/2)
    (hp:Price δ b (3*b)) : Price (fun x:(D×D)×T=>pad f x) 4 (6*b) ∧ LipschitzWith 4 (fun x:(D×D)×T=>(pad f).symm x) := by
  obtain ⟨hHead,hInv⟩ := fixed f δ h hb hp
  have h1 : Price (fun x:(D×D)×T=>head f x.1) 4 (6*b) := by simpa [Function.comp_def] using hHead.comp (fst_price (E:=D×D) (F:=T))
  refine ⟨?_,?_⟩
  · change Price (fun x:(D×D)×T=>(head f x.1,x.2)) 4 (6*b)
    simpa using pair h1 (snd_price (E:=D×D) (F:=T))
  · have hx : LipschitzWith 4 (fun x:(D×D)×T=>(head f).symm x.1) := by simpa [Function.comp_def] using hInv.comp (fst_price (E:=D×D) (F:=T)).lip
    change LipschitzWith 4 (fun x:(D×D)×T=>((head f).symm x.1,x.2))
    simpa using hx.prodMk (snd_price (E:=D×D) (F:=T)).lip
end
end ColdStartV13.VisitTerminalTerminalHead
#print axioms ColdStartV13.VisitTerminalTerminalHead.head_price

namespace ColdStartV13.VisitTerminalAmbientPrice
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalArrayNorm
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitFreshRootHigher
open scoped NNReal
noncomputable section
theorem ambient {p h d:ℕ} (E:B p h d≃B p h d) {H:ℝ≥0} (hf:Price E 8 H) (hi:LipschitzWith 8 E.symm) :
    let n : ℝ≥0 := M p h
    Price (native E) (1+9*(n+1)) ((n+1)*H) ∧ LipschitzWith (1+9*(n+1)) (native E).symm := by
  intro n
  let P := pack p h d
  let I := fill p h d
  have hP : Price P 1 0 := Price.linear _ (pack_le p h d)
  have hI : Price I (n+1) 0 := Price.linear _ (fill_le p h d)
  have hId : Price (id:State d (M p h)→State d (M p h)) 1 0 := Price.linear (ContinuousLinearMap.id ℝ _) ContinuousLinearMap.norm_id_le
  have he := hId.add (hI.comp ((hf.comp hP).sub hP))
  have hei := hId.lip.add (hI.lip.comp ((hi.comp hP.lip).sub hP.lip))
  constructor
  · change Price (id+I∘((⇑E∘P)-⇑P)) (1+9*(n+1)) ((n+1)*H)
    convert he using 1 <;> ring
  · change LipschitzWith (1+9*(n+1)) (id+I∘((⇑E.symm∘P)-⇑P))
    convert hei using 1; ring
end
end ColdStartV13.VisitTerminalAmbientPrice
#print axioms ColdStartV13.VisitTerminalAmbientPrice.ambient

namespace ColdStartV13.VisitTerminalInputProbability
open Set MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitNativeAncestralDensity
noncomputable section
theorem actual {grid rows d : ℕ} {q L : ℝ} (F : Frame rows q L (Space d)) (depth : ℕ) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ) :
    IsProbabilityMeasure (inputLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ) := by
  let ν := phaseLaw F depth ξ history (jstep+1)
  let : IsProbabilityMeasure ν := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  let tags := actualMixedTags H time g₁ g₂ paths
  let Q := lift (d:=d) (spareCompletion (ColdStartV13.VisitReducedArrayGainGeometry.reduced (paddedCoeff grid H nw g₁ g₂) ζ))
  let H' := fun z:(Space d×Space d)×Realization d=>(z.1.1,replaceProjection Q z.1.2 (taggedArray tags z.2))
  have hh := taggedArray_measurable (d:=d) tags
  have hH : Measurable H' := by dsimp [H',replaceProjection]; fun_prop
  change IsProbabilityMeasure ((ν.prod (baseMeasure d)).map H')
  exact (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).2 inferInstance
theorem idx {d n k:ℕ} (h:n=k) (μ:Measure (State d n)) (hp:IsProbabilityMeasure μ) :
    IsProbabilityMeasure (reindex h μ) := by subst k;exact hp
end
end ColdStartV13.VisitTerminalInputProbability
#print axioms ColdStartV13.VisitTerminalInputProbability.actual

namespace ColdStartV13.VisitTerminalSharpShear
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
def cap (A K:ℕ) (hk:16≤K) := 4*hcap A K hk+24*VisitTerminalBlockPrice.D A K hk
/-- True terminal chart on the whole tree: first every local Φ₁⁰ at its own
physical center, then the terminal initial block B_c and Y_f=X+cB_c.
All row identities hold jointly on the same original tagged draw. -/
theorem actual {d A K s : ℕ} {κ : ℝ} (hA : 90≤A) (hK : 16≤K) (hdy:K=2^s) (hCut:A^2≤K)
    {U:Space d→ℝ} (hk:1≤κ) (hSC:StrongConvexOn univ κ⁻¹ U) (hU:ContDiff ℝ 1 U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀:Space d) (hmode:∀x,U x₀≤U x) (depth:ℕ) (hd:depth≤K) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    ∃ E:B (s*A) depth d≃B (s*A) depth d,ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm ∧
      Price E 8 (cap A K hK) ∧ LipschitzWith 8 E.symm ∧ ∀ g₁ g₂ (z:Input (s*A) (depth+1) d),
        let y := E (source g₁ g₂ z)
        y.1.1=rootReadout F g₁ g₂ 1 z ∧
        y.1.2=comparisonZ g₁ g₂ z-∑j,primitiveWeight (s*A) hp 1 j • F.force (rootRadius (s*A) j)
          (F.rootSolve z.1.1 (comparisonZ g₁ g₂ z) j) ∧
        y.1.1=z.1.1+(1/2:ℝ) • y.1.2 ∧
        ∀w:N (s*A) depth,y.2 w=actualLocalReadout F g₁ g₂ w.val zeroGain z := by
  intro F hp
  obtain ⟨L,hL,hLi,hLF,hLI,hbase,hfit⟩ := VisitTerminalSharpTree.actual hA hK hdy hCut hk hSC hU hLip x₀ hmode depth hd
  obtain ⟨e,hout,hread,he,hei,heF,heI⟩ := actual_initial_momentum_diffeomorphism_three_price (depth:=depth) hA hK hdy hCut hk hSC hU hLip x₀ hmode 1 (by constructor <;> norm_num)
  let R := extend (Equiv.refl (Space d)) (id : Space d→Space d) e
  have hR := extend_jets (Equiv.refl (Space d)) id e contDiff_id contDiff_id contDiff_id he hei
  let J := R.trans (shear (1/2))
  let P := Equiv.prodCongr J (Equiv.refl (N (s*A) depth→Space d×Space d))
  have hJ : ContDiff ℝ 3 J := (shear_C _).1.comp hR.1
  have hJi : ContDiff ℝ 3 J.symm := hR.2.comp (shear_C _).2
  have hP : ContDiff ℝ 3 P := (hJ.comp contDiff_fst).prodMk contDiff_snd
  have hPi : ContDiff ℝ 3 P.symm := (hJi.comp contDiff_fst).prodMk contDiff_snd
  let b := VisitTerminalBlockPrice.D A K hK
  let δ := fun y:Space d×Space d=> -(∑j,primitiveWeight (s*A) hp 1 j • F.force (rootRadius (s*A) j) (F.rootSolve y.1 y.2 j))
  have hδ := (VisitTerminalRootPrice.raw_root hA hK hdy hCut hk hU hSC hLip x₀ hmode 1 (by constructor <;> norm_num)).2
  have heq (x z:Space d) : e x z=z+δ (x,z) := by rw [hout]; rfl
  have hs := small hA hK hdy hCut
  have hb : (b:ℝ)≤1/2 := by
    change (b:ℝ)*((K:ℝ)+1)≤1/8 at hs
    nlinarith only [hs,mul_nonneg b.coe_nonneg (show 0≤(K:ℝ) by positivity)]
  obtain ⟨hf,hi⟩ := VisitTerminalTerminalHead.head_price (T:=N (s*A) depth→Space d×Space d) e δ heq hb hδ
  have hr : Price P 4 (6*b) := hf
  have hir : LipschitzWith 4 P.symm := hi
  have hff : Price (L.trans P) 8 (cap A K hK) := by
    change Price (⇑P ∘ ⇑L) 8 _
    have HH := hr.comp hLF
    rw [show cap A K hK=4*hcap A K hK+(6*b)*(2:ℝ≥0)^2 by unfold cap;dsimp only [b];ring]
    simpa only [show (4:ℝ≥0)*2=8 by norm_num] using HH
  have hii : LipschitzWith 8 (L.trans P).symm := by
    change LipschitzWith 8 (⇑L.symm ∘ ⇑P.symm)
    simpa only [show (2:ℝ≥0)*4=8 by norm_num] using hLI.comp hir
  refine ⟨L.trans P,hP.comp hL,hLi.comp hPi,hff,hii,?_⟩
  intro g₁ g₂ z y
  have h₀ : y.1.2=e z.1.1 (comparisonZ g₁ g₂ z) := by
    change e (L (source g₁ g₂ z)).1.1 (L (source g₁ g₂ z)).1.2=_
    rw [hbase]; rfl
  have hY : y.1.1=z.1.1+(1/2:ℝ) • y.1.2 := by
    change (L (source g₁ g₂ z)).1.1 + (1/2:ℝ) • y.1.2 = _
    rw [hbase]; rfl
  refine ⟨(hY.trans ?_),h₀.trans (hout _ _),hY,hfit g₁ g₂ z⟩
  rw [h₀]
  exact (hread g₁ g₂ z).symm
end
end ColdStartV13.VisitTerminalSharpShear
#print axioms ColdStartV13.VisitTerminalSharpShear.actual


namespace ColdStartV13.VisitTerminalSharpPhysical
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalSharpShear
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalReadGeometry
open ColdStartV13.VisitTerminalSpatialMotion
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
noncomputable section
set_option maxHeartbeats 1300000
/-- The *same* ambient chart works on every literal input, every admissible gain
reduction, and the full precision physical source. Its action at every native array is
the original terminal impulse/tree code evaluated at the corresponding concrete input.
The original spare is both preserved and translation-equivariant. -/
theorem actual {d A K s : ℕ} {κ : ℝ} (hA : 90≤A) (hK : 16≤K) (hdy:K=2^s) (hCut:A^2≤K)
    {U:Space d→ℝ} (hk:1≤κ) (hSC:StrongConvexOn univ κ⁻¹ U) (hU:ContDiff ℝ 1 U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀:Space d) (hmode:∀x,U x₀≤U x) (depth:ℕ) (hd:depth≤K) :
    let p := s*A
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let n := M p depth
    let last := Fin.last (physicalCount p depth+size p depth)
    ∃ C:State d n≃State d n,ContDiff ℝ 3 C ∧ ContDiff ℝ 3 C.symm ∧
      (∀x,‖fderiv ℝ (⇑C.symm) x‖≤1+9*((n:ℝ)+1)) ∧ (∀x,‖fderiv ℝ (fderiv ℝ (⇑C)) x‖≤((n:ℝ)+1)*(cap A K hK:ℝ)) ∧
      (∀x,peek last (C x)=peek last x) ∧ (∀x w,C (x+atom last w)=C x+atom last w) ∧
      (∀ g₁ g₂ x,let z := draw g₁ g₂ (pack p depth d x)
        (C x).1=rootReadout F g₁ g₂ 1 z ∧ (C x).1=x.1+(1/2:ℝ) • peek (slot none) (C x) ∧
        ∀w:N p depth,(peek (slot (some (.inl w))) (C x),peek (slot (some (.inr w))) (C x)) =
          actualLocalReadout F g₁ g₂ w.val zeroGain z) ∧
      ∀ {ξ:ℝ} (_:0<ξ) (history:ℕ→ℝ×ℝ) (jstep time:ℕ) (g₁ g₂:ℝ)
        (ζ:Fin (paddedRows p (depth+1) (size p depth) g₁ g₂).length→ℝ) (_:∀i,0≤ζ i) (_:∀i,ζ i≤1),
        let hh := congrArg (·+1) (paddedRows_length p (depth+1) (size p depth) g₁ g₂)
        let μ := reindex hh (inputLaw F depth ξ history jstep (depth+1) (size p depth) time g₁ g₂ (paths p depth) ζ)
        HasMoment (μ.map C) ∧ (∀ (η:Fin (physicalCount p depth+size p depth)→ℝ) (i:Fin (physicalCount p depth+size p depth)) (h τ:ℝ),
          let m := physicalCount p depth+size p depth
          let γ := stdGaussian (Space d)
          let ν := ((μ.map C).prod γ).prod γ
          let T := (read (S:=Space d) (E:=Space d) (ncol η i) (path (ldir η) (act η) ((rho η)⁻¹^2) τ h)).comp (VisitTerminalOriginalRead.pack m d)
          let V := (line (S:=Space d) (E:=Space d) (speed (ldir η) (act η) ((rho η)⁻¹^2) τ h)).comp (VisitTerminalOriginalRead.pack m d)
          HasMoment (ν.map (T.prod V))) ∧ ∃ f:State d n→ℝ,(μ.map C)=densityLaw (vol d n) f ∧ ContDiff ℝ 2 f ∧ ∀y,0<f y := by
  intro p F n last
  obtain ⟨E,he,hi,heP,hiP,himp⟩ := VisitTerminalSharpShear.actual hA hK hdy hCut hk hSC hU hLip x₀ hmode depth hd
  obtain ⟨hC,hI,hR,hS,hT⟩ := VisitTerminalFullArrayPack.actual E he hi
  obtain ⟨hF,hInv⟩ := VisitTerminalAmbientPrice.ambient E heP hiP
  have hH (x:State d n) := ((hC.fderiv_right (m:=1) (by norm_num)).differentiable_one x).hasFDerivAt.le_of_lipschitz hF.dlip
  refine ⟨native E,hC,hI,fun x=>(hI.differentiable (by norm_num) x).hasFDerivAt.le_of_lipschitz hInv,hH,hS,hT,?_,?_⟩
  · intro g₁ g₂ x z
    obtain ⟨hY,_,hTr,hAll⟩ := himp g₁ g₂ z
    have hz : source g₁ g₂ z=pack p depth d x := realized g₁ g₂ _
    rw [hz,← hR] at hY hTr hAll
    exact ⟨hY,hTr,hAll⟩
  · intro ξ hξ hist jstep time g₁ g₂ ζ hζ0 hζ1 hh μ
    have hIn := VisitTerminalUnitTaggedDensity.actual F depth hξ hist jstep (depth+1) (size p depth) time
      (scheduled_row_inputs hA hK hdy hCut).1 g₁ g₂ (paths p depth) (paths_inj p depth) ζ hζ0 hζ1
    obtain ⟨f,_,h,hs,hpos,_⟩ := observed_density hh _ hIn (native E) hC hI
    have hM := VisitTerminalUnitMoment.actual F depth ξ hist jstep (depth+1) (size p depth) time g₁ g₂ (paths p depth) (paths_inj p depth) ζ
    have hr {d' n' m':ℕ} (e:n'=m') (ν:Measure (State d' n')) (hm:HasMoment ν) : HasMoment (reindex e ν) := by
      subst m'; exact hm
    have hμm := map_lipschitz hF.lip (hr hh _ hM)
    let : IsProbabilityMeasure μ := VisitTerminalInputProbability.idx hh _ (VisitTerminalInputProbability.actual F depth ξ hist jstep (depth+1) (size p depth) time g₁ g₂ (paths p depth) ζ)
    let : IsProbabilityMeasure (μ.map (native E)) := (Measure.isProbabilityMeasure_map_iff hC.continuous.measurable.aemeasurable).2 inferInstance
    exact ⟨hμm,fun η i hh' τ=>(VisitTerminalOriginalRead.original _ hμm η i hh' τ).1,_,h,hs,hpos⟩
end
end ColdStartV13.VisitTerminalSharpPhysical
#print axioms ColdStartV13.VisitTerminalSharpPhysical.actual

