import ColdStartV13.VisitStackWholeTreeFrozenHSTested
import ColdStartV13.VisitStackWholeTreePhysicalRadius
import ColdStartV13.VisitStackWholeTreeTaggedCurvatureBundle
import ColdStartV13.VisitStackOriginalNativeCurvatureBudget
import ColdStartV13.VisitStackScheduledRoutedBudget

namespace ColdStartV13.VisitStackWholeTreePhysicalHSTableRow
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.VisitTriangularTrace
open ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryFullChronology (fullSlots rows_nodup)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select)
open ColdStartV13.VisitSubarrayCoordinates (keep)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitTerminalFullArrayPack (pack)
open ColdStartV13.VisitNativeChronologicalBridge (dArray selectArray label relativeRadius)
open ColdStartV13.VisitStackScaledPath (Program weightsOk smallBlocks chart uniform_prefix)
open ColdStartV13.VisitStackDisplacement (displacement)
open ColdStartV13.VisitStackArrayRows (Idx)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitStackWholeTreePhysicalRadius (physicalRadius bounds on_append)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackProgramRegularity ColdStartV13.VisitStackArrayScale
open ColdStartV13.VisitStackNativeLeaves ColdStartV13.VisitStackNativeFibreChart
open ColdStartV13.VisitStackMixedScale
open ColdStartV13.VisitStackOriginalTaggedEndpoint (TaggedEndpoint)
open ColdStartV13.VisitStackFullSourceLaw (fitted)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.VisitStackWholeNativeDerivative (secondC)
open ColdStartV13.VisitStackScheduleNativeProbe (rowPrice)
open ColdStartV13.VisitStackPhysicalJetField (smooth_mono nativeRead)
open ColdStartV13.VisitFreshLocalRows (Times)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open ColdStartV13.GibbsCurvature
open ColdStartV13.ScheduledComparisonLaw
open scoped ENNReal NNReal ContDiff BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

/-- The genuine original local frozen spatial HS row, charged to the
same wide retained table as the first W row. Both the spare test vector
and every observed coordinate outside this row are held fixed. -/
theorem actual (D : Data d) (height : D.H=h+1)
    (i j : Clock D.p) (hi : i∈rootIndices D.p)
    (l : List (Clock D.p)) (hl : l.length+1≤h)
    (R : Radii (l.length+1)) (P : Program X (l.length+1))
    (hTag : TaggedEndpoint (depth:=h) D.frame i l R P)
    (hReal : Realized D.frame D.p1 R P)
    (hFib : KnownFibres P) (hS : smooth 3 P) (hR : unitRadii R)
    (hW : weightsOk (scaled R P)) (hSmall : smallBlocks (rowPrice D.A D.k D.k16) (scaled R P))
    (hmix : mixedBlocks (rowPrice D.A D.k D.k16) R P)
    (e : Tape X (l.length+1)≃Tape X (l.length+1))
    (he : ∀z,e z=VisitStackScaledPath.chart P z)
    (heD : ContDiff ℝ 3 e) (heI : ContDiff ℝ 3 e.symm)
    (C : State d (M D.p h)≃State d (M D.p h))
    (hPos : ∀y,(C y).1=y.1) (hC : Differentiable ℝ C) (hCi : Differentiable ℝ C.symm)
    (j₀ : Idx (l.length+1)) :
    let r := fullSlots i hi (j::l) hl
    let hr := rows_nodup i hi (j::l) hl
    let sr := physicalRadius D.q (p:=D.p) (h:=h)
    let hs := fun k=>(bounds D.frame k).1.ne'
    let L := (ContinuousLinearEquiv.refl ℝ X).prodCongr (scale (d:=d) sr hs)
    let k := label r j₀
    LipschitzWith 2 ((L.symm.toEquiv.trans C).trans L.toEquiv).symm →
    (∀y,readBlock k (C y).2=readBlock k (fitted r hr e y).2) →
    ∀ {t : ℝ},t∈Icc 0 (1/2)→∀ (choice : D.ClockChoice) (_u : Times)
      (_g₁ _g₂ : ℝ) (x z : X) (y : ArraySpace (Total D.p D.H+1) d)
      (b : Fin (M D.p h)→ℝ) {I : Type} [Fintype I] (basis : OrthonormalBasis I ℝ X),
      let y' : ArraySpace (Total D.p (h+1)+1) d := (congrArg (fun k=>Total D.p k+1) height) ▸ y
      let raw := (x,keep (select (p:=D.p) (h:=h)) y')
      let S := weighted t (fun k=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t choice x k y z))
      let W := fun u : X=>readBlock k (dArray C (C.symm (u,(C raw).2)) (lift b z)-lift b z)
      let qHS := secondC D.q D.a (l.length+1) (Fintype.card (Cube D.p))*
        (8*(2+2*((l.length+1:ℕ):ℝ)))^2
      ENNReal.ofReal (hsSq basis (fderiv ℝ (fun u=>sr k • W u) x))≤
        ENNReal.ofReal (qHS*(∑k,(b k)^2))*(((l.length+1+1:ℕ):ℝ≥0∞)*S) := by
  intro r hr sr hs L k hInv hRow t ht choice u g₁ g₂ x z y b I hI basis y' raw S W qHS
  have hA : 90≤D.A := by have := D.hA; omega
  have hH : h≤D.k := by
    have hh : D.H≤D.k := Nat.div_le_self _ _
    omega
  have hN : l.length+1≤D.k := hl.trans hH
  have hcap : ((rowPrice D.A D.k D.k16:NNReal):ℝ)*(2+2*((l.length+1:ℕ):ℝ))≤1/4 :=
    (VisitStackScheduledRoutedBudget.actual_budget hA D.k16 rfl D.cut hN).1
  let Q := rowPrice D.A D.k D.k16
  have hb : (Q:ℝ)*(2*(2+2*(D.k:ℝ)))≤1/4 :=
    (VisitStackScheduledRoutedBudget.actual_budget hA D.k16 rfl D.cut hN).2.1
  have hb' : Q*(2*(2+2*(D.k:NNReal)))≤1/4 := by exact_mod_cast hb
  have hb₁ : Q≤(1/4:NNReal) := by
    have h₁ : (1:ℝ)≤2*(2+2*(D.k:ℝ)) := by linarith [show (0:ℝ)≤D.k by positivity]
    exact NNReal.coe_le_coe.mp ((le_mul_of_one_le_right Q.coe_nonneg h₁).trans hb)
  have hL := uniform_prefix (scaled R P) hN hW hSmall
    (NNReal.coe_le_coe.mp (by norm_num : ((1/4:NNReal):ℝ)≤1)) hb₁ hb'
  have hChart : LipschitzWith 2 (chart (scaled R P)) := by
    have e : (fun y=>y+displacement (chart (scaled R P)) y)=chart (scaled R P) := by
      funext y
      unfold displacement
      abel
    have hc := LipschitzWith.id.add hL
    change LipschitzWith (1+1/4:NNReal) (fun y=>y+displacement (chart (scaled R P)) y) at hc
    rw [e] at hc
    exact hc.weaken (NNReal.coe_le_coe.mp (by norm_num : ((1+1/4:NNReal):ℝ)≤2))
  have hScale : ∀ v,sr (label r v)=relativeRadius R v := by
    cases hTag with
    | append hP r₀ hr₀ a b f hRad _ =>
      exact on_append (k:=j) hi hP hl r₀ hr₀ hRad
  obtain ⟨T,hT,_,hFrozen⟩ := VisitStackWholeTreeFrozenHSTested.actual (B:=D.A) (K:=D.k) (s:=D.s)
    hA D.k16 rfl D.cut D.hk D.hsc D.hU D.hlip D.x₀ D.hmode R P
    (smooth_mono (by norm_num) P hS) hReal hFib hR hW hmix hcap hChart
    r hr e he heD heI C hPos hC hCi j₀ hRow sr hs hScale hInv
  have hX : C.symm (x,(C raw).2)=raw := by
    have hPair : (x,(C raw).2)=C raw := Prod.ext (hPos raw).symm rfl
    rw [hPair,C.symm_apply_apply]
  have hTest := hFrozen basis (C raw).2 b x z
  dsimp only at hTest
  change hsSq basis (fderiv ℝ (fun u=>sr k • W u) x)≤
    qHS*(∑i,(b i)^2)*T (nativeRead R P (x,selectArray r (C.symm (x,(C raw).2)).2)) z at hTest
  rw [hX] at hTest
  let ν := gibbs (scaledPotential D.U D.a)
  let jRaw := draw g₁ g₂ (pack D.p h d raw)
  have hAddress : T (nativeRead R P (raw.1,selectArray r raw.2)) z=
      VisitStackNativeCurvatureAddress.rawEnergy D.frame ν i u g₁ g₂ jRaw z (j::l) :=
    VisitStackWholeTreeTaggedCurvatureRead.actual i j hi l hl R P hTag hR ν u g₁ g₂ raw z T hT
  have hBound := VisitStackOriginalNativeCurvatureBudget.actual D height i hi ht choice u g₁ g₂ x z y
    (j::l) hl
  let V := fun k=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t choice x k y z)
  have hV : weighted 0 V≤S := by
    change weighted 0 V≤weighted t V
    unfold weighted
    simp only [zero_pow (by decide : (2:ℕ)≠0),ENNReal.ofReal_zero,zero_mul,add_zero]
    exact self_le_add_right _ _
  have hCost : ENNReal.ofReal (T (nativeRead R P (raw.1,selectArray r raw.2)) z)≤
      (((l.length+1+1:ℕ):ℝ≥0∞)*S) := by
    rw [hAddress]
    have hB : ENNReal.ofReal (VisitStackNativeCurvatureAddress.rawEnergy D.frame ν i u g₁ g₂ jRaw z (j::l))≤
        (((l.length+1+1:ℕ):ℝ≥0∞)*weighted 0 V) := hBound
    exact hB.trans (mul_le_mul_of_nonneg_left hV (by positivity))
  let Cq := qHS*(∑k,(b k)^2)
  have hQ : 0≤Cq := by
    dsimp only [Cq,qHS]
    unfold secondC VisitStackWholeNativeDerivative.firstC
    have := D.pars.1
    positivity
  calc
    _≤ENNReal.ofReal (Cq*T (nativeRead R P (raw.1,selectArray r raw.2)) z) :=
      ENNReal.ofReal_le_ofReal hTest
    _=ENNReal.ofReal Cq*ENNReal.ofReal (T (nativeRead R P (raw.1,selectArray r raw.2)) z) :=
      ENNReal.ofReal_mul hQ
    _≤_ := mul_le_mul_of_nonneg_left hCost (by positivity)

end
end ColdStartV13.VisitStackWholeTreePhysicalHSTableRow
#print axioms ColdStartV13.VisitStackWholeTreePhysicalHSTableRow.actual
