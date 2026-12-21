import ColdStartV13.V0808GainB2ActualCompleteHS
import ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaW
import ColdStartV13.VisitStackAuxiliaryFixedLengthNativeMark

/-! Exact survival/bracket lift of the complete preshear B2 geometry.
The frozen spatial derivative does not differentiate z, the observed
array, the gain column, the spare coefficient, or the path clock.
The result is not the full augmented score square or the signed
mixed B2 bracket. -/
namespace ColdStartV13.V0808GainB2IntegratedGeometry
open Set Filter MeasureTheory InformationTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.RelativeDeBruijn
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M N slot)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select select_spare)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs physical_mass)
open ColdStartV13.VisitStackAuxiliaryFixedLengthHstarPayoff (readMark markRow)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.VisitNativeChronologicalBridge (dArray)
open ColdStartV13.VisitTerminalAllNodeTape (B)
open ColdStartV13.VisitTerminalFullArrayPack (native pack)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitTerminalAllVisitChart (zeroGain)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
open ColdStartV13.VisitLocalActualRayEnvelope (actualLocalReadout)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.V0808GainB2WholeTable.Radius (physicalRadius bounds)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained mass retained_mass)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open ColdStartV13.VisitCoefficientOmegaPrice (bill)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open scoped ENNReal ContDiff BigOperators
noncomputable section
set_option maxHeartbeats 880000
variable {d m h : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => State d m

/-- The actual spare coefficient of the original wide normalized
coefficient path; the compact column preserves this same spare. -/
def spare (D : Data d) (ζ : Reduction D.p D.H) (s p : ℝ) : ℝ :=
  full (precisionGain p) (retained D.p D.H ζ s) (Fin.last _)

theorem spare_sq_le (D : Data d) (ζ : Reduction D.p D.H) (s : ℝ) {p : ℝ} (hp : 10≤p) :
    spare D ζ s p ^ 2≤1 := by
  have hb : precisionGain p ^ 2≤1 := by
    unfold precisionGain
    rw [Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]
    exact (div_le_iff₀ (by linarith : 0<1+p)).2 (by linarith)
  have hmass : 0≤mass (retained D.p D.H ζ s) := Finset.sum_nonneg (fun i _=>sq_nonneg _)
  unfold spare full
  rw [Fin.lastCases_last]
  by_cases H : 0≤precisionGain p^2-mass (retained D.p D.H ζ s)
  · rw [Real.sq_sqrt H]
    linarith
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge H),zero_pow (by decide : (2:ℕ)≠0)]
    exact zero_le_one

/-- Restriction does not recomplete the spare: its coefficient is
the same last coefficient in the wide original path. -/
theorem compact_spare {grid depth : ℕ} (hg : 1≤grid) (ζ : Reduction grid depth)
    (H : depth=h+1) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let b := column (H ▸ ζ : Reduction grid (h+1)) s p
    (precisionGain p)*b (Fin.last _) =
      full (precisionGain p) (retained grid depth ζ s) (Fin.last _) := by
  subst depth
  intro b
  have hColumn := (VisitStackAuxiliaryFixedLengthColumn.actual (d:=1) hg ζ hs hp).1
  have hLast : full (precisionGain p) (retained grid (h+1) ζ s)
      (select (p:=grid) (h:=h) (Fin.last _))=(precisionGain p)*b (Fin.last _) :=
    congrFun hColumn (Fin.last _)
  simpa only [select_spare] using hLast.symm

/-- The actual non-spare tangent to the sampled-length gain on the
compact array. The zero at the spare records that its velocity is
not part of the triangular array W term. -/
def lengthColumn {grid : ℕ} (ζ : Reduction grid (h+1)) :
    Fin (M grid h)→ℝ := Fin.snoc (physicalCoeffs ζ 1) 0

theorem lengthColumn_mass {grid : ℕ} (hg : 1≤grid) (ζ : Reduction grid (h+1)) :
    ∑ j,(lengthColumn ζ j)^2≤4 := by
  unfold lengthColumn
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,zero_pow (by decide : (2:ℕ)≠0),add_zero]
  change mass (physicalCoeffs ζ 1)≤4
  rw [physical_mass]
  exact (retained_mass hg ζ 1).trans (by norm_num)

theorem lengthColumn_deriv {grid : ℕ} (ζ : Reduction grid (h+1))
    (s : ℝ) (j : Fin (M grid h)) :
    HasDerivAt (fun u : ℝ=>(show Fin (M grid h)→ℝ from Fin.snoc
      (physicalCoeffs ζ u) (0:ℝ)) j) (lengthColumn ζ j) s := by
  induction j using Fin.lastCases with
  | last => simpa only [lengthColumn,Fin.snoc_last] using hasDerivAt_const s (0:ℝ)
  | cast i =>
    simpa only [lengthColumn,Fin.snoc_castSucc,physicalCoeffs,Function.comp_apply,retained,one_mul]
      using (hasDerivAt_id' s).mul_const
        (ClockScheduledRetainedColumn.bare grid (h+1) ζ
          (VisitStackAuxiliaryTreeRestriction.body (p:=grid) (h:=h) i))

/-- The two held arguments are explicit in the domain. Differentiation
in the X inclusion is done before evaluating the momentum mark. -/
def frozen (E : S≃S) (R : A→L[ℝ]A) (v : Fin m→ℝ) (q : X×(A×X)) : A :=
  R (dArray E (E.symm (q.1,q.2.1)) (lift v q.2.2)-lift v q.2.2)

theorem frozen_reg (E : S≃S) (hE : ContDiff ℝ 2 E) (hI : ContDiff ℝ 1 E.symm)
    (R : A→L[ℝ]A) (v : Fin m→ℝ) : ContDiff ℝ 1 (frozen E R v) := by
  let G := fun q : X×(A×X)=>(q.1,q.2.1)
  let C := fun q : X×(A×X)=>lift v q.2.2
  have hG : ContDiff ℝ 1 G := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hC : ContDiff ℝ 1 C := (lift v).contDiff.comp (contDiff_snd.comp contDiff_snd)
  have hF : ContDiff ℝ 1 (fun q=>fderiv ℝ E (E.symm (G q))) :=
    (hE.fderiv_right (by norm_num)).comp (hI.comp hG)
  have hV : ContDiff ℝ 1 (fun q=>((0:X),C q)) := contDiff_const.prodMk hC
  have hOut : ContDiff ℝ 1 (fun q=>(fderiv ℝ E (E.symm (G q)) ((0:X),C q)).2) :=
    contDiff_snd.comp (hF.clm_apply hV)
  exact R.contDiff.comp (hOut.sub hC)

def tangent (E : S≃S) (R : A→L[ℝ]A) (v : Fin m→ℝ) (y : S) (z : X) : X→L[ℝ]A :=
  (fderiv ℝ (frozen E R v) (y.1,(y.2,z))).comp (ContinuousLinearMap.inl ℝ X (A×X))

theorem tangent_eq (E : S≃S) (hE : ContDiff ℝ 2 E) (hI : ContDiff ℝ 1 E.symm)
    (R : A→L[ℝ]A) (v : Fin m→ℝ) (y : S) (z : X) :
    tangent E R v y z =
      fderiv ℝ (fun x : X=>R (dArray E (E.symm (x,y.2)) (lift v z)-lift v z)) y.1 := by
  let inc : X→X×(A×X) := fun x => (x,(y.2,z))
  have hinc : HasFDerivAt inc (ContinuousLinearMap.inl ℝ X (A×X)) y.1 :=
    hasFDerivAt_prodMk_left (𝕜:=ℝ) y.1 (y.2,z)
  have hD := (frozen_reg E hE hI R v).differentiable one_ne_zero
  have hf : HasFDerivAt (frozen E R v) (fderiv ℝ (frozen E R v) (inc y.1)) (inc y.1) :=
    (hD (inc y.1)).hasFDerivAt
  have hcomp := hf.comp y.1 hinc
  change HasFDerivAt (fun x : X=>R (dArray E (E.symm (x,y.2)) (lift v z)-lift v z))
    (tangent E R v y z) y.1 at hcomp
  exact hcomp.fderiv.symm

/-- Squared B2 augmented derivative component at the actual normalized
mark. The separate H_j and position-score contributions are not part
of this cost. -/
def cost {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ X)
    (E : S≃S) (R : A→L[ℝ]A) (v b : Fin m→ℝ) (k : Joint X→ℝ)
    (τ r p : ℝ) (y : S) : ℝ≥0∞ :=
  ENNReal.ofReal (τ^2*r^2*hsSq e (tangent E R v y (observedMark k p b E y)))

theorem measurable_cost {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ X)
    (E : S≃S) (hE : ContDiff ℝ 2 E) (hI : ContDiff ℝ 1 E.symm)
    (R : A→L[ℝ]A) (v b : Fin m→ℝ)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y) (τ r p : ℝ) :
    Measurable (cost e E R v b k τ r p) := by
  have hmark := VisitStackAuxiliaryFixedLengthNativeMark.continuous_mark p b E hI.continuous k hk hkP
  have hIn : Continuous (fun y : S=>(y.1,(y.2,observedMark k p b E y))) :=
    continuous_fst.prodMk (continuous_snd.prodMk hmark)
  have hD := ((frozen_reg E hE hI R v).continuous_fderiv one_ne_zero).comp hIn
  have hSq (i : I) : Measurable (fun y : S=>
      ‖tangent E R v y (observedMark k p b E y) (e i)‖^2) := by
    change Measurable (fun y : S=>‖fderiv ℝ (frozen E R v)
      (y.1,(y.2,observedMark k p b E y)) (ContinuousLinearMap.inl ℝ X (A×X) (e i))‖^2)
    exact ((hD.clm_apply continuous_const).norm.pow 2).measurable
  unfold cost hsSq
  exact (measurable_const.mul (Finset.measurable_sum _ (fun i _=>hSq i))).ennreal_ofReal

/-- The original full-tree B2 derivative square on the exact
scheduled observed probability law. The coefficient column is
held fixed as in the manuscript derivative; its original unit-scale
bound is the same test domain as the deterministic estimate. -/
theorem survival {I : Type} [Fintype I] (basis : OrthonormalBasis I ℝ X)
    (D : Data d) (H : D.H=h+1) (E₀ : B D.p h d≃B D.p h d)
    (hE : ContDiff ℝ 3 (native E₀)) (hI : ContDiff ℝ 3 (native E₀).symm)
    (hPos : ∀ y : State d (M D.p h),(native E₀ y).1=y.1)
    (hRoot : ∀ y : State d (M D.p h), rootReadout D.frame 0 0 1 (draw 0 0 (pack D.p h d y))=
      y.1+(1/2:ℝ) • peek (slot none) (native E₀ y))
    (hLocal : ∀ (y : State d (M D.p h)) (w : N D.p h),
      (peek (slot (some (.inl w))) (native E₀ y),peek (slot (some (.inr w))) (native E₀ y))=
        actualLocalReadout D.frame 0 0 w.val zeroGain (draw 0 0 (pack D.p h d y)))
    (step : ℕ) {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : D.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) (ζ : Reduction D.p D.H)
    (k : ℝ→Joint X→ℝ) (hk : ∀p,10≤p→ContDiff ℝ 2 (k p))
    (hkP : ∀p,10≤p→∀ z,0<k p z)
    (hLaw : ∀p,10≤p→(momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k p))
    (v : ℝ→ℝ→Fin (M D.p h)→ℝ)
    (hv : ∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→∑i,(v s p i)^2≤4) :
    let E := native E₀
    let sr : Fin (M D.p h)→ℝ := physicalRadius D.q
    let hs := fun k=>(bounds D.frame k).1.ne'
    let R := (scale (d:=d) sr hs).toContinuousLinearMap
    let C := fun s p=>cost basis E R (v s p) (column (H ▸ ζ : Reduction D.p (h+1)) s p)
      (k p) (1/2) (spare D ζ s p) p
    (∫⁻ s,∫⁻ p,∫⁻ y,C s (max 10 p) y ∂observed Λ ζ s (max 10 p) H E
      ∂bracketMeasure D.L ∂ClockSurvivalTablePrice.survivalMeasure d step)≤
        ENNReal.ofReal (D.q⁻¹^100*D.a)*bill D step Λ ν Ipos := by
  intro E sr hs R C
  have hc : ContDiff ℝ 2 E := hE.of_le (by norm_num)
  have hi : ContDiff ℝ 1 E.symm := hI.of_le (by norm_num)
  apply VisitStackAuxiliaryFixedLengthOmegaW.actual D H step ht u Λ ν hKL Ipos ζ E
    hE.continuous.measurable (ENNReal.ofReal (D.q⁻¹^100*D.a)) ENNReal.ofReal_ne_top C
  · intro s _ p hp
    exact measurable_cost basis E hc hi R _ _ (k p) (hk p hp) (hkP p hp) _ _ _
  · intro s hs' p hp
    have hRead := VisitStackAuxiliaryFixedLengthNativeMark.at_keep Λ D.p1 ζ H hs' hp E
      (k p) (hk p hp) (hkP p hp) (hLaw p hp)
    filter_upwards [hRead] with x hx
    intro y
    let z := readMark D (Λ.condKernel x) ζ s p y
    let y₀ := E (take H (x,y))
    have hz : observedMark (k p) p (column (H ▸ ζ : Reduction D.p (h+1)) s p) E y₀=z := hx y
    have hy₀ : y₀.1=x := hPos (take H (x,y))
    let Q := fun a : X=>R (dArray E (E.symm (a,y₀.2)) (lift (v s p) z)-lift (v s p) z)
    have hMain := V0808GainB2ActualCompleteHS.actual D H E₀ hE hI hPos hRoot hLocal
      ht u x z y (v s p) (hv s hs' p hp) basis
    change ENNReal.ofReal (hsSq basis (fderiv ℝ Q x))≤_ at hMain
    have hScale : (1/2:ℝ)^2*spare D ζ s p ^ 2≤1 := by
      calc
        _≤(1/2:ℝ)^2*1 := mul_le_mul_of_nonneg_left (spare_sq_le D ζ s hp) (sq_nonneg _)
        _≤_ := by norm_num
    have hSq : 0≤hsSq basis (fderiv ℝ Q x) :=
      Finset.sum_nonneg (fun i _=>sq_nonneg _)
    change ENNReal.ofReal ((1/2:ℝ)^2*spare D ζ s p ^ 2*
      hsSq basis (tangent E R (v s p) y₀ (observedMark (k p) p
        (column (H ▸ ζ : Reduction D.p (h+1)) s p) E y₀)))≤_
    rw [hz,tangent_eq E hc hi,hy₀]
    exact (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hSq hScale)).trans hMain

#print axioms tangent_eq
#print axioms measurable_cost
#print axioms survival
#assert_standard_axioms ColdStartV13.V0808GainB2IntegratedGeometry.compact_spare
#assert_standard_axioms ColdStartV13.V0808GainB2IntegratedGeometry.lengthColumn_mass
#assert_standard_axioms ColdStartV13.V0808GainB2IntegratedGeometry.lengthColumn_deriv
#assert_standard_axioms ColdStartV13.V0808GainB2IntegratedGeometry.tangent_eq
#assert_standard_axioms ColdStartV13.V0808GainB2IntegratedGeometry.measurable_cost
#assert_standard_axioms ColdStartV13.V0808GainB2IntegratedGeometry.survival
end
end ColdStartV13.V0808GainB2IntegratedGeometry
