import ColdStartV13.V0806ArrayExtras
import ColdStartV13.V0806InitialLiteralTranspose
import ColdStartV13.V0806NativeFixedLengthDensity
import ColdStartV13.V0806ContinuousRootStack
import ColdStartV13.V0806InitialObservedScore
import ColdStartV13.V0806InitialDensityFourth

/-! The continuous initial clock with its *unchanged* padded chart. The true
initial covector, selected residuals and array defect are integrated together;
the inverse is differentiated at fixed observations. This includes t=0. -/
namespace ColdStartV13.V0806InitialAggregate
open Set MeasureTheory InformationTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTriangularTrace (Tape)
open ColdStartV13.VisitNativeTraceRead (Slots pack_fill)
open ColdStartV13.VisitStackFullSourceLaw (fitted)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthHstarPayoff (markRow readMark)
open ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement cost measurable_cost)
open ColdStartV13.VisitStackHstarNumerics (commonPrice)
open ColdStartV13.VisitSparePhysical (basis basis_unit precisionGain)
open ColdStartV13.VisitLiteralTimeVelocity (chartT)
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
open ColdStartV13.ComparisonPhysicalDraws (Input comparisonZ)
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitCoefficientWeightedTable (weighted billRows)
open ColdStartV13.VisitTerminalOriginalArrayOmegaMerge (row)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitTerminalNativeTail (Kex)
open ColdStartV13.VisitTerminalAllMarkOmega (budget charge)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.VisitGramGeometry (hsSq hs_nonneg)
open ColdStartV13.VisitStackPureInitialRowPrice (initialGram)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.V0806ArrayExtras (wCost rest)
open scoped ENNReal BigOperators ContDiff
noncomputable section

variable {d h : ℕ}
local notation "X" => Space d
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "S" C:max => State d (M (Data.p C) h)

def Transpose (C : Data d) (E : S C≃S C) : Prop :=
  let R := lift (d:=d) (basis (slot (p:=C.p) (h:=h) none))
  ∀ (x : X) (w z : A C) {J : Type} [Fintype J] (e : OrthonormalBasis J ℝ X),
    let K := fun a : X=>(fderiv ℝ (fun b : A C=>(E.symm (a,b)).2) w).adjoint z
    let H := initialGram C.frame (GibbsCurvature.gibbs (GibbsCurvature.scaledPotential C.U C.a)) (x,R.adjoint (E.symm (x,w)).2)
    let u := R.adjoint z
    ‖K x-z‖^2≤(12*priceC C.q)^2*C.a*H u u ∧
    hsSq e (fderiv ℝ K x)≤256*(12*priceC C.q)^2*C.a*H u u ∧
    H (R.adjoint (K x)) (R.adjoint (K x))≤4*H u u

theorem transpose (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (E : S C≃S C) (he : ∀y,E y=chartT C.frame C.p1 (lift (basis (slot none))) (t,y)) :
    Transpose C E := by
  let R := lift (d:=d) (basis (slot (p:=C.p) (h:=h) none))
  intro x w z J iJ b K H u
  have hp := V0806InitialLiteralTranspose.actual C (slot (p:=C.p) (h:=h) none) ht E he x w z b
  change ‖K x-z‖^2≤(12*priceC C.q)^2*C.a*H u u ∧
    hsSq b (fderiv ℝ K x)≤4*((12*priceC C.q)^2*C.a)*H u u ∧
    H (R.adjoint (K x)) (R.adjoint (K x))≤4*H u u at hp
  refine ⟨hp.1,hp.2.1.trans ?_,hp.2.2⟩
  have hpos := (sq_nonneg ‖K x-z‖).trans hp.1
  calc
    _ = 4*((12*priceC C.q)^2*C.a*H u u) := by ring
    _ ≤ 256*((12*priceC C.q)^2*C.a*H u u) := mul_le_mul_of_nonneg_right (by norm_num) hpos
    _ = _ := by ring

/-- Both the full observed score and the matrix/row prices are on a single
chosen full-array chart. The explicit polynomial is uniform in the ambient
dimension, the retained length and the tested column. -/
theorem actual :
    ∃ Amin : ℕ,∀{d : ℕ} (C : Data d),Amin≤C.A→
    let h := C.H-1
    ∀(height : C.H=h+1) {t : ℝ},t∈Icc (0:ℝ) (1/2)→
    let r : Slots (M C.p h) 0 := .root (slot none)
    let hr : r.rows.Nodup := List.nodup_singleton _
    ∃e : Tape (Space d) 0≃Tape (Space d) 0,
      let E := fitted r hr e
      (∀a b (z : Input C.p (h+1) d),rootReadout C.frame a b (2*t) z=
        z.1.1+t • (e (z.1.1,comparisonZ a b z)).2) ∧
      (∀y,E y=chartT C.frame C.p1 (lift (basis (slot none))) (t,y)) ∧
      Transpose C E ∧ V0806ChronologicalRegularity.Regular E ∧ V0806ChronologicalRegularity.Densities C E ∧
      (∃K : ℕ,V0806InitialDensityFourth.Paid C E K) ∧
      ∀(step : ℕ) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
        (ν : Measure (Space d)) [IsProbabilityMeasure ν],klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤→
      ∀(I : ℝ≥0∞) (ζ : Reduction C.p C.H) (k : ℝ→Joint (Space d)→ℝ),
      (∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
        (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
           (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (Space d))) (k p)) →
      let c := fun s p=>column (height ▸ ζ : Reduction C.p (h+1)) s p
      let F := V0806InitialObservedScore.slice C height t Λ E k ζ
      (∀s∈Icc (0:ℝ) (1/16),∀p,10≤p → observed Λ ζ s p height E=
        densityLaw (vol d (M C.p h)) (obs E (raw (k p) (c s p))) ∧
        F s p=∫⁻x,VisitCoefficientInitialOmega.scoreEnergy C t Λ ζ s x p ∂Λ.fst) ∧
      ∀(u : C.ClockChoice) (T : Finset (N C.p h)) (flag : N C.p h→Bool) (v : ℝ→ℝ→Fin (M C.p h)→ℝ),
      (∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→∑j,(v s p j)^2≤4) →
      let G := rest C height E Λ ζ k v t u T flag
      (∫⁻s,∫⁻p,F s (max 10 p)+G s (max 10 p) ∂bracketMeasure C.L ∂survivalMeasure d step)≤
        (2*charge C.q+V0806ArrayExtras.wTariff C.q⁻¹*Data.pricePolynomial C.q⁻¹)*
        ENNReal.ofReal C.a*budget C step Λ ν I ∧
      ∀{s p : ℝ},s∈Icc (0:ℝ) (1/16)→10≤p→p≤endPoint C.L+6→
        F s p+G s p≤(2*ENNReal.ofReal (C.q⁻¹^567)+ENNReal.ofReal (C.q⁻¹^96))*(1+Kex Λ ν) := by
  obtain ⟨A₀,hA⟩ := VisitTerminalOriginalArrayOmegaMerge.actual
  obtain ⟨B,hB⟩ := V0806ActualResidualBank.actual
  obtain ⟨D,hD⟩ := V0806InitialObservedScore.price
  refine ⟨max A₀ (max B D),?_⟩
  intro d C hMin h H t ht r hr
  obtain ⟨_,e,_,heD,heI,hRead,hFull,hReg,hFirst,hPrice⟩ := V0806ContinuousRootStack.actual C H ht
  let E := fitted r hr e
  have hC : ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm :=
    VisitTraceExtension.parallelChart_jets (r.pack (d:=d)) r.fill (pack_fill r hr) e heD heI
  obtain ⟨K,hK⟩ := V0806InitialDensityFourth.actual (d:=d)
  refine ⟨e,hRead,hFull,transpose C ht E hFull,hReg,V0806ChronologicalRegularity.densities C E hReg,
    ⟨K,hK C H ht E hFull⟩,?_⟩
  intro step Λ iΛ ν iν hKL I ζ k hk c F
  have hS (s : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) (p : ℝ) (hp : 10≤p) :
      F s p=∫⁻x,VisitCoefficientInitialOmega.scoreEnergy C t Λ ζ s x p ∂Λ.fst :=
    V0806InitialObservedScore.at_precision C H ht Λ ζ hs hp E hC.1.continuous.measurable
      hC.2.continuous.measurable hFull _ (hk p hp).1 (hk p hp).2.1 (hk p hp).2.2
  refine ⟨fun s hs p hp=>⟨(V0806NativeFixedLengthDensity.actual Λ C.p1 ζ H hs hp (k p)
    (hk p hp).1 (hk p hp).2.1 (hk p hp).2.2 E hC.1 hC.2).1,hS s hs p hp⟩,?_⟩
  intro u T flag v hv G
  let W := ENNReal.ofReal (8*commonPrice C.q C.a)
  have hW : W≤V0806SignedPathOmega.amount C := by
    change W≤W*((C.k+1:ℕ):ℝ≥0∞)
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le C.k))
  have hBank {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
      wCost C H E Λ ζ k v s p≤W*(∫⁻x,billRows C t u (Λ.condKernel x) x ζ s p ∂Λ.fst) := by
    let a := v s p
    apply VisitStackAuxiliaryFixedLengthOmegaW.at_length C H ht u Λ ζ hs hp E hC.1.continuous.measurable
      W ENNReal.ofReal_ne_top (cost E a (c s p) (k p) p) (measurable_cost E (hC.1.of_le (by norm_num))
        hC.2.continuous _ _ _ (hk p hp).1 (hk p hp).2.1 _)
    filter_upwards [VisitStackAuxiliaryFixedLengthNativeMark.at_keep Λ C.p1 ζ H hs hp E (k p)
        (hk p hp).1 (hk p hp).2.1 (hk p hp).2.2] with x hx
    intro y
    let z := readMark C (Λ.condKernel x) ζ s p y
    let T₀ := weighted t (fun j=>markRow C t u (Λ.condKernel x) x ζ s p j y)
    let raw₀ := take H (x,y)
    let K₀ := commonPrice C.q C.a
    unfold cost
    rw [E.symm_apply_apply,hx y]
    have point := hPrice u x z y a (stdOrthonormalBasis ℝ (Space d))
    dsimp only at point
    have h₁ : ENNReal.ofReal (‖displacement E a raw₀ z‖^2)≤ENNReal.ofReal (2*K₀*(∑j,(a j)^2))*T₀ :=
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (hs_nonneg _ _))).trans point
    have hP : 0≤K₀ := by dsimp [K₀,commonPrice]; have := C.pars.1; have := C.frame.q_pos; positivity
    have hm : 2*K₀*(∑j,(a j)^2)≤8*K₀ := (mul_le_mul_of_nonneg_left (hv s hs p hp)
      (mul_nonneg (by norm_num) hP)).trans_eq (by ring)
    exact h₁.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hm) le_rfl)
  constructor
  · have bound := hA C ((le_max_left A₀ _).trans hMin) step ht u Λ ν hKL I ζ flag 2 W
        (by norm_num) ENNReal.ofReal_ne_top (fun s p=>F s p+G s p) (by
      intro s hs p hp
      let row₀ := fun j=>∫⁻x,row C H t u Λ ζ flag j s x p ∂Λ.fst
      have hp₀ : F s p≤∑j,row₀ j := (hS s hs p hp).trans_le
        (show row₀ (.inl false)≤∑j,row₀ j from Finset.single_le_sum (fun _ _=>zero_le) (Finset.mem_univ (Sum.inl false : Bool ⊕ (N C.p h × Fin 3))))
      have he := V0806ArrayExtras.err_bound C H ht u Λ ζ T flag s hp
      change F s p+(V0806ActualResidualBank.cost C H t u Λ ζ T flag s p+_)≤_
      exact (add_le_add hp₀ (add_le_add he (hBank hs hp))).trans_eq (by dsimp only [row₀];ring))
    exact bound.trans ((mul_le_mul' (add_le_add le_rfl (mul_le_mul' (hW.trans (V0806ArrayExtras.amount_le C))
      le_rfl)) le_rfl).trans_eq (by ring))
  · intro s p hs hp hTop
    have hm := (le_max_right A₀ (max B D)).trans hMin
    have hF := (hD C ((le_max_right B D).trans hm) H ht E hC.1.continuous.measurable hC.2.continuous.measurable
      hFull step u Λ ν hKL I ζ k hk).2 hs hp hTop
    have hG := (hB C ((le_max_left B D).trans hm) step ht u Λ ν hKL I ζ H T flag).2 hs hp hTop
    have hw := V0806SignedPathOmega.rough_of_first C H r .root E hC.1 hC.2.continuous hFirst Λ ν hKL k hk
      ζ hs hp hTop (v s p) (hv s hs p hp)
    let P := 1 + Kex Λ ν
    let L := ENNReal.ofReal (C.q⁻¹^567)
    let Q := ENNReal.ofReal (C.q⁻¹^96)
    have hKex : Kex Λ ν ≤ P := le_add_of_nonneg_left (zero_le : (0 : ℝ≥0∞) ≤ 1)
    have hw' : wCost C H E Λ ζ k v s p ≤ Q * P :=
      (show wCost C H E Λ ζ k v s p ≤ Q * Kex Λ ν from hw).trans (mul_le_mul' le_rfl hKex)
    change F s p + (V0806ActualResidualBank.cost C H t u Λ ζ T flag s p + wCost C H E Λ ζ k v s p) ≤ _
    calc
      _ ≤ L*P + (L*P + Q*P) := add_le_add hF (add_le_add hG hw')
      _ = _ := by dsimp only [L,Q,P]; ring

#print axioms transpose
#print axioms actual
end
end ColdStartV13.V0806InitialAggregate

#assert_standard_axioms ColdStartV13.V0806InitialAggregate.actual
