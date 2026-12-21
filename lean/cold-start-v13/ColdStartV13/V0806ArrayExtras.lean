import ColdStartV13.V0806SignedPathOmega
import ColdStartV13.V0806TwoPrices
import ColdStartV13.VisitTerminalOriginalArrayOmegaMerge
import ColdStartV13.V0806ActualResidualBank

namespace ColdStartV13.V0806ArrayExtras
open Set MeasureTheory InformationTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryFullChronology (fullSlots)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement cost measurable_cost)
open ColdStartV13.VisitStackAuxiliaryFixedLengthHstarPayoff (readMark markRow)
open ColdStartV13.VisitCoefficientWeightedTable (weighted billRows)
open ColdStartV13.VisitCoefficientNativeOmegaTonelli (clipLen clip_eq)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitStackHstarNumerics (commonPrice)
open ColdStartV13.VisitGramGeometry (hs_nonneg)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitTerminalOriginalArrayOmegaMerge (row row_meas)
open ColdStartV13.VisitTerminalNativeTail (phaseEnergy actualLocal actualInitial Choice Kex)
open ColdStartV13.VisitCoefficientOriginalOmegaBank (field)
open ColdStartV13.VisitTerminalAllMarkOmega (charge budget)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.V0806SignedPathOmega (amount)
open scoped ENNReal BigOperators ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) h)

def wCost (C : Data d) (height : C.H=h+1) (E : S C≃S C) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) (k : ℝ→Joint X→ℝ)
    (v : ℝ→ℝ→Fin (M C.p h)→ℝ) (s p : ℝ) :=
  let c := column (height ▸ ζ : Reduction C.p (h+1)) s p
  ∫⁻y,cost E (v s p) c (k p) p y ∂observed Λ ζ s p height E

def rest (C : Data d) (height : C.H=h+1) (E : S C≃S C) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (k : ℝ→Joint X→ℝ) (v : ℝ→ℝ→Fin (M C.p h)→ℝ)
    (t : ℝ) (u : C.ClockChoice) (T : Finset (N C.p h)) (flag : N C.p h→Bool) (s p : ℝ) :=
  V0806ActualResidualBank.cost C height t u Λ ζ T flag s p+wCost C height E Λ ζ k v s p

/-- One precision/length slice, for the actual observed score column.
The supplied geometry certificate includes the full native HS estimate. -/
theorem w_bound (C : Data d) (height : C.H=h+1) (i j : Clock C.p) (hi : i∈rootIndices C.p)
    (l : List (Clock C.p)) (hl : l.length+1≤h) (R : Radii (l.length+1)) (E : S C≃S C)
    (hE : ContDiff ℝ 2 E) (hI : Continuous E.symm)
    (H : V0806SignedChronologicalStack.Geometry C height i j hi l hl R E)
    {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (k : ℝ→Joint X→ℝ) (v : ℝ→ℝ→Fin (M C.p h)→ℝ)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) (hv : ∑j,(v s p j)^2≤4)
    (hk : ContDiff ℝ 2 (k p)) (hpos : ∀x,0<k p x)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k p)) :
    wCost C height E Λ ζ k v s p≤amount C*(∫⁻x,billRows C t u (Λ.condKernel x) x ζ s p ∂Λ.fst) := by
  let c := column (height ▸ ζ : Reduction C.p (h+1)) s p
  apply VisitStackAuxiliaryFixedLengthOmegaW.at_length C height ht u Λ ζ hs hp E hE.continuous.measurable
    (amount C) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by finiteness)) (cost E (v s p) c (k p) p)
    (measurable_cost E hE hI _ _ _ hk hpos _)
  filter_upwards [VisitStackAuxiliaryFixedLengthNativeMark.at_keep Λ C.p1 ζ height hs hp E (k p) hk hpos hLaw] with x hx
  intro y
  let z := readMark C (Λ.condKernel x) ζ s p y
  let Y := take height (x,y)
  let T := fun j=>markRow C t u (Λ.condKernel x) x ζ s p j y
  let K := commonPrice C.q C.a
  unfold cost
  rw [E.symm_apply_apply,hx y]
  have point := H.2 ht u 0 0 x z y (v s p) (stdOrthonormalBasis ℝ X)
  dsimp only at point
  have hZ : ENNReal.ofReal (‖displacement E (v s p) Y z‖^2)≤
      ENNReal.ofReal (2*K*(∑j,(v s p j)^2))*(((l.length+1+1:ℕ):ℝ≥0∞)*weighted 0 T) :=
    (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (hs_nonneg _ _))).trans point
  have hP : 0≤K := by dsimp [K,commonPrice]; have := C.pars.1; have := C.frame.q_pos; positivity
  have hCoeff : 2*K*(∑j,(v s p j)^2)≤8*K := (mul_le_mul_of_nonneg_left hv
    (mul_nonneg (by norm_num) hP)).trans_eq (by ring)
  have hL : l.length+1+1≤C.k+1 := by have hH : C.H≤C.k := Nat.div_le_self _ _; omega
  have hL' : ((l.length+1+1:ℕ):ℝ≥0∞)≤((C.k+1:ℕ):ℝ≥0∞) := by exact_mod_cast hL
  have hw : weighted 0 T≤weighted t T := by simp only [weighted,zero_pow (by decide : 2≠0),ENNReal.ofReal_zero,zero_mul,add_zero];exact le_self_add
  exact hZ.trans ((mul_le_mul' (ENNReal.ofReal_le_ofReal hCoeff) (mul_le_mul' hL' hw)).trans_eq (mul_assoc _ _ _).symm)

def major (C : Data d) (height : C.H=h+1) (t : ℝ) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (flag : N C.p h→Bool) (s p : ℝ) :=
  (∑j,∫⁻x,row C height t u Λ ζ flag j s x p ∂Λ.fst)+
    amount C*(∫⁻x,billRows C t u (Λ.condKernel x) x ζ s p ∂Λ.fst)

theorem major_meas (C : Data d) (height : C.H=h+1) {t : ℝ} (ht : t∈Icc 0 (1/2))
    (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (flag : N C.p h→Bool) :
    Measurable (fun z : ℝ×ℝ=>major C height t u Λ ζ flag (clipLen z.1) (max 10 z.2)) := by
  let reorder := fun z : (ℝ×ℝ)×X=>(z.1.1,(z.2,z.1.2))
  have hO : Measurable reorder := by fun_prop
  apply Measurable.add
  · exact Finset.measurable_sum _ (fun j _=>((row_meas C height ht u Λ ζ flag j).comp hO).lintegral_prod_right')
  · have h := VisitCoefficientWeightedTable.initial_meas C ht u Λ (fun z : (ℝ×ℝ)×X=>z.2) measurable_snd ζ
      (fun z=>z.1.1) (fun z=>z.1.2) (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
    have eq (x : ℝ) : VisitTerminalCharts.clip (1/16) x=clipLen x := by
      unfold VisitTerminalCharts.clip clipLen; rw [min_comm x (1/16)]
    simp_rw [eq] at h
    exact measurable_const.mul h.lintegral_prod_right'

theorem err_bound (C : Data d) (height : C.H=h+1) {t : ℝ} (ht : t∈Icc 0 (1/2))
    (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (T : Finset (N C.p h)) (flag : N C.p h→Bool) (s : ℝ) {p : ℝ} (hp : 10≤p) :
    V0806ActualResidualBank.cost C height t u Λ ζ T flag s p≤∑j,∫⁻x,row C height t u Λ ζ flag j s x p ∂Λ.fst := by
  refine (V0806ActualResidualBank.at_precision C height ht u Λ ζ T flag s hp).trans_eq ?_
  simp only [Fintype.sum_sum_type,Fintype.sum_bool,Fintype.sum_prod_type,row,phaseEnergy,actualInitial,actualLocal,
    Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,↓reduceIte]
  simp_rw [Fin.sum_univ_three]
  simp only [show field (0:Fin 3)=.lag from rfl,show field (1:Fin 3)=.vel from rfl,
    show field (2:Fin 3)=.residual from rfl]
  ac_rfl

/-- Add W and the actual residual bank to a score estimate without asking
for a precision-measurable choice of k or test columns. -/
theorem attach : ∃ Amin : ℕ,∀{d : ℕ} (C : Data d),Amin≤C.A→
    let h := C.H-1
    ∀(height : C.H=h+1) (i j : Clock C.p) (hi : i∈rootIndices C.p) (l : List (Clock C.p))
      (hl : l.length+1≤h) (R : Radii (l.length+1)) (E : State d (M C.p h)≃State d (M C.p h)),
    ContDiff ℝ 3 E → ContDiff ℝ 3 E.symm → V0806SignedChronologicalStack.Geometry C height i j hi l hl R E →
    ∀(step : ℕ) {t : ℝ},t∈Icc 0 (1/2)→∀(u : C.ClockChoice)
      (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ] (ν : Measure (Space d)) [IsProbabilityMeasure ν],
    klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤→∀(I : ℝ≥0∞) (ζ : Reduction C.p C.H)
      (k : ℝ→Joint (Space d)→ℝ) (v : ℝ→ℝ→Fin (M C.p h)→ℝ),
    (∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀x,0<k p x) ∧
      (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
        (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (Space d))) (k p)) →
    (∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→∑j,(v s p j)^2≤4) →
    ∀(T : Finset (N C.p h)) (flag : N C.p h→Bool) (F : ℝ→ℝ→ℝ≥0∞) (U : ℝ≥0∞),
    (∫⁻s,∫⁻p,F s (max 10 p) ∂bracketMeasure C.L ∂survivalMeasure d step)≤U →
    let G := rest C height E Λ ζ k v t u T flag
    (∫⁻s,∫⁻p,F s (max 10 p)+G s (max 10 p) ∂bracketMeasure C.L ∂survivalMeasure d step) ≤
      U+(charge C.q*ENNReal.ofReal C.a+amount C*Data.pricePolynomial C.q⁻¹)*budget C step Λ ν I ∧
    ∀{s p : ℝ},s∈Icc (0:ℝ) (1/16)→10≤p→p≤endPoint C.L+6 →
      G s p≤(ENNReal.ofReal (C.q⁻¹^567)+ENNReal.ofReal (C.q⁻¹^96))*(1+Kex Λ ν) := by
  obtain ⟨A,hA⟩ := VisitTerminalOriginalArrayOmegaMerge.actual
  obtain ⟨B,hB⟩ := V0806ActualResidualBank.actual
  refine ⟨max A B,?_⟩
  intro d C hMin h height i j hi l hl R E hE hI hG step t ht u Λ iΛ ν iν hKL I ζ k v hk hv T flag F U hF G
  let M := major C height t u Λ ζ flag
  have hAmount : amount C≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by finiteness)
  have hM := hA C ((le_max_left A B).trans hMin) step ht u Λ ν hKL I ζ flag 1 (amount C)
    (by norm_num) hAmount M (fun _ _ _ _=>by rw [one_mul];exact le_rfl)
  have hg (s : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) (p : ℝ) (hp : 10≤p) : G s p≤M s p :=
    add_le_add (err_bound C height ht u Λ ζ T flag s hp)
      (w_bound C height i j hi l hl R E (hE.of_le (by norm_num)) hI.continuous hG ht u Λ ζ k v hs hp
        (hv s hs p hp) (hk p hp).1 (hk p hp).2.1 (hk p hp).2.2)
  constructor
  · have h := V0806TwoPrices.actual d C.L step (fun s p=>F s p+G s p) F M
      (fun z=>(M (clipLen z.1) (max 10 z.2))) (major_meas C height ht u Λ ζ flag)
      (fun s hs p=>by rw [clip_eq hs]) (K:=1) (by norm_num)
      (fun s hs p hp=>by rw [one_mul];exact add_le_add le_rfl (hg s hs p hp)) hF hM
    simpa only [one_mul] using h
  · intro s p hs hp hTop
    have hr := (hB C ((le_max_right A B).trans hMin) step ht u Λ ν hKL I ζ height T flag).2 hs hp hTop
    have hw := V0806SignedPathOmega.rough_of_first C height (fullSlots i hi (j::l) hl) R E hE hI.continuous
      hG.1 Λ ν hKL k hk ζ hs hp hTop (v s p) (hv s hs p hp)
    rw [add_mul]
    exact add_le_add hr (hw.trans (mul_le_mul' le_rfl (self_le_add_left _ _)))

def wTariff (b : ℝ) := ENNReal.ofReal (2^86*b^24)

theorem amount_le (C : Data d) : amount C≤wTariff C.q⁻¹*ENNReal.ofReal C.a := by
  let b := C.q⁻¹
  have hb : 2≤b := VisitTerminalRoughLagPolynomial.qInv_ge_two C
  have hb₀ : 0≤b := by linarith
  have hA : 1≤C.A := by have := C.hA; omega
  have hk : (C.k:ℝ)≤b := VisitScheduledAccuracy.schedule_depth_le_inverse_q C.k16 hA
  have hK : ((C.k+1:ℕ):ℝ)≤2*b := by push_cast;linarith
  have ha := C.pars.1.le
  change ENNReal.ofReal (8*(2^82*C.a*b^23))*((C.k+1:ℕ):ℝ≥0∞)≤ENNReal.ofReal (2^86*b^24)*ENNReal.ofReal C.a
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (show 0≤8*(2^82*C.a*b^23) from by positivity),
    ←ENNReal.ofReal_mul (show 0≤2^86*b^24 from by positivity)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hK (show 0≤8*(2^82*C.a*b^23) from by positivity)).trans_eq (by ring))

/-- The score, the true native residuals and the actual tested W are
integrated together. All tariffs outside the aT factor are universal
polynomials in q⁻¹; the same fields are priced up to the shifted end. -/
def Combined (C : Data d) (height : C.H=h+1) (E : S C≃S C) (step : ℕ) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (ν : Measure X) (I : ℝ≥0∞) (ζ : Reduction C.p C.H)
    (k : ℝ→Joint X→ℝ) (F : ℝ→ℝ→ℝ≥0∞) (Sg Rg : ℝ≥0∞) : Prop :=
  ∀{t : ℝ},t∈Icc (0:ℝ) (1/2)→∀(u : C.ClockChoice) (T : Finset (N C.p h)) (flag : N C.p h→Bool)
    (v : ℝ→ℝ→Fin (M C.p h)→ℝ),(∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→∑j,(v s p j)^2≤4)→
    let G := rest C height E Λ ζ k v t u T flag
    (∫⁻s,∫⁻p,F s (max 10 p)+G s (max 10 p) ∂bracketMeasure C.L ∂survivalMeasure d step) ≤
      (Sg+charge C.q+wTariff C.q⁻¹*Data.pricePolynomial C.q⁻¹)*ENNReal.ofReal C.a*budget C step Λ ν I ∧
    ∀{s p : ℝ},s∈Icc (0:ℝ) (1/16)→10≤p→p≤endPoint C.L+6→
      F s p+G s p≤(Rg+ENNReal.ofReal (C.q⁻¹^567)+ENNReal.ofReal (C.q⁻¹^96))*(1+Kex Λ ν)

theorem combine : ∃ Amin : ℕ,∀{d : ℕ} (C : Data d),Amin≤C.A→
    let h := C.H-1
    ∀(height : C.H=h+1) (i j : Clock C.p) (hi : i∈rootIndices C.p) (l : List (Clock C.p))
      (hl : l.length+1≤h) (R : Radii (l.length+1)) (E : State d (M C.p h)≃State d (M C.p h)),
    ContDiff ℝ 3 E → ContDiff ℝ 3 E.symm → V0806SignedChronologicalStack.Geometry C height i j hi l hl R E →
    ∀(step : ℕ) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ] (ν : Measure (Space d)) [IsProbabilityMeasure ν],
    klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤→∀(I : ℝ≥0∞) (ζ : Reduction C.p C.H) (k : ℝ→Joint (Space d)→ℝ),
    (∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀x,0<k p x) ∧
      (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
        (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (Space d))) (k p)) →
    ∀(F : ℝ→ℝ→ℝ≥0∞) (Sg Rg : ℝ≥0∞),
    (∫⁻s,∫⁻p,F s (max 10 p) ∂bracketMeasure C.L ∂survivalMeasure d step)≤Sg*ENNReal.ofReal C.a*budget C step Λ ν I →
    (∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→p≤endPoint C.L+6→F s p≤Rg*(1+Kex Λ ν)) →
    Combined C height E step Λ ν I ζ k F Sg Rg := by
  obtain ⟨A,hA⟩ := attach
  refine ⟨A,?_⟩
  intro d C hMin h height i j hi l hl R E hE hI hGeo step Λ iΛ ν iν hKL I ζ k hk F Sg Rg hS hR t ht u T flag v hv G
  obtain ⟨sharp,rough⟩ := hA C hMin height i j hi l hl R E hE hI hGeo step ht u Λ ν hKL I ζ k v hk hv
    T flag F _ hS
  refine ⟨sharp.trans ((add_le_add le_rfl (mul_le_mul' (add_le_add le_rfl (mul_le_mul' (amount_le C) le_rfl)) le_rfl)).trans_eq (by ring)),?_⟩
  intro s p hs hp htop
  exact (add_le_add (hR s hs p hp htop) (rough hs hp htop)).trans_eq (by ring)

#print axioms combine
#print axioms w_bound
#print axioms attach
end
end ColdStartV13.V0806ArrayExtras

#assert_standard_axioms ColdStartV13.V0806ArrayExtras.combine
