import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalTrueJointPaid
import ColdStartV13.V0808GainBookPhysicalPairedSignedNativeOmegaAv
import ColdStartV13.V0808GainChronologicalReceiver
import ColdStartV13.V0808GainBookSignedAverage
import ColdStartV13.V0808GainAllChartBook

/-! The same chronological defect and lag on the two terminal precision
windows; unlike the normal bracket this part uses the exact one-step
precision ceiling for the already selected physical Book. -/
namespace ColdStartV13.V0808GainChronologicalJointTerminal
open Set MeasureTheory ProbabilityTheory InformationTheory
open VisitArrayConditioning VisitNativeAncestralDensity
open VisitJointPhaseWhite (Joint)
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitStackAuxiliaryFullLabels (M)
open VisitActualPathHessianPrice (pathRadius)
open V0808GainMaximumReadback (Path t₀)
open V0808GainAllChartBook (height Material)
open V0808GainBookTrueAverage (qPrice)
open V0808GainChronologicalTrueJointPaid (profile rootPoint)
open V0808GainBookPhysicalPairedSignedNativeOmegaAv (Ωcharge Avcharge)
open V0808GainStockScoreChronological (Admissible)
open V0808GainAvTail (bill)
open VisitLengthEnds (cutoffConstant)
open VisitLengthDensity (law)
open ClockSurvivalTablePrice (survivalMeasure)
open OuterTableColumns (bracketMeasure)
open ComparisonTableTree (radius rootRadius rootRadius_bounds)
open VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open VisitGrid (Cube outIndex)
open VisitLocalActualRayEnvelope (boxNode)
open V0808GainBookAncestorClock (choice withCurrent)
open V0808GainBookTrueWordPay (τ)
open V0808GainBookTrueBank (S)
open V0808GainGridWideMark (energy)
open V0808GainGridRefreshAnchor (zeroTime)
open V0808GainGridOptionTerminal (terminalCap)
open VisitCoefficientPhysicalDyadic (base)
open VisitPrecisionAverage (endPoint)
open private cap_le from ColdStartV13.V0808GainBookSignedAverage
open scoped ENNReal ContDiff
noncomputable section
set_option maxHeartbeats 1300000
variable {d : ℕ}
local notation "X" => Space d

private theorem upper_of_true (C : Data d) (K : ℝ≥0∞) :
    qPrice C*(ENNReal.ofReal (C.q⁻¹^567)*(1+K))≤ENNReal.ofReal (C.q⁻¹^590)*(1+K) := by
  let b := C.q⁻¹
  have hb : 1≤b := (by norm_num : (1:ℝ)≤2).trans (V0808GainTailNumerics.two_le C)
  unfold qPrice
  rw [←mul_assoc,←ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans hb) _),←pow_add]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hb (by decide))) le_rfl

private theorem upper_of_grid (C : Data d) (K : ℝ≥0∞) :
    qPrice C*(ENNReal.ofReal (C.q⁻¹^567)*(1+K)+
      (2*ENNReal.ofReal ((base C)⁻¹^4)+4*terminalCap C*K))≤ENNReal.ofReal (C.q⁻¹^590)*(1+K) := by
  let b := C.q⁻¹
  let Q := fun n : ℕ=>ENNReal.ofReal (b^n)
  have hb : 2≤b := V0808GainTailNumerics.two_le C
  have hb₁ : 1≤b := (by norm_num : (1:ℝ)≤2).trans hb
  have hb₀ : 0≤b := zero_le_one.trans hb₁
  have hbase : 1≤base C := by unfold base;exact one_le_pow₀ (by norm_num : (1:ℝ)≤2)
  have hbase' : ENNReal.ofReal ((base C)⁻¹^4)≤1 := by
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hbase))
      ((inv_le_one₀ (zero_lt_one.trans_le hbase)).mpr hbase))
  have hB (j : ℕ) (hj : j≤567) : Q j≤Q 567 :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hb₁ hj)
  have hNum (n : ℕ) (hn : (n:ℝ)≤2^n) : (n:ℝ≥0∞)≤Q n := by
    rw [←ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (hn.trans (pow_le_pow_left₀ (by norm_num) hb n))
  have hmul (n m : ℕ) : Q n*Q m=Q (n+m) := by
    unfold Q
    rw [←ENNReal.ofReal_mul (pow_nonneg hb₀ _),←pow_add]
  have hA : (2:ℝ≥0∞)≤Q 2 := by simpa only [Nat.cast_ofNat] using hNum 2 (by norm_num)
  have h2 : 2*ENNReal.ofReal ((base C)⁻¹^4)≤Q 567 := calc
    _≤2*1 := mul_le_mul' le_rfl hbase'
    _=2 := mul_one _
    _≤Q 2 := hA
    _≤Q 567 := hB 2 (by decide)
  have h4 : 4*terminalCap C≤Q 567 := calc
    _≤Q 2*Q 565 := mul_le_mul' (by
      rw [←ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal ((by norm_num : (4:ℝ)≤2^2).trans
        (pow_le_pow_left₀ (by norm_num) hb 2))) (cap_le C)
    _=_ := hmul 2 565
  change Q 11*(Q 567*(1+K)+(2*ENNReal.ofReal ((base C)⁻¹^4)+4*terminalCap C*K))≤Q 590*(1+K)
  calc
    _≤Q 11*(Q 567*(1+K)+(Q 567+Q 567*K)) :=
      mul_le_mul' le_rfl (add_le_add le_rfl (add_le_add h2 (mul_le_mul' h4 le_rfl)))
    _=Q 11*(2*(Q 567*(1+K))) := by ring
    _≤Q 11*(Q 2*(Q 567*(1+K))) := mul_le_mul' le_rfl (mul_le_mul' hA le_rfl)
    _=Q (11+(2+567))*(1+K) := by rw [←mul_assoc (Q 2),hmul,←mul_assoc,hmul]
    _≤_ := mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hb₁ (by decide))) le_rfl

theorem actual : ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A →
    ∀ (p : Path C),p.row≠some none → ∀ (_step : ℕ)
      (Λ : Measure ((Space d)×(Space d))) [IsProbabilityMeasure Λ]
      (ν : Measure (Space d)) [IsProbabilityMeasure ν],
      klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    ∀ (_Ip : ℝ≥0∞) (ζ : Reduction C.p C.H)
      (E : State d (M C.p (C.H-1))≃State d (M C.p (C.H-1))) (c : Fin (M C.p (C.H-1))→ℝ),
      ContDiff ℝ 3 E → ContDiff ℝ 3 E.symm → Material C p.start p.clock p.row E c →
    ∀ (k : ℝ→Joint (Space d)→ℝ),Admissible Λ k →
    ∀ {s v : ℝ},s∈Icc (0:ℝ) (1/16) → 10≤v → v≤endPoint C.L+6 →
    let r := pathRadius (C.w p.start p.clock p.row).d
    profile C (height C) Λ ζ E (lift c).adjoint (r^2) k s v≤
      ENNReal.ofReal (C.q⁻¹^590)*(1+Data.excess Λ ν) := by
  obtain ⟨A₀,hB⟩ := V0808GainBookTrueBank.terminal
  obtain ⟨A₁,hGrid⟩ := V0808GainGridOptionPrice.actual 4
  refine ⟨max A₀ A₁,?_⟩
  intro d C hA p hStar step Λ _ ν _ hKL Ip ζ E c hE hI hMat k hk s v hs hv hvTop r
  let K := Data.excess Λ ν
  have hTerminal (u : C.ClockChoice) {t : ℝ} (ht : t∈Icc 0 (1/2)) :
      S C (height C) u t Λ ζ s v≤ENNReal.ofReal (C.q⁻¹^567)*(1+K) :=
    hB d C ((le_max_left _ _).trans hA) u ht Λ ν hKL ζ hs hv hvTop
  have hTrue (u : C.ClockChoice) {t w : ℝ} (ht : t∈Icc 0 (1/2))
      (hP : profile C (height C) Λ ζ E (lift c).adjoint w k s v≤qPrice C*S C (height C) u t Λ ζ s v) :
      profile C (height C) Λ ζ E (lift c).adjoint w k s v≤ENNReal.ofReal (C.q⁻¹^590)*(1+K) :=
    hP.trans ((mul_le_mul' le_rfl (hTerminal u ht)).trans (upper_of_true C K))
  have hRoot (t : ℝ) (ht : t∈Icc 0 (1/2)) (hm : V0808GainLiteralRootBook.RootMaterial C E c t)
      (hR : r^2=1-t^2) :
      profile C (height C) Λ ζ E (lift c).adjoint (r^2) k s v≤ENNReal.ofReal (C.q⁻¹^590)*(1+K) := by
    rw [hR]
    exact hTrue p.clock ht (rootPoint C (height C) p.clock t Λ ζ E c hE hI hm k hk hs hv)
  have hh : C.H-1≤C.k := (Nat.sub_le _ _).trans (Nat.div_le_self _ _)
  rcases hRow : p.row with _|j
  · have hr : r^2=1-(p.start:ℝ)^2 := by
      change pathRadius (C.w p.start p.clock p.row).d^2=_
      rw [hRow]
      change (Real.sqrt (1-∑_i : Fin 1,(p.start:ℝ)^2))^2=_
      rw [Fintype.sum_unique,Real.sq_sqrt (by nlinarith [p.start.property.1,p.start.property.2])]
    exact hRoot p.start p.start.property (by simpa only [Material,hRow] using hMat) hr
  rcases j with _|j
  · exact False.elim (hStar hRow)
  obtain ⟨i,b⟩ := j
  let t := ColdStartV13.Quadrature.node ((2^C.p)^2) i.val/2
  have ht : t∈Icc (0:ℝ) (1/2) := by
    have h := ColdStartV13.QuadratureError.node_mem_unitInterval ((2^C.p)^2) i.val
    exact ⟨by unfold t;linarith [h.1],by unfold t;linarith [h.2]⟩
  have hRootRadius : (rootRadius C.p i.val)^2=1-t^2 := by
    change (Real.sqrt (1-t^2))^2=1-t^2
    have ht2 : t^2≤(1/2:ℝ)^2 := pow_le_pow_left₀ ht.1 ht.2 2
    exact Real.sq_sqrt (by linarith only [ht2])
  rcases b with _|b
  · have hr : r^2=1-t^2 := by
      change pathRadius (C.w p.start p.clock p.row).d^2=_
      rw [hRow,show some (some (i,none))=VisitCoefficientSourceAddresses.root C i from rfl,
        (VisitCoefficientSourceAddresses.root_at C p.start p.clock i 0 0).1]
      exact hRootRadius
    exact hRoot t ht (by simpa only [Material,hRow] using hMat) hr
  obtain ⟨a,b⟩ := b
  let w := V0808GainAllChartBook.node C i a
  rcases b with _|b
  · by_cases hZero : a.1.val=0
    · have hl : List.ofFn a.2=[] :=
        List.length_eq_zero_iff.mp (List.length_ofFn.trans hZero)
      have hR : r^2=1-t^2 := by
        change pathRadius (C.w p.start p.clock p.row).d^2=_
        rw [hRow,show some (some (i,some (a,none)))=VisitCoefficientSourceAddresses.prefixAddr C i a from rfl,
          (VisitCoefficientSourceAddresses.prefix_at C p.start p.clock i a 0 0).1,hl]
        simpa only [radius,List.length_nil,pow_zero,mul_one] using hRootRadius
      exact hRoot t ht (by simpa only [Material,hRow,ite_eq_left hZero] using hMat) hR
    · have hm : V0808GainLiteralEnteringBook.EnteringMaterial C (height C) w E c := by
        simpa only [Material,hRow,ite_eq_right hZero] using hMat
      obtain ⟨u,l,hl,R,P,_,_,hPoint⟩ :=
        V0808GainBookPhysicalPairedEnteringMaterial.actual C (height C) hh w
          p.start.property p.clock Λ ζ E c hm
      let i₀ := root C w
      let a₀ := branch C (height C) w
      let cl := withCurrent C l (fun _ _=>(boxNode (outIndex u)).1)
      have hτ : τ C i₀.val∈Icc (0:ℝ) (1/2) := by
        have h := ColdStartV13.QuadratureError.node_mem_unitInterval ((2^C.p)^2) i₀.val
        exact ⟨by unfold τ;linarith [h.1],by unfold τ;linarith [h.2]⟩
      have hR : r=pathRadius (C.w p.start p.clock (VisitCoefficientSourceAddresses.prefixAddr C i₀ a₀)).d := by
        dsimp only [r];rw [hRow];rfl
      rw [hR]
      obtain ⟨hK,hKP,hLaw⟩ := hk v hv
      exact hTrue cl hτ (hPoint hs hv (k v) hK hKP hLaw)
  rcases b with _|node
  · have hm : V0808GainLiteralLocalBookAddress.LocalMaterial C (height C) w p.clock none E c := by
      simpa only [Material,hRow] using hMat
    obtain ⟨R,P,θ,_,_,hPoint⟩ :=
      V0808GainBookPhysicalPairedOutputMaterial.actual C (height C) hh w
        p.start.property p.clock Λ ζ E c hm
    let i₀ := root C w
    let a₀ := branch C (height C) w
    let cl := withCurrent C (List.ofFn a₀.2) (fun _ _=>p.clock i₀ a₀)
    have hτ : τ C i₀.val∈Icc (0:ℝ) (1/2) := by
      have h := ColdStartV13.QuadratureError.node_mem_unitInterval ((2^C.p)^2) i₀.val
      exact ⟨by unfold τ;linarith [h.1],by unfold τ;linarith [h.2]⟩
    have hR : r=pathRadius (C.w p.start p.clock (VisitCoefficientSourceAddresses.output C i₀ a₀)).d := by
      dsimp only [r];rw [hRow];rfl
    rw [hR]
    obtain ⟨hK,hKP,hLaw⟩ := hk v hv
    exact hTrue cl hτ (hPoint hs hv (k v) hK hKP hLaw)
  have hm : V0808GainLiteralLocalBookAddress.LocalMaterial C (height C) w p.clock (some node) E c := by
    simpa only [Material,hRow] using hMat
  obtain ⟨R,P,θ,_,hθ,hPoint⟩ :=
    V0808GainBookPhysicalPairedSignedMaterial.actual C (height C) hh w
      p.start.property p.clock node Λ ζ E c hm
  let i₀ := root C w
  let a₀ := branch C (height C) w
  let cl := choice C (List.ofFn a₀.2)
  have hτ : τ C i₀.val∈Icc (0:ℝ) (1/2) := by
    have h := ColdStartV13.QuadratureError.node_mem_unitInterval ((2^C.p)^2) i₀.val
    exact ⟨by unfold τ;linarith [h.1],by unfold τ;linarith [h.2]⟩
  have hR : r=pathRadius (C.w p.start p.clock (VisitCoefficientSourceAddresses.grid C i₀ a₀ node)).d := by
    dsimp only [r];rw [hRow];rfl
  rw [hR]
  obtain ⟨hK,hKP,hLaw⟩ := hk v hv
  have hPrice := (hGrid C ((le_max_right _ _).trans hA) step p.start p.start.property p.clock Λ ν hKL
    Ip ζ i₀ a₀ (some node) (p.clock i₀ a₀) θ hθ).2 s hs v hv hvTop
  exact (hPoint hs hv (k v) hK hKP hLaw).trans
    ((mul_le_mul' le_rfl (add_le_add (hTerminal cl hτ) hPrice)).trans (upper_of_grid C K))

end
end ColdStartV13.V0808GainChronologicalJointTerminal
#assert_standard_axioms ColdStartV13.V0808GainChronologicalJointTerminal.actual
