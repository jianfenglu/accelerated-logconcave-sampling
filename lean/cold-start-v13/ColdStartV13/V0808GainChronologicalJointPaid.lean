import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalTrueJointPaid
import ColdStartV13.V0808GainBookPhysicalPairedSignedNativeOmegaAv
import ColdStartV13.V0808GainChronologicalReceiver
import ColdStartV13.V0808GainAllChartBook

/-! Select the true/signed Book charge for all original chronological
rows. The bill covers the physical position-defect and scaled array
lag together on both original length laws; no blanket new tariff. -/
namespace ColdStartV13.V0808GainChronologicalJointPaid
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
open V0808GainChronologicalTrueJointPaid (profile rootPaid enteringPaid outputPaid)
open V0808GainBookPhysicalPairedSignedNativeOmegaAv (Ωcharge Avcharge)
open V0808GainStockScoreChronological (Admissible)
open V0808GainAvTail (bill)
open VisitLengthEnds (cutoffConstant)
open VisitLengthDensity (law)
open ClockSurvivalTablePrice (survivalMeasure)
open OuterTableColumns (bracketMeasure)
open ComparisonTableTree (radius rootRadius rootRadius_bounds)
open scoped ENNReal ContDiff
noncomputable section
set_option maxHeartbeats 1300000
variable {d : ℕ}
local notation "X" => Space d

def trueΩ (C : Data d) := qPrice C*VisitTerminalAllMarkOmega.charge C.q
def trueAv (C : Data d) := ENNReal.ofReal (cutoffConstant C.L)*trueΩ C+V0808GainTailNumerics.coeff C
def Ωcoeff (C : Data d) := trueΩ C+Ωcharge C
def Avcoeff (C : Data d) := trueAv C+Avcharge C

/-- The actual selected non-star chronological chart admits both high
square payments at unchanged polynomial/dyadic constants. The retained
reduction is supplied separately from the row address so the theorem
also holds at each exact uniform-gain interpolation. -/
theorem actual : ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A →
    ∀ (p : Path C),p.row≠some none → ∀ (step : ℕ)
      (Λ : Measure ((Space d)×(Space d))) [IsProbabilityMeasure Λ]
      (ν : Measure (Space d)) [IsProbabilityMeasure ν],
      klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    ∀ (Ip : ℝ≥0∞) (ζ : Reduction C.p C.H)
      (E : State d (M C.p (C.H-1))≃State d (M C.p (C.H-1))) (c : Fin (M C.p (C.H-1))→ℝ),
      ContDiff ℝ 3 E → ContDiff ℝ 3 E.symm → Material C p.start p.clock p.row E c →
    ∀ (k : ℝ→Joint (Space d)→ℝ),Admissible Λ k →
    let r := pathRadius (C.w p.start p.clock p.row).d
    let U := fun s=>∫⁻q,profile C (height C) Λ ζ E (lift c).adjoint (r^2) k s (max 10 q)
      ∂bracketMeasure C.L
    (∫⁻s,U s ∂survivalMeasure d step)≤Ωcoeff C*ENNReal.ofReal C.a*bill C step Λ ν Ip ∧
    (∫⁻s,U s ∂law d step)≤Avcoeff C*ENNReal.ofReal C.a*bill C step Λ ν Ip := by
  obtain ⟨A₀,hRoot⟩ := rootPaid
  obtain ⟨A₁,hEntering⟩ := enteringPaid
  obtain ⟨A₂,hOutput⟩ := outputPaid
  obtain ⟨A₃,hSigned⟩ := V0808GainBookPhysicalPairedSignedNativeOmegaAv.actual
  let B := max (max A₀ A₁) (max A₂ A₃)
  refine ⟨B,?_⟩
  intro d C hA p hStar step Λ _ ν _ hKL Ip ζ E c hE hI hMat k hk r U
  have hA₀ : A₀≤C.A := ((le_max_left A₀ A₁).trans (le_max_left _ _)).trans hA
  have hA₁ : A₁≤C.A := ((le_max_right A₀ A₁).trans (le_max_left _ _)).trans hA
  have hA₂ : A₂≤C.A := ((le_max_left A₂ A₃).trans (le_max_right _ _)).trans hA
  have hA₃ : A₃≤C.A := ((le_max_right A₂ A₃).trans (le_max_right _ _)).trans hA
  let T := bill C step Λ ν Ip
  have hTrue (V : ℝ→ℝ≥0∞)
      (hΩ : (∫⁻s,V s ∂survivalMeasure d step)≤trueΩ C*ENNReal.ofReal C.a*T)
      (hAv : (∫⁻s,V s ∂law d step)≤trueAv C*ENNReal.ofReal C.a*T) :
      (∫⁻s,V s ∂survivalMeasure d step)≤Ωcoeff C*ENNReal.ofReal C.a*T ∧
      (∫⁻s,V s ∂law d step)≤Avcoeff C*ENNReal.ofReal C.a*T :=
    ⟨hΩ.trans (mul_le_mul' (mul_le_mul' (self_le_add_right _ _) le_rfl) le_rfl),
      hAv.trans (mul_le_mul' (mul_le_mul' (self_le_add_right _ _) le_rfl) le_rfl)⟩
  have hRootPay (t : ℝ) (ht : t∈Icc 0 (1/2))
      (hRootChart : V0808GainLiteralRootBook.RootMaterial C E c t) (hR : r^2=1-t^2) :
      (∫⁻s,U s ∂survivalMeasure d step)≤Ωcoeff C*ENNReal.ofReal C.a*T ∧
      (∫⁻s,U s ∂law d step)≤Avcoeff C*ENNReal.ofReal C.a*T := by
    have hu : U=fun s=>∫⁻q,profile C (height C) Λ ζ E (lift c).adjoint (1-t^2) k s (max 10 q)
      ∂bracketMeasure C.L := by dsimp only [U];rw [hR]
    rw [hu]
    obtain ⟨hΩ,hAv⟩ := hRoot C hA₀ step t ht p.clock Λ ν hKL Ip ζ E c hE hI hRootChart k hk
    exact hTrue _ hΩ hAv
  rcases hRow : p.row with _|j
  · have hr : r^2=1-(p.start:ℝ)^2 := by
      change pathRadius (C.w p.start p.clock p.row).d^2=_
      rw [hRow]
      change (Real.sqrt (1-∑_i : Fin 1,(p.start:ℝ)^2))^2=_
      rw [Fintype.sum_unique,Real.sq_sqrt (by nlinarith [p.start.property.1,p.start.property.2])]
    exact hRootPay p.start p.start.property (by simpa only [Material,hRow] using hMat) hr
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
    exact hRootPay t ht (by simpa only [Material,hRow] using hMat) hr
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
      exact hRootPay t ht (by simpa only [Material,hRow,ite_eq_left hZero] using hMat) hR
    · have hm : V0808GainLiteralEnteringBook.EnteringMaterial C (height C) w E c := by
        simpa only [Material,hRow,ite_eq_right hZero] using hMat
      obtain ⟨hΩ,hAv⟩ := hEntering C hA₁ step p.start.property p.clock Λ ν hKL Ip ζ w E c hm k hk
      have hu : U=fun s=>∫⁻q,profile C (height C) Λ ζ E (lift c).adjoint
        ((pathRadius (C.w p.start p.clock
          (VisitCoefficientSourceAddresses.prefixAddr C (VisitStackAuxiliaryCoefficientNodeAddress.root C w)
            (VisitStackAuxiliaryCoefficientNodeAddress.branch C (height C) w))).d)^2) k s (max 10 q)
          ∂bracketMeasure C.L := by dsimp only [U,r];rw [hRow];rfl
      rw [hu]
      exact hTrue _ hΩ hAv
  rcases b with _|node
  · have hm : V0808GainLiteralLocalBookAddress.LocalMaterial C (height C) w p.clock none E c := by
      simpa only [Material,hRow] using hMat
    obtain ⟨hΩ,hAv⟩ := hOutput C hA₂ step p.start.property p.clock Λ ν hKL Ip ζ w E c hm k hk
    have hu : U=fun s=>∫⁻q,profile C (height C) Λ ζ E (lift c).adjoint
      ((pathRadius (C.w p.start p.clock
        (VisitCoefficientSourceAddresses.output C (VisitStackAuxiliaryCoefficientNodeAddress.root C w)
          (VisitStackAuxiliaryCoefficientNodeAddress.branch C (height C) w))).d)^2) k s (max 10 q)
        ∂bracketMeasure C.L := by dsimp only [U,r];rw [hRow];rfl
    rw [hu]
    exact hTrue _ hΩ hAv
  have hm : V0808GainLiteralLocalBookAddress.LocalMaterial C (height C) w p.clock (some node) E c := by
    simpa only [Material,hRow] using hMat
  obtain ⟨R,P,_,hV⟩ := hSigned C hA₃ step p.start.property p.clock Λ ν hKL Ip ζ w node E c hm
  obtain ⟨hΩ,hAv⟩ := hV k hk
  have hu : U=fun s=>∫⁻q,profile C (height C) Λ ζ E (lift c).adjoint
    ((pathRadius (C.w p.start p.clock
      (VisitCoefficientSourceAddresses.grid C (VisitStackAuxiliaryCoefficientNodeAddress.root C w)
        (VisitStackAuxiliaryCoefficientNodeAddress.branch C (height C) w) node)).d)^2) k s (max 10 q)
      ∂bracketMeasure C.L := by dsimp only [U,r];rw [hRow];rfl
  rw [hu]
  exact ⟨hΩ.trans (mul_le_mul' (mul_le_mul' (self_le_add_left _ _) le_rfl) le_rfl),
    hAv.trans (mul_le_mul' (mul_le_mul' (self_le_add_left _ _) le_rfl) le_rfl)⟩

#assert_standard_axioms ColdStartV13.V0808GainChronologicalJointPaid.actual
end
end ColdStartV13.V0808GainChronologicalJointPaid
