import ColdStartV13.VisitCoefficientActualInitialOrigin
import ColdStartV13.VisitCoefficientActualLocalOrigin
import ColdStartV13.VisitTerminalRoughLagCard
import ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress

namespace ColdStartV13.VisitTerminalAllMarkOmega
open Set Finset MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledHstarPrice.Data (pricePolynomial)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.VisitController (firstRoot firstRoot_interior rootIndices)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitCoefficientInitialOmega (scoreEnergy deltaEnergy)
open ColdStartV13.VisitCoefficientLocalEndpoint (energy)
open ColdStartV13.VisitCoefficientLocalBarePoint (Field)
open ColdStartV13.VisitCoefficientOmegaResidual (avg)
open ColdStartV13.VisitCoefficientOmegaPrice (bill)
open ColdStartV13.VisitCoefficientPhysicalDyadic (base)
open ColdStartV13.VisitLengthDensity (hi)
open scoped ENNReal ProbabilityTheory
noncomputable section
set_option maxHeartbeats 850000

/-- The common original table bill divided only by its fixed q-factor. -/
def budget {d : ℕ} (C : Data d) (step : ℕ) (Λ : Measure (Space d×Space d))
    [IsProbabilityMeasure Λ] (ν : Measure (Space d)) (Ipos : ℝ≥0∞) :=
  C.maximum step Λ+Ipos+ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*Data.excess Λ ν+
    ENNReal.ofReal (Precision.ε₀ C.A C.k)^2

def initialPolynomial (q : ℝ) :=
  3*(6*(2+1792*(q⁻¹)^5)^2+
    16*(12*VisitScheduledInverseScore.priceC q)^2*(120*(q⁻¹)^3))

def localPolynomial (q : ℝ) :=
  3*((10000*(q⁻¹)^8)^2+
    5*(4*(12*VisitScheduledInverseScore.priceC q)^2*(120*(q⁻¹)^3)+
      4*(VisitSkewMarkPolynomial.P q)^2*(120*(q⁻¹)^3)))

/-- An explicit universal q-polynomial, independent of d, s, p or the
selected coefficients. It includes the actual tree cardinal charge. -/
def charge (q : ℝ) : ℝ≥0∞ :=
  2*(1+ENNReal.ofReal (initialPolynomial q)*pricePolynomial q⁻¹)+
    ENNReal.ofReal ((q⁻¹)^2)*(3*(1+4*ENNReal.ofReal (localPolynomial q)*pricePolynomial q⁻¹))

/-- The exact finite bank of original root and all visited local
coefficient-one marks, integrated against the original Ω law. This is the
source bill, before replacing each mark integral by its same-chart form. -/
theorem actual :
    ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d), Amin≤C.A →
    ∀ (step : ℕ) {t : ℝ}, t∈Icc (0:ℝ) (1/2) →
      ∀ (u : C.ClockChoice) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
        (ν : Measure (Space d)) [IsProbabilityMeasure ν]
        (_hKL : klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤)
        (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H),
      let h:=C.H-1
      let H : C.H=h+1 := by
        have hK:=C.k16
        dsimp [h,Data.H]
        omega
      ∀ flag : N C.p h→Bool,
      let loc := fun w f=>avg C step Λ (energy C u (root C w) (branch C H w) (flag w) f Λ ζ 1)
      avg C step Λ (scoreEnergy C t Λ ζ)+avg C step Λ (deltaEnergy C t Λ ζ)+
        (∑ w, (loc w .lag+loc w .vel+loc w .residual)) ≤
        charge C.q*ENNReal.ofReal C.a*budget C step Λ ν Ipos := by
  obtain ⟨AI,init⟩:=VisitCoefficientActualInitialOrigin.manuscript
  obtain ⟨AL,localMark⟩:=VisitCoefficientActualLocalOrigin.manuscript
  refine ⟨max AI AL,?_⟩
  intro d C hA step t ht u Λ _ ν _ hKL Ipos ζ h H flag loc
  let i : Root C.p := ⟨firstRoot C.p,by
    unfold rootIndices
    exact List.mem_filter.mpr ⟨by simp,decide_eq_true (firstRoot_interior C.p1)⟩⟩
  let a : Prefix C.p C.H := ⟨⟨0,by
    have hK:=C.k16
    unfold Data.H
    omega⟩,Fin.elim0⟩
  let T:=budget C step Λ ν Ipos
  let S:=ENNReal.ofReal C.a
  let X:=ENNReal.ofReal (Precision.ξ C.A C.k C.κ)
  let P:=pricePolynomial C.q⁻¹
  let J:=ENNReal.ofReal (initialPolynomial C.q)
  let L:=ENNReal.ofReal (localPolynomial C.q)
  have hε : ENNReal.ofReal ((base C)⁻¹^2)=ENNReal.ofReal (Precision.ε₀ C.A C.k)^2 := by
    rw [VisitCoefficientInitialFitOrigin.actual_epsilon,
      ENNReal.ofReal_pow (show 0≤(base C)⁻¹ from by unfold base; positivity)]
  have hT : C.maximum step Λ+Ipos+X*Data.excess Λ ν+ENNReal.ofReal ((base C)⁻¹^2)=T := by
    exact congrArg (fun z=>C.maximum step Λ+Ipos+X*Data.excess Λ ν+z) hε
  have hB : bill C step Λ ν Ipos=P*T := rfl
  have hiP : ENNReal.ofReal (VisitCoefficientInitialPricePolynomial.poly C*C.a)=J*S := by
    rw [←ENNReal.ofReal_mul (show 0 ≤ initialPolynomial C.q by
      exact VisitCoefficientInitialPricePolynomial.poly_nonneg C)]
    rfl
  have hlP : ENNReal.ofReal (VisitCoefficientLocalPolynomial.poly C*C.a)=L*S := by
    rw [←ENNReal.ofReal_mul (show 0≤localPolynomial C.q by
      unfold localPolynomial
      have hq : 0<C.q := C.frame.q_pos
      positivity)]
    rfl
  have hh : ENNReal.ofReal hi≤1 := by
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num [hi])
  have ini := init C ((le_max_left AI AL).trans hA) i a step ht u Λ ν hKL Ipos ζ
    (C.maximum step Λ) Ipos X (Data.excess Λ ν)
  dsimp only at ini
  rw [hT,hB,hiP] at ini
  have hi' (v : ℝ≥0∞) (hv : v≤S*T+J*S*(ENNReal.ofReal hi*(P*T))) :
      v≤(1+J*P)*(S*T) := by
    refine hv.trans ?_
    calc
      _≤S*T+J*S*(1*(P*T)) := add_le_add le_rfl
        (mul_le_mul_right (mul_le_mul_left hh _) _)
      _=_ := by ring
  have hl (w : N C.p h) (f : Field) : loc w f≤(1+4*L*P)*(S*T) := by
    have H' := localMark C ((le_max_right AI AL).trans hA) step ht u
      (root C w) (branch C H w) (flag w) f Λ ν hKL Ipos ζ
      (C.maximum step Λ) Ipos X (Data.excess Λ ν)
    rw [hT,hB,hlP] at H'
    exact H'.trans_eq (by ring)
  let Q:=ENNReal.ofReal ((C.q⁻¹)^2)
  have hc : (Fintype.card (N C.p h):ℝ)≤Fintype.card (Option (N C.p h)) := by
    exact_mod_cast Fintype.card_le_of_injective (Option.some : N C.p h→Option (N C.p h))
      (fun _ _ H₀=>Option.some.inj H₀)
  have hcard : (Fintype.card (N C.p h):ℝ≥0∞)≤Q := by
    rw [←ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (hc.trans (VisitTerminalRoughLagCard.actual C).2.1)
  let V:=(1+4*L*P)*(S*T)
  have hsum : (∑ w, (loc w .lag+loc w .vel+loc w .residual))≤Q*(3*V) := by
    calc
      _≤∑ _w : N C.p h,(V+V+V) := Finset.sum_le_sum (fun w _=>
        add_le_add (add_le_add (hl w .lag) (hl w .vel)) (hl w .residual))
      _=(Fintype.card (N C.p h):ℝ≥0∞)*(3*V) := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        ring
      _≤_ := mul_le_mul_left hcard _
  calc
    _≤(1+J*P)*(S*T)+(1+J*P)*(S*T)+Q*(3*V) :=
      add_le_add (add_le_add (hi' _ ini.1) (hi' _ ini.2)) hsum
    _=_ := by unfold V L J Q P T S charge; ring

end
end ColdStartV13.VisitTerminalAllMarkOmega
#print axioms ColdStartV13.VisitTerminalAllMarkOmega.actual
