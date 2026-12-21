import ColdStartV13.FreshCubeResidual
import ColdStartV13.VisitAuxiliaryBanachFit
import ColdStartV13.InitialClockResidual

/-! Source off-ray output rows: direct residual is exactly the two
surviving read errors. Other rows enter only through the signed
feedback, with an explicit extra Lipschitz factor before the output.
The underlying Banach space may be the actual same-tape L² space. -/
namespace ColdStartV13.VisitMidpointReturn

open MeasureTheory Set
open ColdStartV13.Quadrature ColdStartV13.QuadratureTail ColdStartV13.QuadratureTensor
open ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitClockCancellation ColdStartV13.FreshCubeResidual
open ColdStartV13.FreshReadoutAlgebra ColdStartV13.FreshReadoutLoss
open ColdStartV13.VisitAuxiliaryBanachFit ColdStartV13.VisitAuxiliaryFitRMS
open ColdStartV13.VisitCoupledRMS ColdStartV13.VisitRMS ColdStartV13.VisitArrayConditioning
open ColdStartV13.ImplicitRowMap ColdStartV13.InitialClockResidual
open scoped NNReal ENNReal BigOperators

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable {p : ℕ}

def d0Gap (p : ℕ) (R : ℝ) (F : ℝ→ℝ→ℝ→V) : V :=
  (∫ s in (0:ℝ)..1, VisitCoefficients.gradeWeight p R s • Qcube p F 0 s (1/2)) -
  (∫ s in (0:ℝ)..1, VisitCoefficients.gradeWeight p R s • F 0 s (1/2))

def midpointGap (p : ℕ) (R : ℝ) (F Fz : ℝ→ℝ→ℝ→V) (u : ℝ) : V :=
  (∫ x in (0:ℝ)..u, ∫ s in (0:ℝ)..1,
    VisitCoefficients.gradeWeight p R s • QcubeZ p F x s (1/2)) -
  (∫ x in (0:ℝ)..u, ∫ s in (0:ℝ)..1, VisitCoefficients.gradeWeight p R s • Fz x s (1/2))

/-- Exact signed error at a literal copied output. No off-output mixed
derivative is used for this read identity. -/
theorem midpoint_output_residual (hp : 1≤p) (r δ R L : ℝ) (x W G : V)
    (F Fz : ℝ→ℝ→ℝ→V) (Ystar : Cube p→V) (f : Cube p→V→V)
    (hNodal : ∀ j, f j (Ystar j)=nodal p F j) (i : Clock p) :
    let u := node ((2^p)^2) i
    let j := outIndex i
    Ystar j = centerFromPrim r (VisitShift.endpoint R) 0 δ (R^2/L) x W G
      (primitives p R F Fz u 1 (1/2)) →
    rowRight p r R L x W G j -
      ImplicitRowMap.residual (VisitCoefficients.coefficient p r δ R L) f Ystar j =
      (r*VisitShift.endpoint R) • (-(r • d0Gap p R F)-(δ/(R^2/L)) • midpointGap p R F Fz u) := by
  intro u j hY
  obtain ⟨ht,hθ⟩ := out_coords hp i R L
  have hv : node (2^p) j.2.1=1 := last_node p
  have hz : node (2^p) j.2.2=1/2 := mid_node hp
  have ht' : tAt p R j=VisitShift.endpoint R := ht
  have hθ' : θAt p R L j=0 := hθ
  change rowRight p r R L x W G j-(Ystar j-∑ k,
    VisitCoefficients.coefficient p r δ R L j k • f k (Ystar k)) = _
  simp_rw [hNodal]
  rw [show rowRight p r R L x W G j-(Ystar j-∑ k,
    VisitCoefficients.coefficient p r δ R L j k • nodal p F k) =
      rowRight p r R L x W G j+(∑ k,
        VisitCoefficients.coefficient p r δ R L j k • nodal p F k)-Ystar j by abel,
    source_fitted_row, hY, hv, hz, ht', hθ']
  change centerFromPrim r (VisitShift.endpoint R) 0 δ (R^2/L) x W G
    (primitives p R (Qcube p F) (QcubeZ p F) u 1 (1/2)) -
      centerFromPrim r (VisitShift.endpoint R) 0 δ (R^2/L) x W G
        (primitives p R F Fz u 1 (1/2)) = _
  simp only [centerFromPrim,localRead,primitives,mul_zero,zero_smul,
    d0Gap,midpointGap,smul_add,smul_sub,smul_neg]
  abel

/-- Direct midpoint read fit plus the separately charged influence of
the complete cube's other rows. Output error does not see an L² norm
of a stochastic supremum; in the application V is itself an L² space. -/
theorem midpoint_output_force_bound (hp : 1≤p) (r δ R L : ℝ) (x W G : V)
    (F Fz : ℝ→ℝ→ℝ→V) (Ystar : Cube p→V) (f : Cube p→V→V) {a M : NNReal}
    (hf : ∀ j, LipschitzWith a (f j))
    (hrow : ∀ i, ∑ j, |VisitCoefficients.coefficient p r δ R L i j|≤(M:ℝ))
    (hc : a*M<1)
    (hNodal : ∀ j, f j (Ystar j)=nodal p F j)
    (hIdeal : ∀ i : Clock p, Ystar (outIndex i) =
      centerFromPrim r (VisitShift.endpoint R) 0 δ (R^2/L) x W G
        (primitives p R F Fz (node ((2^p)^2) i) 1 (1/2)))
    {D₀ Dmid Dall : ℝ} (hD₀ : ‖d0Gap p R F‖≤D₀)
    (hMid : ∀ i : Clock p, ‖midpointGap p R F Fz (node ((2^p)^2) i)‖≤Dmid) :
    let T := VisitCoefficients.coefficient p r δ R L
    let rhs := rowRight p r R L x W G
    let Y := solve T f hf hrow hc rhs
    let c := (a:ℝ)*(M:ℝ)
    ‖rhs-ImplicitRowMap.residual T f Ystar‖≤Dall →
    ∀ i : Clock p, ‖f (outIndex i) (Y (outIndex i))-F (node ((2^p)^2) i) 1 (1/2)‖ ≤
      (a:ℝ)*(|r*VisitShift.endpoint R| *(|r| *D₀+|δ/(R^2/L)| *Dmid)+c*(Dall/(1-c))) := by
  intro T rhs Y c hAll i
  have hcn : c<1 := by exact_mod_cast hc
  have hc0 : 0≤c := by unfold c; positivity
  have hdist : ‖Y-Ystar‖ ≤ Dall/(1-c) :=
    (row_residual_bound T f hf hrow hc rhs Ystar).trans (div_le_div_of_nonneg_right hAll (by linarith))
  have hfb := (feedback_lipschitz T f hf hrow).norm_sub_le Y Ystar
  have hfb' : ‖feedback T f Y-feedback T f Ystar‖ ≤ c*(Dall/(1-c)) := by
    refine hfb.trans ?_
    rw [NNReal.coe_mul]
    exact mul_le_mul_of_nonneg_left hdist hc0
  let j := outIndex i
  have hDirect : ‖(rhs-ImplicitRowMap.residual T f Ystar) j‖ ≤
      |r*VisitShift.endpoint R| *(|r| *D₀+|δ/(R^2/L)| *Dmid) := by
    change ‖rhs j-ImplicitRowMap.residual T f Ystar j‖ ≤ _
    rw [midpoint_output_residual hp r δ R L x W G F Fz Ystar f hNodal i (hIdeal i),
      norm_smul,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_left hD₀ (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hMid i) (abs_nonneg _))
  have hDiff : Y-Ystar = (rhs-ImplicitRowMap.residual T f Ystar)+(feedback T f Y-feedback T f Ystar) := by
    have hY : Y=rhs+feedback T f Y := solve_eq T f hf hrow hc rhs
    calc
      _ = (rhs+feedback T f Y)-Ystar := congrArg (fun v => v-Ystar) hY
      _ = _ := by unfold ImplicitRowMap.residual; abel
  have hSample : f j (Ystar j)=F (node ((2^p)^2) i) 1 (1/2) := by
    rw [hNodal]
    change F (node ((2^p)^2) i) (node (2^p) (2^p)) (node (2^p) (2^p/2)) = _
    rw [last_node,mid_node hp]
  rw [← hSample]
  refine ((hf j).norm_sub_le (Y j) (Ystar j)).trans (mul_le_mul_of_nonneg_left ?_ a.coe_nonneg)
  change ‖(Y-Ystar) j‖≤_
  rw [hDiff]
  apply (norm_add_le _ _).trans
  exact add_le_add hDirect ((norm_le_pi_norm _ j).trans hfb')

section ActualReturn

variable {Ω : Type*} [MeasurableSpace Ω] {p d k : ℕ} {q L : ℝ}

local instance atLeastOneTwo : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
local notation "TapeL²" => VisitAuxiliaryBanachFit.Field

/-- A true skew-clock profile on the same tape, before certification of
its fitted output columns. The grade is fixed to this actual auxiliary
controller configuration; no additional clock or tape is introduced. -/
structure ReturnData (μ : Measure Ω) (D : Auxiliary (Ω:=Ω) p d q L k) (s : ℕ) where
  r : ℝ
  radius : ∀ ω, (D.cfg ω).row.radius=r
  Gstar : ℝ→TapeL² μ d
  Qzero : TapeL² μ d
  trueForce : ℝ→ℝ→ℝ→TapeL² μ d
  trueSlope : ℝ→ℝ→ℝ→TapeL² μ d
  B : ℝ
  Bpos : 0≤B
  startGain : ⇑(Gstar 0) =ᵐ[μ] fun z => WithLp.toLp 2 (readGain (D.noise z) (D.cfg z))
  endGain : ⇑(Gstar 1) =ᵐ[μ] fun z => WithLp.toLp 2 (D.exactGain z)
  zeroForce : ⇑Qzero =ᵐ[μ] fun z => WithLp.toLp 2 (D.Q z)
  certificate : SliceCertificate s (fun u => trueForce u 1 (1/2)) B
  deriv : ∀ u∈Icc (0:ℝ) 1, HasDerivAt Gstar (D.δ • (Qzero-trueForce u 1 (1/2))) u

/-- Actual off-ray auxiliary-return RMS from the two surviving direct
output primitive errors and an explicit all-row feedback allowance.
The only additional quadrature is the checked one-dimensional
time/clock certificate. No pathwise supremum or independence of the
actual-versus-comparison returns is required. -/
theorem source_return_rms_from_midpoint_prefix {μ : Measure Ω}
    {D : Auxiliary (Ω:=Ω) p d q L k} {m s : ℕ} (C : ReturnData μ D s)
    (hp : 1≤p) (hm : m≤(2^p)^2+1) (hFreq : 2*(s+4)≤m) (hδ : 0<D.δ) (ε : ℝ)
    (x W : TapeL² μ d) (Ystar : Cube p→TapeL² μ d)
    (f : Cube p→TapeL² μ d→TapeL² μ d) {a M : NNReal}
    (hf : ∀ j, LipschitzWith a (f j))
    (hChild : ∀ i, MemLp (childError D i) 2 μ)
    {D₀ Dmid Dall : ℝ} :
    let δ := D.δ
    let r := C.r
    let R := VisitScales.R q (r*δ)
    let T := VisitCoefficients.coefficient p r δ R L
    let G := C.Gstar 0
    let rhs := rowRight p r R L x W G
    let c := (a:ℝ)*(M:ℝ)
    ∀ (hrow : ∀ i, ∑ j, |T i j|≤(M:ℝ)) (hc : a*M<1),
    let Y := solve T f hf hrow hc rhs
    let table := fun j => f j (Y j)
    (∀ i : Clock p, table (startIndex i)=C.Qzero) →
    (∀ i : Clock p, ⇑(table (outIndex i)) =ᵐ[μ] fun z => WithLp.toLp 2 (D.childForce z i)) →
    (∀ j, f j (Ystar j)=nodal p C.trueForce j) →
    (∀ i : Clock p, Ystar (outIndex i)=
      centerFromPrim r (VisitShift.endpoint R) 0 δ (R^2/L) x W G
        (primitives p R C.trueForce C.trueSlope (node ((2^p)^2) i) 1 (1/2))) →
    ‖d0Gap p R C.trueForce‖≤D₀ →
    (∀ i : Clock p, ‖midpointGap p R C.trueForce C.trueSlope (node ((2^p)^2) i)‖≤Dmid) →
    ‖rhs-ImplicitRowMap.residual T f Ystar‖≤Dall →
    (a:ℝ)*(|r*VisitShift.endpoint R| * (|r| * D₀+|δ/(R^2/L)| * Dmid)+c*(Dall/(1-c)))+
      fitCoeff p m s*C.B≤ε^8 →
    MemLp (returnError D) 2 μ ∧
      rms μ (returnError D) ≤ (∑ i : Clock p, outputWeight p i*rms μ (childError D i))+ε^8 := by
  intro δ r R T G rhs c hrow hc Y table hStart hEnd hNodal hIdeal hD₀ hMid hAll hBudget
  let K := (a:ℝ)*(|r*VisitShift.endpoint R| * (|r| * D₀+|δ/(R^2/L)| * Dmid)+c*(Dall/(1-c)))
  have hOut := midpoint_output_force_bound hp r δ R L x W G C.trueForce C.trueSlope Ystar f
    hf hrow hc hNodal hIdeal hD₀ hMid hAll
  let F : LpSlice μ D s :=
    { Gstar := C.Gstar
      Qzero := C.Qzero
      table := table
      f := fun u => C.trueForce u 1 (1/2)
      B := C.B
      Dout := K
      Bpos := C.Bpos
      startGain := C.startGain
      endGain := C.endGain
      zeroForce := C.zeroForce
      startRow := hStart
      outputRow := hEnd
      certificate := C.certificate
      deriv := C.deriv
      outputError := hOut }
  exact source_return_rms_banach_fit F hp hm hFreq hδ ε hChild hBudget

end ActualReturn

end
end ColdStartV13.VisitMidpointReturn

#print axioms ColdStartV13.VisitMidpointReturn.midpoint_output_residual
#print axioms ColdStartV13.VisitMidpointReturn.midpoint_output_force_bound
#print axioms ColdStartV13.VisitMidpointReturn.source_return_rms_from_midpoint_prefix
