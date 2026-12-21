
import ColdStartV13.VisitCoefficientRawRatePieces
namespace ColdStartV13.VisitCoefficientExactRatePrice
open Set Finset MeasureTheory Real
open ColdStartV13.QuadratureTensor ColdStartV13.QuadratureTail ColdStartV13.Quadrature
open ColdStartV13.VisitCoefficients ColdStartV13.VisitGrid ColdStartV13.VisitRMS
open ColdStartV13.VisitCoefficientRawRatePieces
noncomputable section
variable {Ω E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def reference (p:ℕ) (q L r u:ℝ) (F:ℝ→ℝ→ℝ→Ω→E) (DU DZ:ℝ→Ω→E) (b term:Bool) (z:Ω):E:=
  if b then (1/2:ℝ) • (F u 0 (1/2) z-F u 1 (1/2) z)
  else (if term then 0 else r • stripe p q DU z)-gamma q L • stripe p q DZ z

def cap (q L r BV BS BU:ℝ) (b term:Bool):ℝ:=
  if b then BV else (if term then 0 else r*L*BU)+gamma q L*L*BS

theorem exact_error (p:ℕ) (hp:1≤p) (q L r u:ℝ) (F:ℝ→ℝ→ℝ→Ω→E) (DU DZ:ℝ→Ω→E) (b term:Bool):
    native p q L r u F b term-reference p q L r u F DU DZ b term=
      if b then (1/2:ℝ) • ((Qval p F u 0 (1/2)-F u 0 (1/2))-(Qval p F u 1 (1/2)-F u 1 (1/2)))
      else (if term then 0 else r • (stripe p q (Qclock p F u)-stripe p q DU))-
        gamma q L • (stripe p q (Qtilt p F u)-stripe p q DZ):=by
  funext z
  change native p q L r u F b term z-reference p q L r u F DU DZ b term z=_
  rw [expand p hp]
  cases b <;> cases term <;>
    simp only [Bool.false_eq_true,ite_true,ite_false,reference,Pi.smul_apply,Pi.sub_apply,Pi.zero_apply,smul_sub] <;> abel

variable [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem price (μ:Measure Ω) [SFinite μ] (p:ℕ) (hp:1≤p) (q L r u BV BS BU:ℝ)
    (F:ℝ→ℝ→ℝ→Ω→E) (DU DZ:ℝ→Ω→E) (b term:Bool)
    (hL:0≤L) (hr:0≤r) (hγ:0≤gamma q L) (hBS:0≤BS) (hBU:0≤BU)
    (hα:((2^p:ℕ):ℝ)*alpha p (q^2)≤L)
    (hV:∀v∈unit,MemLp (Qval p F u v (1/2)-F u v (1/2)) 2 μ ∧ rms μ (Qval p F u v (1/2)-F u v (1/2))≤BV)
    (hS:∀v∈unit,MemLp (Qtilt p F u v-DZ v) 2 μ ∧ rms μ (Qtilt p F u v-DZ v)≤BS)
    (hU:∀v∈unit,MemLp (Qclock p F u v-DU v) 2 μ ∧ rms μ (Qclock p F u v-DU v)≤BU)
    (hmS:∀v∈unit,Measurable (Qtilt p F u v-DZ v)) (hmU:∀v∈unit,Measurable (Qclock p F u v-DU v))
    (hcS:∀z,ContinuousOn (fun v=>DZ v z) unit) (hcU:∀z,ContinuousOn (fun v=>DU v z) unit):
    MemLp (native p q L r u F b term-reference p q L r u F DU DZ b term) 2 μ ∧
      rms μ (native p q L r u F b term-reference p q L r u F DU DZ b term)≤cap q L r BV BS BU b term := by
  rw [exact_error p hp]
  have h0:(0:ℝ)∈unit:=by norm_num [unit]
  have h1:(1:ℝ)∈unit:=by norm_num [unit]
  exact VisitCoefficientDerivativeBudget.combine μ r (gamma q L) L BV BS BU hr hγ _ _ _ _
    (weighted_clock μ p q L u BU F DU hL hBU hα hU hmU hcU)
    (weighted_tilt μ p q L u BS F DZ hL hBS hα hS hmS hcS) (hV 0 h0) (hV 1 h1) b term
end
end ColdStartV13.VisitCoefficientExactRatePrice
#print axioms ColdStartV13.VisitCoefficientExactRatePrice.exact_error
#print axioms ColdStartV13.VisitCoefficientExactRatePrice.price

