import ColdStartV13.VisitGaussianOffTreeClockRenderer
import ColdStartV13.VisitCoefficientExactRatePrice

namespace ColdStartV13.VisitGaussianOffTreeExactRatePrice
open Set Finset MeasureTheory
open ColdStartV13.QuadratureTensor ColdStartV13.Quadrature ColdStartV13.VisitGrid
open ColdStartV13.VisitCoefficients ColdStartV13.VisitRMS
open ColdStartV13.VisitGaussianOffTreeClockRenderer ColdStartV13.VisitCoefficientRawRatePieces
noncomputable section
variable {Ω E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def band (p:ℕ) (R:ℝ) (X:ℝ→Ω→E) (z:Ω):E:=
  ∫v in (0:ℝ)..1,gradeWeight p R v • X v z

def sampleRate (p:ℕ) (r R L δ u:ℝ) (F:ℝ→ℝ→ℝ→Ω→E) (b term:Bool) (z:Ω):E:=
  ∑j:Cube p,rate p r R L δ u b term j •
    F (node ((2^p)^2) j.1) (node (2^p) j.2.1) (node (2^p) j.2.2) z

def idealRate (p:ℕ) (r R L δ u:ℝ) (F:ℝ→ℝ→ℝ→Ω→E) (DU DZ:ℝ→Ω→E) (b term:Bool) (z:Ω):E:=
  if b then δ • (F u 0 (1/2) z-F u 1 (1/2) z)
  else (if term then 0 else r • band p R DU z)-(δ/(R^2/L)) • band p R DZ z

def cap (r R L δ BV BS BU:ℝ) (b term:Bool):ℝ:=
  if b then δ*(BV+BV) else (if term then 0 else r*L*BU)+(δ/(R^2/L))*L*BS

theorem exact_error (p:ℕ) (hp:1≤p) (r R L δ u:ℝ) (F:ℝ→ℝ→ℝ→Ω→E)
    (DU DZ:ℝ→Ω→E) (b term:Bool):
    sampleRate p r R L δ u F b term-idealRate p r R L δ u F DU DZ b term=
      if b then δ • ((Qval p F u 0 (1/2)-F u 0 (1/2))-(Qval p F u 1 (1/2)-F u 1 (1/2)))
      else (if term then 0 else r • (band p R (Qclock p F u)-band p R DU))-
        (δ/(R^2/L)) • (band p R (Qtilt p F u)-band p R DZ):=by
  funext z
  have he:=four p hp (fun t v c=>F t v c z) r R L δ u b term
  change sampleRate p r R L δ u F b term z-idealRate p r R L δ u F DU DZ b term z=_
  rw [show sampleRate p r R L δ u F b term z=_
    from he]
  cases b <;> cases term <;>
    simp only [Bool.false_eq_true,ite_true,ite_false,idealRate,Qval,Qtilt,Qclock,band,
      Pi.smul_apply,Pi.sub_apply,Pi.zero_apply,smul_sub] <;> abel

variable [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem price (μ:Measure Ω) [SFinite μ] (p:ℕ) (hp:1≤p) (r R L δ u BV BS BU:ℝ)
    (F:ℝ→ℝ→ℝ→Ω→E) (DU DZ:ℝ→Ω→E) (b term:Bool)
    (hR:0≤R) (hL:0≤L) (hr:0≤r) (hδ:0≤δ) (hBS:0≤BS) (hBU:0≤BU)
    (hα:((2^p:ℕ):ℝ)*alpha p R≤L)
    (hV:∀v∈unit,MemLp (Qval p F u v (1/2)-F u v (1/2)) 2 μ ∧ rms μ (Qval p F u v (1/2)-F u v (1/2))≤BV)
    (hS:∀v∈unit,MemLp (Qtilt p F u v-DZ v) 2 μ ∧ rms μ (Qtilt p F u v-DZ v)≤BS)
    (hU:∀v∈unit,MemLp (Qclock p F u v-DU v) 2 μ ∧ rms μ (Qclock p F u v-DU v)≤BU)
    (hmS:∀v∈unit,Measurable (Qtilt p F u v-DZ v)) (hmU:∀v∈unit,Measurable (Qclock p F u v-DU v))
    (hcS:∀z,ContinuousOn (fun v=>DZ v z) unit) (hcU:∀z,ContinuousOn (fun v=>DU v z) unit):
    MemLp (sampleRate p r R L δ u F b term-idealRate p r R L δ u F DU DZ b term) 2 μ ∧
      rms μ (sampleRate p r R L δ u F b term-idealRate p r R L δ u F DU DZ b term)≤cap r R L δ BV BS BU b term:=by
  rw [exact_error p hp]
  have h0:(0:ℝ)∈unit:=by norm_num [unit]
  have h1:(1:ℝ)∈unit:=by norm_num [unit]
  cases b
  · let q:=Real.sqrt R
    have hq:q^2=R:=Real.sq_sqrt hR
    have hstripe (X:ℝ→Ω→E):stripe p q X=band p R X:=by
      funext z
      unfold stripe weights band
      rw [hq]
    have hαq:((2^p:ℕ):ℝ)*alpha p (q^2)≤L:=by rw [hq];exact hα
    have H_U:MemLp (band p R (Qclock p F u)-band p R DU) 2 μ ∧
        rms μ (band p R (Qclock p F u)-band p R DU)≤L*BU:=by
      simpa only [hstripe] using weighted_clock μ p q L u BU F DU hL hBU hαq hU hmU hcU
    have H_S:MemLp (band p R (Qtilt p F u)-band p R DZ) 2 μ ∧
        rms μ (band p R (Qtilt p F u)-band p R DZ)≤L*BS:=by
      simpa only [hstripe] using weighted_tilt μ p q L u BS F DZ hL hBS hαq hS hmS hcS
    exact VisitCoefficientDerivativeBudget.combine μ r (δ/(R^2/L)) L BV BS BU hr
      (div_nonneg hδ (div_nonneg (sq_nonneg _) hL)) _ _ _ _ H_U H_S (hV 0 h0) (hV 1 h1) false term
  · have hL₀:=hV 0 h0
    have hR₀:=hV 1 h1
    exact VisitCoefficientDerivativeBudget.scalar μ _ δ (BV+BV) hδ
      ⟨hL₀.1.sub hR₀.1,(rms_sub_le μ hL₀.1 hR₀.1).trans (add_le_add hL₀.2 hR₀.2)⟩
end
end ColdStartV13.VisitGaussianOffTreeExactRatePrice

#print axioms ColdStartV13.VisitGaussianOffTreeExactRatePrice.price
