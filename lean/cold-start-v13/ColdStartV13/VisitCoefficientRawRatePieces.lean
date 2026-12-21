
import ColdStartV13.VisitCoefficientDerivativeBudget
namespace ColdStartV13.VisitCoefficientRawRatePieces
open Set Finset MeasureTheory Real
open ColdStartV13.QuadratureTensor ColdStartV13.QuadratureTail ColdStartV13.Quadrature
open ColdStartV13.VisitCoefficients ColdStartV13.VisitGrid ColdStartV13.VisitRMS
open ColdStartV13.VisitCoefficientAllClockRows ColdStartV13.VisitCoefficientDerivativeStencils
noncomputable section
variable {Ω E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def weights (p:ℕ) (q:ℝ) := gradeWeight p (q^2)
def gamma (q L:ℝ) := (1/2:ℝ)/((q^2)^2/L)

def Qval (p:ℕ) (F:ℝ→ℝ→ℝ→Ω→E) (u v c:ℝ) (z:Ω):E:=
  interpolateCube ((2^p)^2) (2^p) (2^p) (fun t x y=>F t x y z) u v c

def Qtilt (p:ℕ) (F:ℝ→ℝ→ℝ→Ω→E) (u v:ℝ) (z:Ω):E:=
  interpolateCubeSlopeZ ((2^p)^2) (2^p) (2^p) (fun t x y=>F t x y z) u v (1/2)

def Qclock (p:ℕ) (F:ℝ→ℝ→ℝ→Ω→E) (u v:ℝ) (z:Ω):E:=
  U p (fun t x y=>F t x y z) u v

def stripe (p:ℕ) (q:ℝ) (F:ℝ→Ω→E) (z:Ω):E:=
  ∫v in (0:ℝ)..1,weights p q v • F v z

def native (p:ℕ) (q L r u:ℝ) (F:ℝ→ℝ→ℝ→Ω→E) (b term:Bool) (z:Ω):E:=
  ∑j:Cube p,coeff p q L r u true b term j • F (node ((2^p)^2) j.1) (node (2^p) j.2.1) (node (2^p) j.2.2) z

theorem expand (p:ℕ) (hp:1≤p) (q L r u:ℝ) (F:ℝ→ℝ→ℝ→Ω→E) (b term:Bool) (z:Ω):
    native p q L r u F b term z=
      if b then (1/2:ℝ) • (Qval p F u 0 (1/2) z-Qval p F u 1 (1/2) z)
      else (if term then 0 else r • stripe p q (Qclock p F u) z)-gamma q L • stripe p q (Qtilt p F u) z :=
  VisitCoefficientDerivativeStencils.four p hp (fun t v c=>F t v c z) q L r u b term

variable [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem weighted_clock (μ:Measure Ω) [SFinite μ] (p:ℕ) (q L u B:ℝ) (F:ℝ→ℝ→ℝ→Ω→E) (D:ℝ→Ω→E)
    (hL:0≤L) (hB:0≤B) (hα:((2^p:ℕ):ℝ)*alpha p (q^2)≤L)
    (hV:∀v∈unit,MemLp (Qclock p F u v-D v) 2 μ ∧ rms μ (Qclock p F u v-D v)≤B)
    (hM:∀v∈unit,Measurable (Qclock p F u v-D v))
    (hC:∀z,ContinuousOn (fun v=>D v z) unit):
    MemLp (stripe p q (Qclock p F u)-stripe p q D) 2 μ ∧
      rms μ (stripe p q (Qclock p F u)-stripe p q D)≤L*B:=by
  have hQ(z:Ω):Continuous (fun v=>Qclock p F u v z):=by
    unfold Qclock U interpolateSlope interpolate
    apply VisitGaussianDCTContinuity.simple_read
    · exact fun _=>continuous_const
    · intro t
      apply VisitGaussianDCTContinuity.simple_read
      · intro j;exact continuous_iff_continuousAt.2 fun v=>(mode_hasDerivAt j v).continuousAt
      · exact fun _=>continuous_const
  exact VisitCoefficientDerivativeBudget.weighted μ _ _ _ _ _ hL hB (grade_cont p (q^2))
    (fun v hv=>grade_bound hα hv) hV (fun z=>(hQ z).continuousOn) hC hM

theorem weighted_tilt (μ:Measure Ω) [SFinite μ] (p:ℕ) (q L u B:ℝ) (F:ℝ→ℝ→ℝ→Ω→E) (D:ℝ→Ω→E)
    (hL:0≤L) (hB:0≤B) (hα:((2^p:ℕ):ℝ)*alpha p (q^2)≤L)
    (hV:∀v∈unit,MemLp (Qtilt p F u v-D v) 2 μ ∧ rms μ (Qtilt p F u v-D v)≤B)
    (hM:∀v∈unit,Measurable (Qtilt p F u v-D v))
    (hC:∀z,ContinuousOn (fun v=>D v z) unit):
    MemLp (stripe p q (Qtilt p F u)-stripe p q D) 2 μ ∧
      rms μ (stripe p q (Qtilt p F u)-stripe p q D)≤L*B:=by
  have hQ(z:Ω):Continuous (fun v=>Qtilt p F u v z):=by
    unfold Qtilt interpolateCubeSlopeZ interpolateUV interpolateSlope interpolate
    apply VisitGaussianDCTContinuity.simple_read
    · exact fun _=>continuous_const
    · intro c
      apply VisitGaussianDCTContinuity.simple_read
      · exact fun _=>continuous_const
      · intro t
        apply VisitGaussianDCTContinuity.simple_read
        · intro j;exact continuous_iff_continuousAt.2 fun v=>(mode_hasDerivAt j v).continuousAt
        · exact fun _=>continuous_const
  exact VisitCoefficientDerivativeBudget.weighted μ _ _ _ _ _ hL hB (grade_cont p (q^2))
    (fun v hv=>grade_bound hα hv) hV (fun z=>(hQ z).continuousOn) hC hM
end
end ColdStartV13.VisitCoefficientRawRatePieces
#print axioms ColdStartV13.VisitCoefficientRawRatePieces.expand
#print axioms ColdStartV13.VisitCoefficientRawRatePieces.weighted_clock
#print axioms ColdStartV13.VisitCoefficientRawRatePieces.weighted_tilt

