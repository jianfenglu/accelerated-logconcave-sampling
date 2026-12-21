import ColdStartV13.VisitAdjointDensityMoment
import ColdStartV13.VisitActualArrayEnvelope
import ColdStartV13.V0808DirectT4ClockLowerCarrierJets

/-! Gaussian polynomial integrability on the original normalized,
erased-array conditional measure, not a substituted Gaussian law. -/
namespace ColdStartV13.V0808MixedT4SignedSideMoment
open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning (Space lift_isometry)
open ColdStartV13.VisitSparePhysical (basis_unit)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideHaar (restore rootLift)
open ColdStartV13.V0808MixedHeldNormalizedScheduledJet (normalized sideMass)
open ColdStartV13.V0808MixedHeldNormalizedSideLaw (sideLaw)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open private read_eq from ColdStartV13.V0808DirectT4ClockLowerCarrierJets
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X

theorem restore_norm (D : Inputs d) (a : D.Erased)
    (ha : peek D.spare ((0:X),a)=0) (z : S) : ‖z‖≤‖restore D.spare (a,z)‖ := by
  let L : X→L[ℝ]D.Erased := rootLift D.spare
  have hL : L.adjoint.comp L=ContinuousLinearMap.id ℝ X := lift_isometry _ (basis_unit _)
  have hLa : L.adjoint a=0 := (read_eq D a).trans ha
  have hLnorm : ‖L‖≤1 := L.opNorm_le_bound zero_le_one (fun x=>by
    rw [L.norm_map_iff_adjoint_comp_self.mpr hL x,one_mul])
  have hLdual : ‖L.adjoint‖≤1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact hLnorm
  have hZ : L.adjoint (a+L z.2)=z.2 := by
    rw [map_add,hLa,zero_add]
    exact congrArg (fun T : X→L[ℝ]X=>T z.2) hL
  rw [Prod.norm_def]
  refine max_le (norm_fst_le (restore D.spare (a,z))) ?_
  calc
    ‖z.2‖ = ‖L.adjoint (a+L z.2)‖ := congrArg norm hZ.symm
    _ ≤ ‖L.adjoint‖*‖a+L z.2‖ := L.adjoint.le_opNorm _
    _ ≤ ‖a+L z.2‖ := mul_le_of_le_one_left (norm_nonneg _) hLdual
    _ ≤ ‖restore D.spare (a,z)‖ := norm_snd_le (restore D.spare (a,z))

theorem side_moment (D : Inputs d) {E : D.Ambient≃D.Ambient} {p : ℝ}
    (rp : D.Factor E p) (a : D.Erased) (ha : peek D.spare ((0:X),a)=0) :
    HasMoment (sideLaw D.spare rp.fullDensity a) := by
  let B := sideMass D.spare rp.fullDensity a
  have hB : 0<B := rp.sideMassPos a
  obtain ⟨C,b,hC,hb,hEnv⟩ := rp.fullUpper
  change HasMoment (((volume : Measure X).prod (volume : Measure X)).withDensity
    (fun z=>ENNReal.ofReal (normalized D.spare rp.fullDensity a z)))
  apply VisitAdjointDensityMoment.pair_density_exponential_moment hb
    (div_nonneg hC.le hB.le)
  refine ae_of_all _ fun z=>ENNReal.ofReal_le_ofReal ?_
  change rp.fullDensity (restore D.spare (a,z))/B≤(C/B)*Real.exp (-b*‖z‖^2)
  have hz := pow_le_pow_left₀ (norm_nonneg _) (restore_norm D a ha z) 2
  have hExp : Real.exp (-b*‖restore D.spare (a,z)‖^2)≤Real.exp (-b*‖z‖^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hz (neg_nonpos.mpr hb.le))
  calc
    _ ≤ (C*Real.exp (-b*‖restore D.spare (a,z)‖^2))/B :=
      div_le_div_of_nonneg_right (hEnv _) hB.le
    _ ≤ (C*Real.exp (-b*‖z‖^2))/B :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hExp hC.le) hB.le
    _ = _ := by ring

def Poly {F : Type*} [Norm F] (f : S→F) : Prop :=
  ∃ C : ℝ,0≤C ∧ ∃ n : ℕ,∀ z,‖f z‖≤C*(1+‖z‖)^n

theorem poly_mul (f g : S→ℝ) (hf : Poly f) (hg : Poly g) : Poly (fun z=>f z*g z) := by
  obtain ⟨A,hA,n,hF⟩ := hf
  obtain ⟨B,hB,m,hG⟩ := hg
  refine ⟨A*B,mul_nonneg hA hB,n+m,fun z=>?_⟩
  rw [norm_mul,pow_add]
  exact (mul_le_mul (hF z) (hG z) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem poly_integrable (μ : Measure S) (hμ : HasMoment μ) (f : S→ℝ)
    (hf : AEStronglyMeasurable f μ) (hP : Poly f) : Integrable f μ := by
  obtain ⟨C,hC,n,hP⟩ := hP
  obtain ⟨b,hb,hI⟩ := hμ
  obtain ⟨B,_,hB⟩ := VisitActualArrayEnvelope.polynomial_le_positive_gaussian hb n
  refine (hI.const_mul (C*B)).mono' hf (ae_of_all _ fun z=>?_ )
  exact (hP z).trans ((mul_le_mul_of_nonneg_left (hB _ (norm_nonneg _)) hC).trans_eq (by ring))

end
end ColdStartV13.V0808MixedT4SignedSideMoment
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedSideMoment.restore_norm
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedSideMoment.side_moment
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedSideMoment.poly_integrable
