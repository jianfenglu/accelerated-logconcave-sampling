import ColdStartV13.Reuse.TauCeti.ConditionalKL
import ColdStartV13.V0903SpareScoreIdentity
import ColdStartV13.V0903SpareKLReduction
import ColdStartV13.VisitStackAuxiliaryBPUpperZScore
import ColdStartV13.VisitTerminalPaddedSpareBound
import ColdStartV13.VisitStackAuxiliaryBPPackedDensityLaw

namespace ColdStartV13.V0903LiftedPrecision

open MeasureTheory ProbabilityTheory InformationTheory Real Set InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalActualUpperLaw (Block pack unpack equiv)
open ColdStartV13.VisitNativeTraceRead (peek atom)
open ColdStartV13.TauCetiPort
open ColdStartV13.VisitTerminalCalibratedDirect (hi)
open ColdStartV13.VisitTerminalPaddedFrame (rho rho_price dirs)
open ColdStartV13.VisitSparePhysical (spareGain observedColumn precisionGain)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitTerminalSpareRotation (r numeric)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitStackAuxiliaryBPPackMarks (haar)
open ColdStartV13.V0903SpareKLReduction (upper)
open ColdStartV13.V0903SpareScoreIdentity (kernel vertical original_law kernel_apply)
open ColdStartV13.V0903OUFibre (law rel)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal ProbabilityTheory MeasureTheory
noncomputable section
variable {d n : ℕ} [Nonempty (Fin d)]
local notation "X" => Space d
local notation "Y" => Space d×(Fin n→Space d)
local notation "S" => State d (n+1)
local notation "γ" => stdGaussian X

/-- The KL of the original two-slot lift has exactly the physical normalized
spare score as its precision derivative. Both the score and the KL refer to
the same native chart, the same upper likelihood k, and the same unattenuated
source μ. There is no hypothesis prescribing an entropy derivative, a score
projection, or a relationship between two unrelated fields. -/
theorem actual (μ : Measure S) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (P : Measure X) [IsProbabilityMeasure P] {r₀ : ℝ} (hr₀ : 0<r₀)
    (η : Fin n→ℝ) (i : Fin n) (hm : ∑j,(η j)^2≤1/128) {p : ℝ} (hp : 10≤p)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x)
    (C : S≃S) (hc : ContDiff ℝ 3 C) (hIc : ContDiff ℝ 3 C.symm)
    (hS : ∀x,peek (Fin.last n) (C x)=peek (Fin.last n) x)
    (hT : ∀x w,C (x+atom (Fin.last n) w)=C x+atom (Fin.last n) w) :
    let s := fun z : S=>(pack z).1
    let x := peek (Fin.last n) (d:=d)
    let δ := (rho η)⁻¹
    let _R := r p δ
    let b := observedColumn (spareCompletion η) (Fin.last n) (precisionGain p)
    let W := fun z : Block d n=>observedMark k p b C (unpack z)
    let Q := obs C (raw k b) ∘ unpack
    let O := hi (fun z : S=>z.1) (fun z j=>peek j.castSucc z) x η p
    let H := fun t=>(klDiv (upper μ s x t δ) (ν.prod ((γ).prod γ))).toReal
    klDiv (μ.map pack) (ν.prod γ)≠⊤ →
    (μ.prod γ).map O=densityLaw (haar d n) Q →
    ContDiff ℝ 1 Q → (∀z,0<Q z) →
    MemLp W 2 ((μ.prod γ).map O) →
    DifferentiableAt ℝ H p ∧ 2*(1+p)^2*deriv H p=∫z,‖W (O z)‖^2 ∂μ.prod γ := by
  intro s x δ R b W Q O H hInit hLaw hCQ hPQ hW
  let q := μ.map s
  let κ := condDistrib x s μ
  have mS : Measurable s := measurable_fst.comp (equiv d n).continuous.measurable
  have mX : Measurable x := x.continuous.measurable
  let : IsProbabilityMeasure q := (Measure.isProbabilityMeasure_map_iff mS.aemeasurable).2 inferInstance
  have hd : 0<δ := inv_pos.mpr (rho_price η hm).1
  have hδ : δ^2<p := by have := (dirs η i hm).2.2.2.2.2.2.2; dsimp only [δ]; linarith
  obtain ⟨⟨ht,hr,_,hrel⟩,_⟩ := numeric hδ
  have hR : R∈Ioo (0:ℝ) 1 := ⟨hr,by nlinarith only [hrel,hr,sq_pos_of_pos (mul_pos hd ht)]⟩
  let σ := spareGain (spareCompletion η) (Fin.last n) (precisionGain p)
  have amp : R=σ := (VisitTerminalPaddedSpareBound.amplitude η i hm hp).1
  have hO : O=(fun z=>(s z.1,V0903OUFibre.observe R (x z.1,z.2))) := by
    rw [amp]; rfl
  have mO : Measurable O := by rw [hO]; dsimp [V0903OUFibre.observe]; fun_prop
  have hJoint : q ⊗ₘ kernel κ R=(μ.prod γ).map O := by
    rw [hO]; exact original_law μ s x mS mX R
  have hOld : q ⊗ₘ κ=μ.map pack := compProd_map_condDistrib mS.aemeasurable mX.aemeasurable
  have hkl : klDiv (q ⊗ₘ κ) (ν.prod γ)≠⊤ := hOld ▸ hInit
  have hfin : (∫⁻a,klDiv (κ a) γ ∂q)≠⊤ := by
    have chain : klDiv (q ⊗ₘ κ) (ν.prod γ)=klDiv q ν+∫⁻a,klDiv (κ a) γ ∂q := by
      rw [←Measure.compProd_const,klDiv_compProd_eq_add_lintegral]; rfl
    have fin : klDiv q ν+(∫⁻a,klDiv (κ a) γ ∂q)≠⊤ := fun hh=>hkl (chain.trans hh)
    exact (ENNReal.add_ne_top.mp fin).2
  have h2 : ∀ᵐ a ∂q,MemLp id 2 (κ a) := by
    obtain ⟨u,hu,hExp⟩ := ExponentialSquareMoment.of_gaussian γ
    have ex : Integrable (fun x=>exp (u*‖x-(0:X)‖^2)) γ := by simpa using hExp
    filter_upwards [ae_lt_top (Kernel.measurable_klDiv κ (Kernel.const Y γ))
      hfin] with a ha
    exact GibbsTransportAllLaws.numerator_memLp_two_of_entropy_exp_moment (κ a) γ ha.ne hu 0 ex
  have hz := vertical q κ hR h2 (haar d n) Q hCQ hPQ (hJoint.trans hLaw)
  let scale := rho η*σ
  have hscale : 0<scale := mul_pos (rho_price η hm).1 (amp ▸ hR.1)
  have test := VisitStackAuxiliaryBPUpperZScore.actual P hr₀ η hp k hk hkP C hc hIc hS hT hscale.ne'
  have hF : (fun a=>∫o,‖fderiv ℝ (rel (κ a) R) o‖^2 ∂law (κ a) R) =ᵐ[q]
      (fun a=>scale^2*(∫o,‖W (a,o)‖^2 ∂kernel κ R a)) := by
    filter_upwards [hz] with a ha
    rw [kernel_apply,←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun o=>by
      have eq : fderiv ℝ (rel (κ a) R) o=scale • innerSL ℝ (W (a,o)) := by
        ext1 v
        have hZ := test (a,o) v
        change scale⁻¹*(fderiv ℝ (log ∘ Q) (a,o) (0,v)+inner ℝ o v)=inner ℝ (W (a,o)) v at hZ
        change _=scale*inner ℝ (W (a,o)) v
        rw [ha o v,←hZ,←mul_assoc,mul_inv_cancel₀ hscale.ne',one_mul]
      change ‖fderiv ℝ (rel (κ a) R) o‖^2=scale^2*‖W (a,o)‖^2
      rw [eq,norm_smul,Real.norm_of_nonneg hscale.le,mul_pow,
        show ‖innerSL ℝ (W (a,o))‖=‖W (a,o)‖ from (toDual ℝ X).norm_map _]
  have hpr := V0903SpareKLReduction.precision μ ν s x mS mX hInit hd hδ
  refine ⟨hpr.1,?_⟩
  have hI : Integrable (fun z=>‖W z‖^2) (q ⊗ₘ kernel κ R) := by
    rw [hJoint]; exact hW.integrable_norm_pow (by norm_num : (2:ℕ)≠0)
  have hWm : AEStronglyMeasurable (fun z=>‖W z‖^2) ((μ.prod γ).map O) :=
    hW.aestronglyMeasurable.norm.pow _
  have hcoef : (δ/R)^2*scale^2=1 := by
    change ((rho η)⁻¹/R)^2*(rho η*σ)^2=1
    rw [←amp]; field_simp [(rho_price η hm).1.ne',hR.1.ne']
  have hpr' := hpr.2
  change 2*(1+p)^2*deriv H p=_ at hpr'
  rw [hpr',integral_congr_ae hF,integral_const_mul,←mul_assoc,hcoef,one_mul,
    ←Measure.integral_compProd hI,hJoint,integral_map mO.aemeasurable hWm]

end
end ColdStartV13.V0903LiftedPrecision
#print axioms ColdStartV13.V0903LiftedPrecision.actual

#assert_standard_axioms ColdStartV13.V0903LiftedPrecision.actual
