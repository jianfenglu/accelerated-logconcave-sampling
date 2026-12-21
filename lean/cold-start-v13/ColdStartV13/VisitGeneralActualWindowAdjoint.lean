import ColdStartV13.VisitGeneralSelectedInputData
import ColdStartV13.VisitGeneralSelectedGrowth
import ColdStartV13.VisitGeneralSelectedMeasurable
import ColdStartV13.VisitGeneralPolynomialJointAdjoint
import ColdStartV13.VisitAdjointRootGrowth
import ColdStartV13.VisitActualAugmentedRootGrowth
import ColdStartV13.VisitAdjointSourceCostMeasurable
import ColdStartV13.VisitActualClockWindowSupport

namespace ColdStartV13.VisitGeneralActualWindowAdjoint
open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.VisitPositionHessianRoot
open ColdStartV13.VisitPositionAugmentedHessian
open ColdStartV13.VisitRectangularPositionAdjoint (sourceR)
open ColdStartV13.VisitMatrixPositionCutoff (localDiv jetCost scoreCost)
open ColdStartV13.VisitDerivativeBump
open ColdStartV13.VisitGeneralSelectedField
open ColdStartV13.VisitGeneralSelectedSmooth (selectedBlock_C2)
open ColdStartV13.VisitGeneralSelectedGrowth (actual_source_clock_polynomial)
open ColdStartV13.VisitGeneralSelectedMeasurable
open ColdStartV13.VisitGeneralPolynomialJointAdjoint
open ColdStartV13.VisitActualClockWindowSupport
open ColdStartV13.VisitAdjointRootGrowth
open ColdStartV13.VisitAdjointSourceCostMeasurable
open scoped ContDiff Gradient ENNReal RealInnerProductSpace Topology
noncomputable section
set_option maxSynthPendingDepth 16
set_option synthInstance.maxSize 1024
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
local notation "X" => V I
local notation "S" => X×X
local notation "Γ" => stdGaussian X
local notation "vol" => (volume : Measure X)

set_option maxHeartbeats 750000 in
theorem general_window_adjoint {W : X→ℝ} (hW : ContDiff ℝ 2 W)
    (hPSD : ∀ x z,0≤fderiv ℝ (fderiv ℝ W) x z z)
    (hZ : Integrable (fun x=>exp (-W x)) vol)
    (ℓ : X→X→ℝ) (hℓ : ∀ o,ContDiff ℝ 2 (ℓ o))
    (hJoint : ∀ o,Integrable (fun x=>exp (-(W x-ℓ o x))) vol)
    (N : X→V K→L[ℝ]X) (hN : ContDiff ℝ 2 N) (hNop : ∀ x,‖N x‖≤1)
    (L : ℝ→S→ℝ) (a : ℝ) (t : ℝ→ℝ) (ht : Measurable t)
    (ht₀ : ∀ p∈Icc a (a+1),0≤t p)
    (χ : ℝ→ℝ) (hχ : ∀ p,χ p≤1)
    (hL : ∀ p∈Icc a (a+1), ContDiff ℝ 2 (L p))
    (q : S→ℝ≥0∞) (hq : Measurable q) (A : X→ℝ) (hA : ∀ o,0<A o)
    (hDen : ∀ x o,q (x,o)=ENNReal.ofReal (A o*exp (-(W x-ℓ o x))))
    {b C₀ : ℝ} (hb : 0<b) (hC₀ : 0≤C₀)
    (hGaussian : ∀ᵐ z ∂Measure.prod vol vol,q z≤ENNReal.ofReal (C₀*exp (-b*‖z‖^2)))
    [IsFiniteMeasure ((Measure.prod vol vol).withDensity q)] (n : ℕ) {C : ℝ} (hC : 1≤C)
    (hH : ∀ x,‖fderiv ℝ (fderiv ℝ W) x‖≤C*(1+‖x‖)^n)
    (hN₁ : ∀ x,‖fderiv ℝ N x‖≤C*(1+‖x‖)^n)
    (hU : StronglyMeasurable (fun z : S=>gradient (ℓ z.2) z.1))
    (hUG : ∀ z : S,‖gradient (ℓ z.2) z.1‖≤C*(1+‖z‖)^n) :
    let w := fun p=>momScore (L p)
    let μ := (Measure.prod vol vol).withDensity q
    let e := std (I:=I)
    let T := selectedBlock w t a χ
    let M := hNRoot W hW N
    let H := fun z : S=>hsSq e ((M z.1).comp (T z.2 z.1))+jetCost e (T z.2) z.1
    let B := fun z : S=>scoreCost (gradient (ℓ z.2)) (T z.2) z.1
    let Δ := fun z : S=>localDiv e (gradient W) (sourceR N (T z.2)) z.1
    (∀ p∈Icc a (a+1),ContDiff ℝ 3 (w p)) →
    StronglyMeasurable (fun q : ℝ×S=>fderiv ℝ (w q.1) q.2) →
    StronglyMeasurable (fun q : ℝ×S=>fderiv ℝ (fderiv ℝ (w q.1)) q.2) →
    StronglyMeasurable (fun q : ℝ×S=>fderiv ℝ (fderiv ℝ (fderiv ℝ (w q.1))) q.2) →
    (∀ p∈Icc a (a+1),∀ z : S,
      ‖fderiv ℝ (w p) z‖≤C*(1+‖z‖)^n ∧
      ‖fderiv ℝ (fderiv ℝ (w p)) z‖≤C*(1+‖z‖)^n ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (w p))) z‖≤C*(1+‖z‖)^n) →
    Measurable Δ ∧ Integrable H μ ∧ Integrable (fun z=>‖Δ z‖^2) μ ∧
      (∫ z,‖Δ z‖^2 ∂μ)≤100*(∫ z,H z+B z ∂μ) := by
  intro w μ e T M H B Δ hSmooth hD1 hD2 hD3 hGrow
  have hCp : 0≤C := by linarith
  obtain ⟨hT,hSym,hT₀,hT₁,hTG⟩ := selected_input_data L a t ht ht₀ χ hχ hL n hC
    hSmooth hD1 hD2 hD3 hGrow
  let G := (bumpLaw a χ).real univ*(∫ z : X,(1+‖z‖)^n ∂Γ)
  have hG : 0≤G := mul_nonneg measureReal_nonneg (integral_nonneg fun _=>by positivity)
  let d := (Fintype.card I:ℝ)
  have hd : 0≤d := Nat.cast_nonneg _
  let D := 1+C+d*C^2+C*G
  have hDC : C≤D := by dsimp [D]; nlinarith [mul_nonneg hd (sq_nonneg C),mul_nonneg hCp hG]
  have hD : 1≤D := hC.trans hDC
  have hN' (x : X) (i : I) : ‖fderiv ℝ N x (std i)‖≤C*(1+‖x‖)^n := by
    have h := (fderiv ℝ N x).le_opNorm (std i)
    rw [(std (I:=I)).orthonormal.norm_eq_one i,mul_one] at h
    exact h.trans (hN₁ x)
  have hR (x : X) :
      ‖hessianRoot W hW x‖≤(1+C)*(1+‖x‖)^n := by
    have h := root_form_growth (I:=I) (K:=K) (hessianRoot W hW x) (fderiv ℝ (fderiv ℝ W) x)
      (fun _ => (0 : V K→L[ℝ]X)) (b:=(1+‖x‖)^n) (CH:=C) (CN:=0)
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))) hCp le_rfl (hH x)
      (fun _ => by simp) (by
        intro z
        have hh := hessianRoot_inner W hW hPSD x z z
        rw [hessianRoot_adjoint,real_inner_self_eq_norm_sq] at hh
        simpa using hh)
    simpa using h
  have widen (z : S) {k A : ℝ} (h₀ : 0≤k) (h₁ : k≤D)
      (h₂ : A≤k*(1+‖z.1‖)^n) : A≤D*(1+‖z‖)^n :=
    h₂.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add_right (norm_fst_le z) _) _) h₀).trans (mul_le_mul_of_nonneg_right h₁ (by positivity)))
  have hGrowth (z : S) :
      ‖T z.2 z.1‖≤D*(1+‖z‖)^n ∧ ‖hessianRoot W hW z.1‖≤D*(1+‖z‖)^n ∧
      ‖M z.1‖≤D*(1+‖z‖)^n ∧ ‖fderiv ℝ (T z.2) z.1‖≤D*(1+‖z‖)^n ∧
      ‖fderiv ℝ N z.1‖≤D*(1+‖z‖)^n ∧ ‖gradient (ℓ z.2) z.1‖≤D*(1+‖z‖)^n := by
    have h₁ : 1+C≤D := by dsimp [D]; nlinarith [mul_nonneg hd (sq_nonneg C),mul_nonneg hCp hG]
    have h₂ : 1+C+d*C^2≤D := by dsimp [D]; nlinarith [mul_nonneg hCp hG]
    have h₃ : C*G≤D := by dsimp [D]; nlinarith [mul_nonneg hd (sq_nonneg C)]
    exact ⟨(hTG z).1.trans (mul_le_mul_of_nonneg_right h₃ (by positivity)),
      widen z (by positivity) h₁ (hR z.1),
      widen z (by positivity) h₂ (augmented_root_polynomial W hW hPSD N n hCp hCp hH hN' z.1),
      (hTG z).2.trans (mul_le_mul_of_nonneg_right h₃ (by positivity)),
      widen z hCp hDC (hN₁ z.1),(hUG z).trans (mul_le_mul_of_nonneg_right hDC (by positivity))⟩
  obtain ⟨hS₀,hC₁,hC₂,hJet,hCost,hUm,hΔ⟩ := source_adjoint_costs_measurable W hW ℓ N hN T hT
    (hessianRoot W hW) M (hessianRoot_continuous W hW hPSD)
    (hNRoot_continuous W hW hPSD N (hN.of_le (by decide))) hT₀ hT₁ hU
  have hMom := VisitAdjointDensityMoment.pair_density_exponential_moment hb hC₀ q hGaussian
  obtain ⟨_,_,hMI,hJI,_,_⟩ := VisitAdjointCostIntegrability.source_cost_integrability_of_growth μ hMom e
    (fun z=>T z.2 z.1) (fun z=>hessianRoot W hW z.1) (fun z=>M z.1)
    (fun z=>fderiv ℝ (T z.2) z.1) (fun z=>fderiv ℝ N z.1) (fun z=>gradient (ℓ z.2) z.1)
    n hD hGrowth hS₀ hC₁ hC₂ hJet hCost hUm
  have ha := selfadjoint_joint_adjoint_of_polynomial hW hPSD hZ ℓ hℓ hJoint N hN hNop T
    q hq A hA hDen hb hC₀ hGaussian n hD (ae_of_all _ fun o=>⟨hT o,hSym o⟩)
    hGrowth hS₀ hC₁ hC₂ hJet hCost hUm (hΔ.norm.pow_const 2)
  exact ⟨hΔ,hMI.add hJI,ha⟩

#print axioms general_window_adjoint
end
end ColdStartV13.VisitGeneralActualWindowAdjoint
