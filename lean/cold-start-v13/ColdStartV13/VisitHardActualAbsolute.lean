import ColdStartV13.VisitHardAbsoluteRead
import ColdStartV13.VisitHardClosedIdentity

namespace ColdStartV13.VisitHardActualAbsolute
open MeasureTheory ProbabilityTheory Set Real ContinuousLinearMap InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ExponentialSquareMoment ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitMomentumClock ColdStartV13.VisitDerivativeBump
open ColdStartV13.VisitHardSignedPosition (slot)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitHardClosedIdentity (hard)
open ColdStartV13.VisitPositionMixedScore (momScore)
open scoped RealInnerProductSpace MeasureTheory ENNReal
noncomputable section
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
local notation "X" => V I
local notation "Y" => V K
local notation "S" => (X×X)

def jetHard (N : X→Y→L[ℝ]X) (w : ℝ→S→X) (f : ℝ→S→Y) (p : ℝ) (z : S) : ℝ :=
  ∑ i, ⟪fderiv ℝ (f p) z (slot i),
    (N z.1).adjoint (fderiv ℝ (w p) z (0,std i))⟫_ℝ

omit [DecidableEq I] in
theorem jet_measurable (N : X→Y→L[ℝ]X) (hN : Continuous N) (w : ℝ→S→X) (f : ℝ→S→Y)
    (hm : Measurable (fun q : ℝ×S => fderiv ℝ (w q.1) q.2))
    (hf : Measurable (fun q : ℝ×S => fderiv ℝ (f q.1) q.2)) :
    Measurable (Function.uncurry (jetHard N w f)) := by
  change Measurable (fun q : ℝ×S => ∑ i, _)
  apply Finset.measurable_sum
  intro i _
  have hn := hN.comp (continuous_fst.comp (continuous_snd : Continuous (Prod.snd : ℝ×S→S)))
  have ha : Continuous (fun q : ℝ×S => (N q.2.1).adjoint) := (adjoint : (Y →L[ℝ] X) ≃ₗᵢ[ℝ] X →L[ℝ] Y).continuous.comp hn
  have left := ((apply ℝ Y (slot i)).continuous.measurable).comp hf
  have right := ((apply ℝ X ((0,std i):S)).continuous.measurable).comp hm
  exact continuous_inner.measurable.comp (left.prodMk ((continuous_fst.clm_apply continuous_snd).measurable.comp (ha.measurable.prodMk right)))

omit [DecidableEq I] in
theorem jet_eq (G : ℝ→S→ℝ) (N : X→Y→L[ℝ]X) (f : ℝ→S→Y) (p : ℝ) (z : S)
    (hw : DifferentiableAt ℝ (momScore (G p)) z) :
    jetHard N (fun r => momScore (G r)) f p z = hard G N f p z := by
  unfold jetHard hard
  let R : X→L[ℝ]S := inr ℝ X X
  have hr : HasFDerivAt (fun o : X => (z.1,o)) R z.2 := (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hD := ((N z.1).adjoint.hasFDerivAt.comp z.2 (hw.hasFDerivAt.comp z.2 hr)).fderiv
  apply Finset.sum_congr rfl
  intro i _
  rw [show fderiv ℝ (fun o => (N z.1).adjoint (momScore (G p) (z.1,o))) z.2 = _ from hD]
  rfl

omit [DecidableEq I] in
theorem jet_growth (N : X→Y→L[ℝ]X) (hn : ∀x,‖N x‖≤1) (w : ℝ→S→X) (f : ℝ→S→Y)
    (a : ℝ) (n m : ℕ) {C D : ℝ} (hD : 0≤D) (_hC : 0≤C)
    (hW : ∀p∈Icc a (a+1), ∀z, ‖fderiv ℝ (w p) z‖≤C*(1+‖z‖)^n)
    (hF : ∀p∈Icc a (a+1), ∀z, ‖fderiv ℝ (f p) z‖≤D*(1+‖z‖)^m) :
    ∀p∈Icc a (a+1), ∀z, ‖jetHard N w f p z‖ ≤ (Fintype.card I * (D*C))*(1+‖z‖)^(m+n) := by
  intro p hp z
  unfold jetHard
  refine (norm_sum_le _ _).trans ?_
  have hs (i : I) : ‖slot i‖=1 := by simp [slot,Prod.norm_def,(std (I:=I)).orthonormal.norm_eq_one i]
  have ho (i : I) : ‖((0,std i):S)‖=1 := by simp [Prod.norm_def,(std (I:=I)).orthonormal.norm_eq_one i]
  have hj : ‖(N z.1).adjoint‖ ≤ 1 := ((adjoint : (Y →L[ℝ] X) ≃ₗᵢ[ℝ] X →L[ℝ] Y).norm_map _).le.trans (hn z.1)
  have hterm (i : I) : ‖⟪fderiv ℝ (f p) z (slot i),(N z.1).adjoint (fderiv ℝ (w p) z (0,std i))⟫_ℝ‖
      ≤ (D*C)*(1+‖z‖)^(m+n) := by
    have h1 := (fderiv ℝ (f p) z).le_opNorm (slot i)
    have h2 := (fderiv ℝ (w p) z).le_opNorm ((0,std i):S)
    rw [hs,mul_one] at h1
    rw [ho,mul_one] at h2
    have hw' := ((N z.1).adjoint.le_opNorm (fderiv ℝ (w p) z (0,std i))).trans
       ((mul_le_mul_of_nonneg_right hj (norm_nonneg _)).trans_eq (one_mul _))
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul (h1.trans (hF p hp z)) (hw'.trans (h2.trans (hW p hp z))) (norm_nonneg _) (by positivity)).trans_eq ?_)
    rw [pow_add]; ring
  calc
    _ ≤ ∑ i : I, (D*C)*(1+‖z‖)^(m+n) := Finset.sum_le_sum fun i _ => hterm i
    _ = _ := by simp [mul_assoc]

omit [DecidableEq I] in
theorem absolute_actual_hard (μ : Measure S) [IsProbabilityMeasure μ] (hMom : HasMoment μ)
    {c a v : ℝ} (hc : 0≤c) (hc' : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (G : ℝ→S→ℝ) (N : X→Y→L[ℝ]X) (hN : Continuous N) (hn : ∀x,‖N x‖≤1) (f : ℝ→S→Y)
    (n m : ℕ) {C D : ℝ} (hC : 0≤C) (hD : 0≤D) (B : ℝ) :
    let w := fun p => momScore (G p)
    let ζ := (volume : Measure ℝ).restrict (Icc a (a+1))
    let E := fun p => ∫ z, hard G N f p z ∂retainedLower μ (ouPrecisionClock c v p)
    (∀p∈Icc a (a+1), Differentiable ℝ (w p)) →
    Measurable (fun q : ℝ×S => fderiv ℝ (w q.1) q.2) →
    Measurable (fun q : ℝ×S => fderiv ℝ (f q.1) q.2) →
    (∀p∈Icc a (a+1), ∀z, ‖fderiv ℝ (w p) z‖≤C*(1+‖z‖)^n) →
    (∀p∈Icc a (a+1), ∀z, ‖fderiv ℝ (f p) z‖≤D*(1+‖z‖)^m) →
    (∀χ : ℝ→ℝ, Measurable χ → (∀p,0≤χ p ∧ χ p≤1) → |∫p,E p ∂bumpLaw a χ|≤B) →
    Integrable E ζ ∧ (∫p, |E p| ∂ζ) ≤ 2*B := by
  intro w ζ E hw hwm hfm hW hF hsel
  let T := jetHard N w f
  let F := fun p => ∫z,T p z ∂retainedLower μ (ouPrecisionClock c v p)
  have he (p : ℝ) (hp : p∈Icc a (a+1)) : F p=E p := integral_congr_ae (ae_of_all _ (fun z => jet_eq G N f p z (hw p hp z)))
  have hS (χ : ℝ→ℝ) (hm : Measurable χ) (hn' : ∀p,0≤χ p ∧ χ p≤1) :
      |∫p,F p ∂bumpLaw a χ|≤B := by
    rw [integral_congr_ae ((bumpLaw_supported a χ).mono he)]
    exact hsel χ hm hn'
  obtain ⟨hI,hA⟩ := VisitHardAbsoluteRead.absolute_read_of_selected μ hMom hc hc' ha hv T
    (jet_measurable N hN w f hwm hfm) (m+n) (by positivity : 0≤(Fintype.card I : ℝ)*(D*C))
    (jet_growth N hn w f a n m hD hC hW hF) B hS
  have hae : F =ᵐ[ζ] E := (ae_restrict_mem measurableSet_Icc).mono he
  exact ⟨hI.congr hae,(integral_congr_ae (hae.mono fun _ hz => congrArg abs hz)).symm.le.trans hA⟩
end
end ColdStartV13.VisitHardActualAbsolute
#print axioms ColdStartV13.VisitHardActualAbsolute.absolute_actual_hard

