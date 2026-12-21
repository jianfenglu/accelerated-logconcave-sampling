import ColdStartV13.VisitActualEasyRead
import ColdStartV13.VisitActualObsIntegrability
import ColdStartV13.VisitHardActualAbsolute

namespace ColdStartV13.VisitEasyRawJet
open MeasureTheory ProbabilityTheory Set Real ContinuousLinearMap InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitHardSignedPosition (slot)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.VisitActualEasyRead (easy)
open ColdStartV13.VisitEasyMixedTerm (pair)
open private starL from ColdStartV13.VisitActualGramField
open scoped RealInnerProductSpace MeasureTheory ENNReal
noncomputable section
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
local notation "X" => V I
local notation "Y" => V K
local notation "S" => (X×X)
def ax (N : X→Y→L[ℝ]X) (w : ℝ→S→X) (p : ℝ) (z : S) (i : I) : Y :=
  (N z.1).adjoint (fderiv ℝ (w p) z (slot i)) + (fderiv ℝ N z.1 (std i)).adjoint (w p z)
def bo (f : ℝ→S→Y) (p : ℝ) (z : S) (i : I) : Y := fderiv ℝ (f p) z (0,std i)
def jet (N : X→Y→L[ℝ]X) (w : ℝ→S→X) (f : ℝ→S→Y) (p : ℝ) (z : S) : ℝ :=
  ∑ k : K×I, (ax N w p z k.2) k.1 * (bo f p z k.2) k.1

omit [DecidableEq I] [DecidableEq K] in
theorem jet_meas (N : X→Y→L[ℝ]X) (hN : ContDiff ℝ 1 N) (w : ℝ→S→X) (f : ℝ→S→Y)
    (hw : Measurable (Function.uncurry w)) (hD : Measurable (fun s : ℝ×S => fderiv ℝ (w s.1) s.2))
    (hF : Measurable (fun s : ℝ×S => fderiv ℝ (f s.1) s.2)) :
    Measurable (Function.uncurry (jet N w f)) := by
  let A : (Y→L[ℝ]X) ≃ₗᵢ[ℝ] X→L[ℝ]Y := adjoint
  have hNx := hN.continuous.comp (continuous_fst.comp (continuous_snd : Continuous (Prod.snd : ℝ×S→S)))
  have hDN := (hN.continuous_fderiv one_ne_zero).comp (continuous_fst.comp (continuous_snd : Continuous (Prod.snd : ℝ×S→S)))
  change Measurable (fun s : ℝ×S => ∑ k : K×I, _)
  apply Finset.measurable_sum
  intro k _
  have ha := (A.continuous.comp hNx).measurable
  have hb := (A.continuous.comp (((apply ℝ (Y→L[ℝ]X) (std k.2)).continuous).comp hDN)).measurable
  have hc := (continuous_fst.clm_apply continuous_snd).measurable.comp
    (ha.prodMk (((apply ℝ X (slot k.2)).continuous.measurable).comp hD))
  have hd := (continuous_fst.clm_apply continuous_snd).measurable.comp (hb.prodMk hw)
  have he := (PiLp.continuous_apply 2 (fun _ : K => ℝ) k.1).measurable
  exact (he.comp (hc.add hd)).mul (he.comp (((apply ℝ Y ((0,std k.2):S)).continuous.measurable).comp hF))

omit [DecidableEq I] [DecidableEq K] in
theorem jet_eq (L : ℝ→S→ℝ) (N : X→Y→L[ℝ]X) (hN : Differentiable ℝ N)
    (f : ℝ→S→Y) (p : ℝ) (z : S) (hw : DifferentiableAt ℝ (momScore (L p)) z)
    (hf : DifferentiableAt ℝ (f p) z) :
    jet N (fun r => momScore (L r)) f p z = easy L N f p z := by
  let A : X→L[ℝ]S := inl ℝ X X
  let B : X→L[ℝ]S := inr ℝ X X
  have ha : HasFDerivAt (fun x : X => (x,z.2)) A z.1 := (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have hb : HasFDerivAt (fun o : X => (z.1,o)) B z.2 := (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have h₁ := (starL : (Y→L[ℝ] X)→L[ℝ](X→L[ℝ]Y)).hasFDerivAt.comp z.1 (hN z.1).hasFDerivAt
  have h₂ := (h₁.clm_apply (hw.hasFDerivAt.comp z.1 ha)).fderiv
  change fderiv ℝ (fun y => (N y).adjoint (momScore (L p) (y,z.2))) z.1 = _ at h₂
  have h₃ := (hf.hasFDerivAt.comp z.2 hb).fderiv
  change fderiv ℝ (fun o => f p (z.1,o)) z.2 = _ at h₃
  unfold easy pair jet
  rw [h₂,h₃]
  rfl

omit [DecidableEq I] [DecidableEq K] in
theorem jet_growth (N : X→Y→L[ℝ]X) (hN : ∀x, ‖N x‖≤1) (w : ℝ→S→X) (f : ℝ→S→Y)
    (a : ℝ) (n m : ℕ) {D C : ℝ} (hD : 0≤D) (_hC : 0≤C)
    (hN' : ∀x, ‖fderiv ℝ N x‖≤D*(1+‖x‖)^n)
    (hW : ∀p∈Icc a (a+1), ∀z, ‖w p z‖≤D*(1+‖z‖)^n ∧ ‖fderiv ℝ (w p) z‖≤D*(1+‖z‖)^n)
    (hF : ∀p∈Icc a (a+1), ∀z, ‖fderiv ℝ (f p) z‖≤C*(1+‖z‖)^m) :
    ∀p∈Icc a (a+1), ∀z, ‖jet N w f p z‖≤ (Fintype.card (K×I) * ((D+D*D)*C))*(1+‖z‖)^((n+n)+m) := by
  intro p hp z
  let r := 1+‖z‖
  have hr : 0≤r := by dsimp [r]; positivity
  have hr1 : 1≤r^n := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  have hn (T : Y→L[ℝ]X) : ‖T.adjoint‖=‖T‖ := (adjoint : (Y→L[ℝ]X)≃ₗᵢ[ℝ](X→L[ℝ]Y)).norm_map T
  have hw := hW p hp z
  have hdN (i : I) : ‖fderiv ℝ N z.1 (std i)‖≤D*r^n := by
    have hh := (fderiv ℝ N z.1).le_opNorm (std i)
    rw [(std (I:=I)).orthonormal.norm_eq_one i,mul_one] at hh
    exact (hh.trans (hN' z.1)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add_right (norm_fst_le z) 1) n) hD)
  have hax (i : I) : ‖ax N w p z i‖≤(D+D*D)*r^(n+n) := by
    let V := fderiv ℝ (w p) z (slot i)
    have hs : ‖slot i‖=1 := by simp [slot,Prod.norm_def,(std (I:=I)).orthonormal.norm_eq_one i]
    have hv := (fderiv ℝ (w p) z).le_opNorm (slot i)
    rw [hs,mul_one] at hv
    have h1 := (N z.1).adjoint.le_opNorm V
    rw [hn] at h1
    have h2 := (fderiv ℝ N z.1 (std i)).adjoint.le_opNorm (w p z)
    rw [hn] at h2
    have h1' : ‖(N z.1).adjoint V‖≤D*r^n := h1.trans ((mul_le_of_le_one_left (norm_nonneg _) (hN _)).trans (hv.trans hw.2))
    have h2' := h2.trans (mul_le_mul (hdN i) hw.1 (norm_nonneg _) (by positivity))
    have h3 : D*r^n≤D*r^n*r^n := le_mul_of_one_le_right (by positivity) hr1
    exact (norm_add_le _ _).trans ((add_le_add (h1'.trans h3) h2').trans_eq (by rw [pow_add]; ring))
  have hbo (i : I) : ‖bo f p z i‖≤C*r^m := by
    have hv := (fderiv ℝ (f p) z).le_opNorm ((0,std i):S)
    change ‖fderiv ℝ (f p) z ((0,std i):S)‖ ≤ C*(1+‖z‖)^m
    rw [show ‖((0,std i):S)‖=1 by simp [Prod.norm_def,(std (I:=I)).orthonormal.norm_eq_one i],mul_one] at hv
    exact hv.trans (hF p hp z)
  have hc (k : K×I) : ‖(ax N w p z k.2) k.1 * (bo f p z k.2) k.1‖≤((D+D*D)*C)*r^((n+n)+m) := by
    rw [norm_mul]
    have hL := (PiLp.norm_apply_le (ax N w p z k.2) k.1).trans (hax k.2)
    have hR := (PiLp.norm_apply_le (bo f p z k.2) k.1).trans (hbo k.2)
    exact (mul_le_mul hL hR (norm_nonneg _) (by positivity)).trans_eq (by rw [pow_add]; ring)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hc k).trans_eq ?_)
  simp [r,mul_assoc]
end
end ColdStartV13.VisitEasyRawJet
#print axioms ColdStartV13.VisitEasyRawJet.jet_meas
#print axioms ColdStartV13.VisitEasyRawJet.jet_eq
#print axioms ColdStartV13.VisitEasyRawJet.jet_growth

