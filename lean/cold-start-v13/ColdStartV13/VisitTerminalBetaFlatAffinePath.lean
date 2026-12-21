import ColdStartV13.VisitTerminalBetaFlatAffineReadEq
import ColdStartV13.VisitTerminalBetaFlatWeakMark

namespace ColdStartV13.VisitTerminalBetaFlatAffinePath
open Real ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitTerminalComplementLift (vec lift lift_inner)
open ColdStartV13.VisitTerminalBetaFlatWeakFrame (Tape Obs line read line_apply)
open ColdStartV13.VisitTerminalBetaFlatWeakMark (lift_sub_smul)
open ColdStartV13.VisitTerminalBetaReadVelocity (row row_derivative)
open ColdStartV13.VisitTerminalBetaRowNormal (betaPath betaSpeed derivative)
open ColdStartV13.VisitTerminalBetaGaussianJet (center centerDeriv var)
noncomputable section

variable {I J Y : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem adjoint_sub_smul (e d₀ : vec I) (r : ℝ) (x : vec (I×J)) :
    (lift (J:=J) (e-r • d₀)).adjoint x=
      (lift (J:=J) e).adjoint x-r • (lift (J:=J) d₀).adjoint x := by
  apply ext_inner_left ℝ
  intro q
  have h (u : vec I) :
      inner ℝ q ((lift (J:=J) u).adjoint x)=inner ℝ (lift u q) x :=
    (lift (J:=J) u).adjoint_inner_right q x
  rw [inner_sub_right,real_inner_smul_right,h (e-r • d₀),h e,h d₀,
    lift_sub_smul,inner_sub_left,real_inner_smul_left]

theorem variance_eq (e d₀ : vec I) (b χ : ℝ)
    (he : inner ℝ e e=1) (hd : inner ℝ d₀ d₀=χ) (hE : inner ℝ e d₀=0) :
    var χ b=1-inner ℝ (row e d₀ b) (row e d₀ b) := by
  have hD : inner ℝ d₀ e=0 := (real_inner_comm e d₀).trans hE
  dsimp only [var,row]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    he,hd,hE,hD]
  ring

/-- The exact flattened native law and compact weak tests use the same
beta trajectory. Differentiate it directly as an affine observation
of its two fixed linear reads and the fresh Gaussian. -/
theorem derivative_actual (n e d₀ : vec I) (χ : ℝ) {b : ℝ} (hb : b≠0)
    (he : inner ℝ e e=1) (hd : inner ℝ d₀ d₀=χ) (hE : inner ℝ e d₀=0)
    (hv : 0<var χ b) (x : Tape Y I J) :
    HasDerivAt (fun t=>read n (betaPath e d₀ t) x)
      ((0,0),line (betaSpeed e d₀ b) x) b := by
  let z := ((lift (J:=J) e).adjoint x.1.2,(lift (J:=J) d₀).adjoint x.1.2)
  have hC : HasDerivAt (center z) (centerDeriv z b) b := row_derivative z.1 z.2 hb
  have hV : 0<1-inner ℝ (row e d₀ b) (row e d₀ b) :=
    (variance_eq e d₀ b χ he hd hE) ▸ hv
  have hG : HasDerivAt (fun t=>sqrt (var χ t)) (betaSpeed e d₀ b).2 b := by
    let P := ContinuousLinearMap.snd ℝ (vec I) ℝ
    have hS : HasDerivAt (fun t : ℝ=>sqrt (1-inner ℝ (row e d₀ t) (row e d₀ t)))
        (betaSpeed e d₀ b).2 b :=
      P.hasFDerivAt.comp_hasDerivAt b (derivative e d₀ hb hV)
    apply hS.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun t=>congrArg sqrt (variance_eq e d₀ t χ he hd hE))
  have hO := hC.add (hG.smul_const x.2)
  have hD : centerDeriv z b=(lift (J:=J) (betaSpeed e d₀ b).1).adjoint x.1.2 :=
    (adjoint_sub_smul e d₀ (1+(b^2)⁻¹) x.1.2).symm
  rw [hD] at hO
  have hJ := (hasDerivAt_const (x:=b) (c:=(x.1.1,(lift n).adjoint x.1.2))).prodMk hO
  apply hJ.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun t=>
    VisitTerminalBetaFlatAffineReadEq.actual n e d₀ t χ he hd hE x)

/-- Qualitative raw-speed bound for the dominated compact test on
the same flat physical euclidean bank. -/
theorem cost (r : vec I×ℝ) (x : Tape Y I J) :
    ‖line r x‖≤(‖r.1‖+|r.2|)*‖x‖ := by
  have hA : ‖x.1.2‖≤‖x‖ := by
    rw [Prod.norm_def,Prod.norm_def]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hG : ‖x.2‖≤‖x‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  let L := lift (J:=J) r.1
  have hL : ‖L‖≤‖r.1‖ := by
    apply L.opNorm_le_bound (norm_nonneg _)
    intro v
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    rw [mul_pow,←real_inner_self_eq_norm_sq (L v),←real_inner_self_eq_norm_sq r.1,
      ←real_inner_self_eq_norm_sq v]
    exact le_of_eq (lift_inner r.1 r.1 v v)
  have hJ : ‖L.adjoint‖≤‖r.1‖ :=
    (ContinuousLinearMap.adjoint.norm_map L).trans_le hL
  rw [line_apply]
  calc
    _≤‖L.adjoint x.1.2‖+‖r.2 • x.2‖ := norm_add_le _ _
    _≤‖r.1‖*‖x‖+ |r.2| * ‖x‖ := by
      rw [norm_smul,Real.norm_eq_abs]
      exact add_le_add ((L.adjoint.le_opNorm _).trans
        (mul_le_mul hJ hA (norm_nonneg _) (norm_nonneg _)))
        (mul_le_mul_of_nonneg_left hG (abs_nonneg _))
    _=_ := by ring

end
end ColdStartV13.VisitTerminalBetaFlatAffinePath
#print axioms ColdStartV13.VisitTerminalBetaFlatAffinePath.derivative_actual
