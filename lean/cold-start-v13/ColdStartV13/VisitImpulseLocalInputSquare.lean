import ColdStartV13.VisitImpulseLocalAxisCovariance
/-! Dimension-free Hessian price for the full Euclidean norm of the
literal g² Q V_G; each Hessian column is the exact adjoint test. -/
namespace ColdStartV13.VisitImpulseLocalInputSquare
open MeasureTheory ProbabilityTheory InnerProductSpace Finset Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.GibbsCurvature
open ColdStartV13.GaussianConvolution ColdStartV13.VisitCoefficientZeroSkewOrbit ColdStartV13.ForceMixing
open ColdStartV13.VisitImpulseLocalAxisCovariance
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)

theorem physical (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E)
    (Q:E→L[ℝ]E) (g:ℝ):
    let μ:=gibbs (scaledPotential C.U C.a)
    let basis:=stdOrthonormalBasis ℝ E
    let VG:=fun w:E=>(1/2:ℝ) • driftV C x hr hr1 w
    let B:=fun w:E=>‖g^2 • Q (VG w)‖^2
    Integrable B (stdGaussian E) ∧
      (∫w,B w ∂stdGaussian E)≤
        (g^4/4)*(C.a*r^2)*∑k:Fin (Module.finrank ℝ E),smoothHessian μ r x (Q.adjoint (basis k)) (Q.adjoint (basis k)):=by
  intro μ basis VG B
  let γ:=stdGaussian E
  let t:ℝ:=g^2/2
  let A:=fun k (w:E)=>inner ℝ (Q.adjoint (basis k)) (driftV C x hr hr1 w)
  let HS:=fun k:Fin (Module.finrank ℝ E)=>smoothHessian μ r x (Q.adjoint (basis k)) (Q.adjoint (basis k))
  have hA(k:Fin (Module.finrank ℝ E)):MemLp (A k) 2 γ ∧ (∫w,(A k w)^2 ∂γ)≤(C.a*r^2)*HS k:=
    input_actual C hr hr1 x (Q.adjoint (basis k))
  have hI(k:Fin (Module.finrank ℝ E)):Integrable (fun w=>(A k w)^2) γ:=by
    have hi:Integrable (fun w=>‖A k w‖^2) γ:=
      (memLp_two_iff_integrable_sq_norm (hA k).1.aestronglyMeasurable).mp (hA k).1
    simpa only [Real.norm_eq_abs,sq_abs] using hi
  have scalar(k:Fin (Module.finrank ℝ E))(w:E):
      inner ℝ (basis k) (Q (driftV C x hr hr1 w))=A k w:=
    (Q.adjoint_inner_left (driftV C x hr hr1 w) (basis k)).symm
  have eq:B=fun w=>t^2*(∑k:Fin (Module.finrank ℝ E),(A k w)^2):=by
    funext w
    have hw:g^2 • Q (VG w)=t • Q (driftV C x hr hr1 w):=by
      simp only [VG,map_smul,smul_smul,t,div_eq_mul_inv]
      ring_nf
    rw [show B w=‖g^2 • Q (VG w)‖^2 from rfl,hw,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    rw [←basis.sum_sq_inner_right (Q (driftV C x hr hr1 w))]
    simp only [scalar]
  refine ⟨?_,?_⟩
  · rw [eq]
    exact (integrable_finsetSum _ (fun k _=>hI k)).const_mul _
  · rw [eq,integral_const_mul,integral_finsetSum _ (fun k _=>hI k)]
    have hT:t^2=g^4/4:=by unfold t;ring
    calc
      _≤t^2*(∑k:Fin (Module.finrank ℝ E),(C.a*r^2)*HS k):=mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun k _=>(hA k).2)) (sq_nonneg _)
      _=_:=by
        rw [←Finset.mul_sum,hT]
        simp only [HS]
        ring
end
end ColdStartV13.VisitImpulseLocalInputSquare
#print axioms ColdStartV13.VisitImpulseLocalInputSquare.physical

