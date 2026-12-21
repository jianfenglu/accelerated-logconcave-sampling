import ColdStartV13.VisitMatrixKlein

/-! The exact positive-semidefinite leaf Hessian square used in §6.5.
The mixed center term is kept separate from the score itself. -/
namespace ColdStartV13.VisitMeanForceHessianSquare
open InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitMatrixKlein
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem energy_norm (H:E→L[ℝ]E) (hS:H.IsSymmetric)
    (hPos:∀x,0 ≤ inner ℝ x (H x)) {a:ℝ}
    (hUp:∀x,inner ℝ x (H x)≤a*‖x‖^2) (x:E):
    ‖H x‖^2≤a*inner ℝ x (H x):=by
  let R:=spectralRoot H hS
  have hA:R.adjoint=R:=spectralRoot_adjoint H hS
  have hSq:R.comp R=H:=spectralRoot_square H hS hPos
  have hRx (y:E):R (R y)=H y:=
    congrArg (fun A:E→L[ℝ]E=>A y) hSq
  have hRNorm (y:E):‖R y‖^2=inner ℝ y (H y):=by
    rw [←real_inner_self_eq_norm_sq,←R.adjoint_inner_right,hA,hRx]
  calc
    ‖H x‖^2 = ‖R (R x)‖^2 := congrArg (fun v : E => ‖v‖^2) (hRx x).symm
    _ = inner ℝ (R x) (H (R x)) := hRNorm (R x)
    _ ≤ a*‖R x‖^2 := hUp (R x)
    _ = a*inner ℝ x (H x) := congrArg (a*·) (hRNorm x)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem add_four (f g u v:E):
    ‖(f+g)+(u+v)‖^2≤4*(‖f‖^2+‖g‖^2+‖u‖^2+‖v‖^2):=by
  have hPair (x y:E):‖x+y‖^2≤2*(‖x‖^2+‖y‖^2):=by
    have h0:0≤‖x‖+‖y‖:=by positivity
    have h1:‖x+y‖^2≤(‖x‖+‖y‖)^2:=
      (sq_le_sq₀ (norm_nonneg _) h0).2 (norm_add_le x y)
    nlinarith [sq_nonneg (‖x‖-‖y‖)]
  linarith [hPair (f+g) (u+v),hPair f g,hPair u v]

/-- Price precisely the summed true velocity `(ξ I+H)(t z+W)`.
Only the visible t²-weighted Hessian contribution is used for t z;
the other directional contribution consumes the routed stack square. -/
theorem velocity (H:E→L[ℝ]E) (hS:H.IsSymmetric)
    (hPos:∀x,0 ≤ inner ℝ x (H x)) {a ξ t c J:ℝ}
    (ha:0≤a) (ha₁:a≤1) (hξ:0≤ξ) (hξ₁:ξ≤1) (ht:|t|≤1)
    (hUp:∀x,inner ℝ x (H x)≤a*‖x‖^2)
    (z W:E)
    (hT:t^2*inner ℝ z (H z)≤J) (hW:‖W‖^2≤c*a*J):
    ‖ξ • (t • z+W)+H (t • z+W)‖^2≤4*(ξ^2*‖z‖^2+(1+2*c)*a*J):=by
  simp only [smul_add,map_add,map_smul]
  have hFour:=add_four (ξ • t • z) (ξ • W) (t • H z) (H W)
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hFour
  have hts:t^2≤1:=by
    simpa only [sq_abs,one_pow] using (sq_le_sq₀ (abs_nonneg t) zero_le_one).2 ht
  have hξs:ξ^2≤1:=by simpa only [one_pow] using (sq_le_sq₀ hξ zero_le_one).2 hξ₁
  have has:a*a≤1:=by nlinarith [mul_le_mul ha₁ ha₁ ha zero_le_one]
  have hL₁:ξ^2*(t^2*‖z‖^2)≤ξ^2*‖z‖^2:=mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hts (sq_nonneg _)).trans_eq (one_mul _)) (sq_nonneg _)
  have hL₂:ξ^2*‖W‖^2≤c*a*J:=(mul_le_mul_of_nonneg_right hξs (sq_nonneg _)).trans
    ((one_mul _).le.trans hW)
  have hL₃:t^2*‖H z‖^2≤a*J:=by
    calc
      _ ≤ t^2*(a*inner ℝ z (H z)):=mul_le_mul_of_nonneg_left (energy_norm H hS hPos hUp z) (sq_nonneg _)
      _ = a*(t^2*inner ℝ z (H z)):=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_left hT ha
  have hL₄:‖H W‖^2≤c*a*J:=by
    calc
      _ ≤ a*inner ℝ W (H W):=energy_norm H hS hPos hUp W
      _ ≤ a*(a*‖W‖^2):=mul_le_mul_of_nonneg_left (hUp W) ha
      _ = (a*a)*‖W‖^2:=by ring
      _ ≤ 1*‖W‖^2:=mul_le_mul_of_nonneg_right has (sq_nonneg _)
      _ ≤ _:=by simpa only [one_mul] using hW
  nlinarith

end
end ColdStartV13.VisitMeanForceHessianSquare
#print axioms ColdStartV13.VisitMeanForceHessianSquare.energy_norm
#print axioms ColdStartV13.VisitMeanForceHessianSquare.velocity
