import ColdStartV13.ClockTableHessian
namespace ColdStartV13.VisitFreshThirdCalculus
open scoped ContDiff NNReal
noncomputable section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
private theorem fd_dir {f : E→F} (v : E) {x : E} (hh : DifferentiableAt ℝ (fderiv ℝ f) x) (w : E) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x w = fderiv ℝ (fderiv ℝ f) x w v := by
  have h := hh.hasFDerivAt.clm_apply (hasFDerivAt_const (x:=x) v)
  rw [h.fderiv]; simp
private theorem fd_dir₂ {f : E→F} (u v : E) {x : E} (hh : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x) (w : E) :
    fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ f) y u v) x w = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x w u v := by
  have h := (hh.hasFDerivAt.clm_apply (hasFDerivAt_const (x:=x) u)).clm_apply (hasFDerivAt_const (x:=x) v)
  rw [h.fderiv]; simp
theorem second_chain {f : F→G} {g : E→F} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x u v : E) :
    fderiv ℝ (fderiv ℝ (f∘g)) x u v =
      fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x u) (fderiv ℝ g x v) +
        fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ g) x u v) := by
  have hdf := hf.differentiable (by norm_num : (2:ℕ∞ω)≠0)
  have hdg := hg.differentiable (by norm_num : (2:ℕ∞ω)≠0)
  have hd₂f := (hf.fderiv_right (m:=1) (by norm_num)).differentiable_one
  have hd₂g := (hg.fderiv_right (m:=1) (by norm_num)).differentiable_one
  have hd₂c := ((hf.comp hg).fderiv_right (m:=1) (by norm_num)).differentiable_one
  rw [←fd_dir v (hd₂c x) u]
  have he (y : E) : fderiv ℝ (f∘g) y v = fderiv ℝ f (g y) (fderiv ℝ g y v) := by
    rw [fderiv_comp _ (hdf _) (hdg _)]; rfl
  simp_rw [he]
  have h := (((hd₂f (g x)).hasFDerivAt.comp x (hdg x).hasFDerivAt).clm_apply
    ((hd₂g x).hasFDerivAt.clm_apply (hasFDerivAt_const (x:=x) v)))
  have hh := h.fderiv
  simp only [Function.comp_apply] at hh
  rw [hh];simp [add_comm]
theorem third_chain {f : F→G} {g : E→F} (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) (x w u v : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (f∘g))) x w u v =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x) (fderiv ℝ g x w) (fderiv ℝ g x u) (fderiv ℝ g x v) +
      fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ (fderiv ℝ g) x w u) (fderiv ℝ g x v) +
      fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x u) (fderiv ℝ (fderiv ℝ g) x w v) +
      fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x w) (fderiv ℝ (fderiv ℝ g) x u v) +
      fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x w u v) := by
  have hf₂ := hf.of_le (by norm_num : (2:ℕ∞ω)≤3)
  have hg₂ := hg.of_le (by norm_num : (2:ℕ∞ω)≤3)
  have hdg := hg₂.differentiable (by norm_num : (2:ℕ∞ω)≠0)
  have h₂f := hf.fderiv_right (m:=2) (by norm_num)
  have h₂g := hg.fderiv_right (m:=2) (by norm_num)
  have h₃f := (h₂f.fderiv_right (m:=1) (by norm_num)).differentiable_one
  have h₃g := (h₂g.fderiv_right (m:=1) (by norm_num)).differentiable_one
  have h₃c := (((hf.comp hg).fderiv_right (m:=2) (by norm_num)).fderiv_right (m:=1) (by norm_num)).differentiable_one
  rw [←fd_dir₂ u v (h₃c x) w]
  simp_rw [second_chain hf₂ hg₂]
  have hB := (h₃f (g x)).hasFDerivAt.comp x (hdg x).hasFDerivAt
  have hA := ((h₂f.differentiable (by norm_num : (2:ℕ∞ω)≠0)) (g x)).hasFDerivAt.comp x (hdg x).hasFDerivAt
  have hC := ((h₂g.differentiable (by norm_num : (2:ℕ∞ω)≠0)) x).hasFDerivAt
  have hD := (h₃g x).hasFDerivAt
  have h₁ := (hB.clm_apply (hC.clm_apply (hasFDerivAt_const (x:=x) u))).clm_apply
    (hC.clm_apply (hasFDerivAt_const (x:=x) v))
  have h₂ := hA.clm_apply ((hD.clm_apply (hasFDerivAt_const (x:=x) u)).clm_apply (hasFDerivAt_const (x:=x) v))
  have hh := (h₁.fun_add h₂).fderiv
  simp only [Function.comp_apply] at hh
  rw [hh]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,zero_apply,map_zero,
    zero_add]
  abel

private local instance {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedAddCommGroup (X→L[ℝ]Y) := ContinuousLinearMap.toNormedAddCommGroup
private local instance {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedSpace ℝ (X→L[ℝ]Y) := ContinuousLinearMap.toNormedSpace
private theorem bil {X' Y' Z' : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X']
      [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedAddCommGroup Z'] [NormedSpace ℝ Z']
      (M : X'→L[ℝ]Y'→L[ℝ]Z') (b : X') (c : Y') :
      ‖M b c‖ ≤ (‖M‖*‖b‖)*‖c‖ := ((M b).le_opNorm c).trans (mul_le_mul_of_nonneg_right (M.le_opNorm b) (norm_nonneg c))
private theorem tNorm {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
      (M : U→L[ℝ]U→L[ℝ]U→L[ℝ]V) (b c d : U) : ‖M b c d‖ ≤ ((‖M‖*‖b‖)*‖c‖)*‖d‖ :=
    ((M b c).le_opNorm d).trans (mul_le_mul_of_nonneg_right (bil M b c) (norm_nonneg _))

/-- Operator-norm third chain rule with the highest derivative of the inner
map isolated and charged with the true first derivative of the outer map. -/
theorem third_chain_bound {f : F→G} {g : E→F} (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) (x : E) :
    let A := fderiv ℝ f (g x)
    let B := fderiv ℝ (fderiv ℝ f) (g x)
    let C := fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)
    let X := fderiv ℝ g x
    let Y := fderiv ℝ (fderiv ℝ g) x
    let Z := fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (f∘g))) x‖ ≤ ‖A‖*‖Z‖+3*‖B‖*‖X‖*‖Y‖+‖C‖*‖X‖^3 := by
  intro A B C X Y Z
  let K := ‖A‖*‖Z‖+3*‖B‖*‖X‖*‖Y‖+‖C‖*‖X‖^3
  have hk : 0≤K := by dsimp [K]; positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hk
  intro w
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hk (norm_nonneg w))
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [third_chain hf hg]
  have hY (b c : E) : ‖Y b c‖ ≤ (‖Y‖*‖b‖)*‖c‖ := bil Y b c
  have hC := tNorm C (X w) (X u) (X v)
  have hB₁ := bil B (Y w u) (X v)
  have hB₂ := bil B (X u) (Y w v)
  have hB₃ := bil B (X w) (Y u v)
  have hA := (A.le_opNorm (Z w u v)).trans (mul_le_mul_of_nonneg_left (tNorm Z w u v) (norm_nonneg _))
  change ‖C (X w) (X u) (X v)+ B (Y w u) (X v) + B (X u) (Y w v) + B (X w) (Y u v) + A (Z w u v)‖ ≤ _
  calc
    _ ≤ ‖C (X w) (X u) (X v)‖+ ‖B (Y w u) (X v)‖ + ‖B (X u) (Y w v)‖ + ‖B (X w) (Y u v)‖ + ‖A (Z w u v)‖ := by
      calc _ ≤ _ := norm_add_le .. 
           _ ≤ _ := by gcongr 1; exact (norm_add_le ..).trans (add_le_add (norm_add_le .. |>.trans (add_le_add (norm_add_le ..) le_rfl)) le_rfl)
    _ ≤ (((‖C‖*(‖X‖*‖w‖))*(‖X‖*‖u‖))*(‖X‖*‖v‖)) +
         (‖B‖*((‖Y‖*‖w‖)*‖u‖))*(‖X‖*‖v‖) + (‖B‖*(‖X‖*‖u‖))*((‖Y‖*‖w‖)*‖v‖) +
         (‖B‖*(‖X‖*‖w‖))*((‖Y‖*‖u‖)*‖v‖) + ‖A‖*(((‖Z‖*‖w‖)*‖u‖)*‖v‖) := by
      apply add_le_add _ hA
      apply add_le_add _ (hB₃.trans ?_)
      · apply add_le_add _ (hB₂.trans ?_)
        · apply add_le_add (hC.trans ?_) (hB₁.trans ?_)
          · gcongr <;> apply X.le_opNorm
          · gcongr <;> first | apply X.le_opNorm | apply hY
        · gcongr <;> first | apply X.le_opNorm | apply hY
      · gcongr <;> first | apply X.le_opNorm | apply hY
    _ = _ := by dsimp only [K]; ring

theorem second_norm (f : E→F) (x : E) : ‖fderiv ℝ (fderiv ℝ f) x‖=‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [←norm_iteratedFDeriv_one (fderiv ℝ f),norm_iteratedFDeriv_fderiv]
theorem third_norm (f : E→F) (x : E) : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖=‖iteratedFDeriv ℝ 3 f x‖ := by
  rw [second_norm,norm_iteratedFDeriv_fderiv]
theorem third_linear_zero (A : E →L[ℝ] F) (x : E) : iteratedFDeriv ℝ 3 (⇑A) x = 0 := by
  apply norm_eq_zero.mp
  rw [←norm_iteratedFDeriv_fderiv (n:=2),show fderiv ℝ (⇑A) = fun _ => A from funext (fun _ => A.hasFDerivAt.fderiv),iteratedFDeriv_succ_const 1 A]
  exact norm_zero
theorem third_norm_composition {f : F→G} {g : E→F} (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) (x : E) :
    ‖iteratedFDeriv ℝ 3 (f∘g) x‖ ≤ ‖fderiv ℝ f (g x)‖*‖iteratedFDeriv ℝ 3 g x‖ +
      3*‖iteratedFDeriv ℝ 2 f (g x)‖*‖fderiv ℝ g x‖*‖iteratedFDeriv ℝ 2 g x‖ +
        ‖iteratedFDeriv ℝ 3 f (g x)‖*‖fderiv ℝ g x‖^3 := by
  simpa only [third_norm,second_norm,norm_iteratedFDeriv_fderiv] using third_chain_bound hf hg x
/-- Pointwise inversion of the third-jet inequality for the genuine
nonlinear residual Y=d+F(Y). No a-priori bound on Y''' or sup over Y''' is
assumed, and no higher derivative of F than third appears. -/
theorem third_fixed_point {f Y : E→E} (hf : ContDiff ℝ 3 f) (hY : ContDiff ℝ 3 Y)
    (he : ∀ d, Y d = d+f (Y d)) (x : E) (h1 : ‖fderiv ℝ f (Y x)‖≤1/2) :
    ‖iteratedFDeriv ℝ 3 Y x‖ ≤
    2*(3*‖iteratedFDeriv ℝ 2 f (Y x)‖*‖fderiv ℝ Y x‖*‖iteratedFDeriv ℝ 2 Y x‖+
       ‖iteratedFDeriv ℝ 3 f (Y x)‖*‖fderiv ℝ Y x‖^3) := by
  let L := ContinuousLinearMap.id ℝ E
  have hcomp := hf.comp hY
  have he' : Y = (L : E→E)+(f∘Y) := funext he
  have h : iteratedFDeriv ℝ 3 Y x = iteratedFDeriv ℝ 3 (f∘Y) x := by
    calc _ = iteratedFDeriv ℝ 3 ((L:E→E)+(f∘Y)) x := congrArg (fun Q => iteratedFDeriv ℝ 3 Q x) he'
         _ = _ := by rw [iteratedFDeriv_add_apply L.contDiff.contDiffAt hcomp.contDiffAt,third_linear_zero,zero_add]
  have h' := third_norm_composition hf hY x
  rw [←h] at h'
  have hthird := mul_le_mul_of_nonneg_right h1 (norm_nonneg (iteratedFDeriv ℝ 3 Y x))
  linarith

#print axioms third_fixed_point
end
end ColdStartV13.VisitFreshThirdCalculus