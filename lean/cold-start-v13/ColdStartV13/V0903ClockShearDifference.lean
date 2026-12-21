import ColdStartV13.V0903ClockLowerPosition
import ColdStartV13.V0903ClockShearReassociate
import ColdStartV13.V0903TimeProjectedSign
import ColdStartV13.VisitPostChartComplementScore

/-! The left-associated Haar score on the physical PDE tape and the
right-associated lower old-mark regression coincide in every retained
(N−cY) test. Removing the last Gaussian normalization is justified
only because the tested direction leaves the exact O coordinate fixed. -/
namespace ColdStartV13.V0903ClockShearDifference
open Real MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open VisitArrayConditioning (Space)
open VisitComplementDensity (pairDensity stdDensity stdDensity_pos stdDensity_contDiff)
open VisitTerminalShearFibreScore (relativeJoint)
open V0903QuantitativeLowerScore (vector)
open V0903TimeProjectedSign (yinj ninj)
open V0903TimeScoreCoordinates (mark mark_apply)
open RelativeDeBruijn (logRatio)
open V0903ClockShearReassociate (right)
open scoped Gradient RealInnerProductSpace ENNReal
noncomputable section
variable {d:ℕ}
local notation "X" => Space d
local notation "B" => (X×X)×X
local notation "O" => X×(X×X)

/-- No mean-zero or likelihood gauge is taken outside its own derivative. -/
theorem skew (F:B→ℝ)(df:Differentiable ℝ F)(pf:∀z,0<F z)
    (k J:X→ℝ)(dj:Differentiable ℝ J)(ref:∀y,k y=exp (-J y))(z:B)(c:ℝ):
    let g:=pairDensity (E:=X) (pairDensity (E:=X) k)
    let K:=logRatio F g
    mark K ninj z-c • mark K yinj z=vector (F ∘ right.symm) J c (right z):=by
  intro g K
  let e:=right («X»:=X)
  let F':=F ∘ e.symm
  let V:=relativeJoint F' J
  let S:=snd ℝ (X×X) X
  let v:=fun x:X=>log (VisitPostChartComplementScore.c X)+log (stdDensity x)
  have dF':Differentiable ℝ F':=df.comp e.symm.toContinuousLinearEquiv.differentiable
  have dn:Differentiable ℝ (fun x:X=>‖x‖^2):=(contDiff_norm_sq (n:=1) ℝ).differentiable_one
  have dV:Differentiable ℝ V:=by
    unfold V relativeJoint
    exact ((dF'.log (fun y=>(pf _).ne')).add (dj.comp differentiable_fst)).add
      ((dn.comp (differentiable_fst.comp differentiable_snd)).const_mul _)
  have dv:Differentiable ℝ v:=((stdDensity_contDiff.log (fun x:X=>(stdDensity_pos x).ne')).differentiable (by norm_num)).const_add _
  have eq:K=(V ∘ e)-(v ∘ S):=by
    funext w
    rcases w with ⟨⟨y,n⟩,o⟩
    change log (F ((y,n),o))-log (k y*stdDensity n*stdDensity o)=
      log (F ((y,n),o))+J y+(1/2)*‖n‖^2-(log (VisitPostChartComplementScore.c X)+log (stdDensity o))
    rw [ref,log_mul (mul_pos (exp_pos _) (stdDensity_pos _)).ne' (stdDensity_pos _).ne',
      log_mul (exp_pos _).ne' (stdDensity_pos _).ne',log_exp,VisitPostChartComplementScore.log_std X n]
    ring
  have de:=((dV (e z)).hasFDerivAt.comp z e.toContinuousLinearEquiv.hasFDerivAt).sub
    ((dv (S z)).hasFDerivAt.comp z S.hasFDerivAt)
  have deriv:fderiv ℝ K z=(fderiv ℝ V (e z)).comp e.toContinuousLinearEquiv.toContinuousLinearMap-
      (fderiv ℝ v (S z)).comp S:=eq.symm ▸ de.fderiv
  apply ext_inner_right ℝ;intro q
  rw [inner_sub_left,real_inner_smul_left,mark_apply,mark_apply]
  change _=inner ℝ ((toDual ℝ X).symm ((fderiv ℝ V (e z)).comp _)) q
  rw [toDual_symm_apply,deriv]
  change (fderiv ℝ V (e z) (0,q,0)-fderiv ℝ v (S z) 0)-
    c*(fderiv ℝ V (e z) (q,0,0)-fderiv ℝ v (S z) 0)=fderiv ℝ V (e z) (-c • q,q,0)
  rw [map_zero,sub_zero,sub_zero]
  have h:((0,q,0):O)-c • ((q,0,0):O)=(-c • q,q,0):=by simp
  rw [←h,map_sub,map_smul]
  rfl

/-- Both actual coordinate names on the native lower entropy derivative. -/
theorem position (F:B→ℝ)(df:Differentiable ℝ F)(pf:∀z,0<F z)
    (k J:X→ℝ)(dj:Differentiable ℝ J)(ref:∀y,k y=exp (-J y))(z:B):
    let K:=logRatio F (pairDensity (E:=X) (pairDensity (E:=X) k))
    mark K yinj z=V0903ClockShearVector.spatial (F ∘ right.symm) (right z)+gradient J z.1.1:=by
  intro K
  have e₀:=skew F df pf k J dj ref z 0
  have e₁:=skew F df pf k J dj ref z 1
  simp only [zero_smul,sub_zero] at e₀
  simp only [one_smul] at e₁
  have h:=V0903ClockLowerPosition.difference (F ∘ right.symm) (df.comp (right («X»:=X)).symm.toContinuousLinearEquiv.differentiable)
    (fun y=>pf _) J dj (right z)
  rw [←e₀,←e₁] at h
  have er:(right z).1=z.1.1:=by rcases z with ⟨⟨y,n⟩,o⟩;rfl
  simpa only [K,sub_sub_cancel,er] using h

/-- A dimension-free square bound in the two row errors exactly as
they are paired against the time-dependent remainder. -/
theorem square {H:Type*}[NormedAddCommGroup H][NormedSpace ℝ H](u n x:H):
    ‖u-x‖^2+‖n-(1/2:ℝ) • x‖^2≤3*‖u‖^2+3*‖x‖^2+2*‖n-(1/2:ℝ) • u‖^2:=by
  let v:=n-(1/2:ℝ) • u
  have e:n-(1/2:ℝ) • x=v+(1/2:ℝ) • (u-x):=by dsimp only [v];rw [smul_sub];abel
  have a:‖u-x‖^2≤2*‖u‖^2+2*‖x‖^2:=by
    have h:=sq_le_sq₀ (norm_nonneg (u-x)) (add_nonneg (norm_nonneg u) (norm_nonneg x)) |>.2 (norm_sub_le _ _)
    nlinarith only [h,sq_nonneg (‖u‖-‖x‖)]
  have b:‖n-(1/2:ℝ) • x‖^2≤2*‖v‖^2+(1/2:ℝ)*‖u-x‖^2:=by
    rw [e]
    have t:=norm_add_le v ((1/2:ℝ) • (u-x))
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)] at t
    have h:=sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg v) (mul_nonneg (by norm_num) (norm_nonneg (u-x)))) |>.2 t
    nlinarith only [h,sq_nonneg (‖v‖-(1/2)*‖u-x‖)]
  nlinarith only [a,b]

/-- Both quadratic differences are integrated under the very same
physical full read. No independence between the marks is needed. -/
theorem energy {Z H:Type*}[MeasurableSpace Z][NormedAddCommGroup H][NormedSpace ℝ H][MeasurableSpace H][BorelSpace H][SecondCountableTopology H]
    (P:Measure Z)(u n x:Z→H)(mu:Measurable u)(mn:Measurable n):
    (∫⁻z,ENNReal.ofReal (‖u z-x z‖^2+‖n z-(1/2:ℝ) • x z‖^2) ∂P)≤
      3*(∫⁻z,ENNReal.ofReal (‖u z‖^2) ∂P)+3*(∫⁻z,ENNReal.ofReal (‖x z‖^2) ∂P)+
      2*(∫⁻z,ENNReal.ofReal (‖n z-(1/2:ℝ) • u z‖^2) ∂P):=by
  let U:=fun z=>ENNReal.ofReal (‖u z‖^2)
  let N:=fun z=>ENNReal.ofReal (‖n z-(1/2:ℝ) • u z‖^2)
  let X₁:=fun z=>ENNReal.ofReal (‖x z‖^2)
  have mU:Measurable U:=(mu.norm.pow_const 2).ennreal_ofReal
  have b(z:Z):ENNReal.ofReal (‖u z-x z‖^2+‖n z-(1/2:ℝ) • x z‖^2)≤3*U z+3*X₁ z+2*N z:=by
    apply (ENNReal.ofReal_le_ofReal (square (u z) (n z) (x z))).trans_eq
    let a:=‖u z‖^2
    let b₁:=‖x z‖^2
    let c:=‖n z-(1/2:ℝ) • u z‖^2
    have ba:0≤3*a:=mul_nonneg (by norm_num) (sq_nonneg _)
    have bb:0≤3*b₁:=mul_nonneg (by norm_num) (sq_nonneg _)
    have bc:0≤2*c:=mul_nonneg (by norm_num) (sq_nonneg _)
    change ENNReal.ofReal (3*a+3*b₁+2*c)=3*ENNReal.ofReal a+3*ENNReal.ofReal b₁+2*ENNReal.ofReal c
    rw [ENNReal.ofReal_add (add_nonneg ba bb) bc,ENNReal.ofReal_add ba bb]
    simp only [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3),ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat]
  apply (lintegral_mono b).trans_eq
  have sn:Measurable (fun z:Z=>(2:ℝ≥0∞)*N z):=measurable_const.mul ((mn.sub (mu.const_smul (1/2:ℝ))).norm.pow_const 2).ennreal_ofReal
  have su:Measurable (fun z:Z=>(3:ℝ≥0∞)*U z):=measurable_const.mul mU
  rw [lintegral_add_right (fun z:Z=>3*U z+3*X₁ z) sn,lintegral_add_left su (fun z:Z=>3*X₁ z),
    lintegral_const_mul' _ _ (by norm_num),lintegral_const_mul' _ _ (by norm_num),lintegral_const_mul' _ _ (by norm_num)]


end
end ColdStartV13.V0903ClockShearDifference
#assert_standard_axioms ColdStartV13.V0903ClockShearDifference.skew
#assert_standard_axioms ColdStartV13.V0903ClockShearDifference.position
#assert_standard_axioms ColdStartV13.V0903ClockShearDifference.square

#assert_standard_axioms ColdStartV13.V0903ClockShearDifference.energy
