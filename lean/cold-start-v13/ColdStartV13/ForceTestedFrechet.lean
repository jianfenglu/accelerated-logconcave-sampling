import ColdStartV13.ForceCumulantPullback
import ColdStartV13.AppellTestedSlot
import ColdStartV13.ForceMixing

/-!
# The anisotropic tested-slot bound for the genuine Fréchet force jet

The actual cumulant coefficient linear in its first block is exactly
the mixed Appell second moment. This ties the sharper Hessian-normalized
score test to the same full Fréchet tensor as the split estimate.
-/

namespace ColdStartV13.ForceTestedFrechet

open ColdStartV13.GaussianSobolev ColdStartV13.GaussianConvolution
open ColdStartV13.AppellCoefficients ColdStartV13.CumulantMajorant
open ColdStartV13.CumulantAnalytic ColdStartV13.CumulantTensorCanonical
open ColdStartV13.AppellDirectional ColdStartV13.AppellTestedSlot
open ColdStartV13.ForceCumulantPullback ColdStartV13.JointPoincare ColdStartV13.GibbsCurvature
open MeasureTheory ProbabilityTheory Finset InnerProductSpace
open scoped ContDiff

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem frechetSplit_symm (f : V ι → ℝ) (hf : AnalyticAt ℝ f 0) (m n : ℕ) :
    GroupSymmetric (frechetSplit f m n) := by
  intro σ τ i j
  let e : Equiv.Perm (Fin (m+n)) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr σ τ).trans finSumFinEquiv)
  have he : Fin.append (fun l => basisDir ((i ∘ σ) l)) (fun k => basisDir ((j ∘ τ) k)) =
      (Fin.append (fun l => basisDir (i l)) (fun k => basisDir (j k))) ∘ e := by
    funext l
    refine Fin.addCases (fun h => ?_) (fun h => ?_) l
    · simp [e]
    · simp [e]
  unfold frechetSplit
  rw [he]
  exact (hf.contDiffAt.iteratedFDeriv_comp_perm _ _)

private theorem basisDir_sum (u : V ι) : (∑ j, (u j) • basisDir j) = u := by
  apply PiLp.ext
  intro j
  change (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) j) (∑ i, u i • basisDir i) = u j
  rw [map_sum,sum_eq_single j]
  · simp [basisDir,EuclideanSpace.single]
  · intro i _ hi
    simp [basisDir,EuclideanSpace.single,Ne.symm hi]
  · simp


omit [Fintype ι] [DecidableEq ι] in
private theorem wordPower_prod (x : ι → ℝ) (n : ℕ) (u : Fin n → ι) :
    (wordIndex n u).prod (fun i j => (x i)^j) = ∏ i, x (u i) := by
  classical
  induction n with
  | zero => simp [wordIndex]
  | succ n ih =>
    have h₁ := Finsupp.prod_single_index (a := u 0) (b := (1:ℕ))
      (h := fun i k => (x i)^k) (pow_zero _)
    rw [wordIndex, Finsupp.prod_add_index (fun _ _ => pow_zero _) (fun _ _ _ _ => pow_add ..),
      h₁,pow_one,ih,Fin.prod_univ_succ]
    rfl

private theorem frechetSplit_diag (f : V ι → ℝ) (m n : ℕ) (u v : V ι) :
    evalDirections u v (tensorPoly m n (frechetSplit f m n)) =
      iteratedFDeriv ℝ (m+n) f 0 (Fin.append (fun _ : Fin m => u) (fun _ : Fin n => v)) := by
  classical
  let w := Fin.append (fun _ : Fin m => u) (fun _ : Fin n => v)
  let D := iteratedFDeriv ℝ (m+n) f 0
  have hsum : (fun i => ∑ j, (w i j) • basisDir j) = w := funext fun i => basisDir_sum (w i)
  have hD := D.map_sum (fun i j => (w i j) • basisDir j)
  rw [hsum] at hD
  change _ = D w
  rw [hD]
  unfold tensorPoly evalDirections
  simp only [map_sum,MvPolynomial.eval_monomial,← Finsupp.sumElim_eq_add,Finsupp.prod_sumElim]
  let e : ((Fin m → ι) × (Fin n → ι)) ≃ (Fin (m+n) → ι) :=
    { toFun := fun ij => Fin.append ij.1 ij.2
      invFun := fun w' => (fun i => w' (Fin.castAdd n i),fun j => w' (Fin.natAdd m j))
      left_inv := by intro ij; simp
      right_inv := by intro p; funext i; refine Fin.addCases (fun _ => by simp) (fun _ => by simp) i }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [ContinuousMultilinearMap.map_smul_univ,Fin.prod_univ_add]
  change frechetSplit f m n i j * ((wordIndex m i).prod (fun k p => (u k)^p)*
    (wordIndex n j).prod (fun k p => (v k)^p)) =
    ((∏ k : Fin m, w (Fin.castAdd n k) (e (i,j) (Fin.castAdd n k)))*
      (∏ k : Fin n, w (Fin.natAdd m k) (e (i,j) (Fin.natAdd m k)))) •
      D (fun l => basisDir (e (i,j) l))
  rw [wordPower_prod,wordPower_prod]
  have hEq : (fun l => basisDir (e (i,j) l)) = Fin.append (fun l => basisDir (i l)) (fun k => basisDir (j k)) := by
    funext l
    refine Fin.addCases (fun k => ?_) (fun k => ?_) l <;> simp [e]
  rw [hEq]
  simp only [w,e,Equiv.coe_fn_mk,Fin.append_left,Fin.append_right,smul_eq_mul,frechetSplit,D]
  ring


omit [DecidableEq ι] in
private theorem logMgfTwo_eq_vectorLog (p : Measure (V ι)) (u v : V ι) (s t : ℝ) :
    Real.log (mgfTwo p u v s t) = vectorLogMgf p (s • u+t • v) := by
  unfold vectorLogMgf vectorMoment mgfTwo
  change Real.log (∫ z, Real.exp (s*inner ℝ u z+t*inner ℝ v z) ∂p) =
    Real.log (∫ z, 1*Real.exp (inner ℝ z (s • u+t • v)) ∂p)
  simp only [one_mul,inner_add_right,inner_smul_right]
  simp_rw [real_inner_comm u,real_inner_comm v]

omit [DecidableEq ι] in
private theorem tensorPoly_scale {m n : ℕ} (c : ℝ) (A : SplitTensor ι m n) :
    tensorPoly m n (fun i j => c*A i j) = c • tensorPoly m n A := by
  simp only [tensorPoly,Finset.smul_sum,MvPolynomial.smul_monomial,smul_eq_mul]

omit [DecidableEq ι] in
private theorem appMoment_groupSymmetric (p : Measure (V ι)) (m n : ℕ) : GroupSymmetric (appMoment p m n) := by
  intro σ τ i j
  simp only [appMoment_eq_coefficient,wordWeight,wordIndex_permute]

omit [DecidableEq ι] in
private theorem mixedPolynomialSeries_full_const (p : Measure (V ι)) :
    PowerSeries.constantCoeff (1+mixedPolynomialSeries p) = 1 := by
  rw [map_add,map_one]
  suffices PowerSeries.constantCoeff (mixedPolynomialSeries p) = 0 by rw [this,add_zero]
  apply PowerSeries.ext
  intro j
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  change bicoeff (mixedPolynomialSeries p) 0 j = _
  simp [bicoeff,mixedPolynomialSeries]

omit [DecidableEq ι] in
private theorem first_bicoeff_logOf (p : Measure (V ι)) {n : ℕ} (hn : 0<n) :
    bicoeff (PowerSeries.logOf (1+mixedPolynomialSeries p)) 1 n = tensorPoly 1 n (appMoment p 1 n) := by
  unfold bicoeff
  rw [logOf_one_coeff _ (mixedPolynomialSeries_full_const p),map_add,
    PowerSeries.coeff_one,ite_eq_right (by decide : ¬(1:ℕ)=0),zero_add]
  simp [mixedPolynomialSeries,(Nat.ne_of_gt hn)]

/-- Exact equality of the actual Fréchet coordinate matrix with the
normalized mixed Appell moment when one group has only one slot. -/
theorem jointLaw_frechet_one_block_appell (μ : Measure (V ι)) [IsProbabilityMeasure μ]
    (F : V ι → ℝ) {a : NNReal} (ha : 0 < a) (hF : ContDiff ℝ 1 F) (hL : LipschitzWith a (fderiv ℝ F))
    {r : ℝ} (hr : 0 < r) (y : V ι) {n : ℕ} (hn : 0<n) :
    let p := jointLaw μ r y F a
    frechetSplit (vectorLogMgf p) 1 n = fun i j => (n.factorial : ℝ)*appMoment p 1 n i j := by
  intro p
  let : IsProbabilityMeasure p := jointLaw_isProbability μ r y F a hF hL
  have hE : HasRadialEnvelopes p := fun k _ hR => jointLaw_integrable_norm_exp μ F ha hL hr y k hR
  apply symmetric_diagonal_unique (frechetSplit_symm _ (vectorLogMgf_analytic p hE 0) 1 n)
  · intro σ τ i j
    exact congrArg (fun z : ℝ => (n.factorial : ℝ)*z) (appMoment_groupSymmetric p 1 n σ τ i j)
  · intro u v
    rw [tensorPoly_scale,show evalDirections u v ((n.factorial : ℝ) • tensorPoly 1 n (appMoment p 1 n)) =
      (n.factorial : ℝ)*evalDirections u v (tensorPoly 1 n (appMoment p 1 n)) by
      simp [evalDirections,MvPolynomial.smul_eq_C_mul]]
    rw [frechetSplit_diag,← iteratedDeriv_twoDirections_frechet
      (vectorLogMgf_smooth p hE) (vectorLogMgf_analytic p hE)]
    simp_rw [← logMgfTwo_eq_vectorLog]
    have h := jointLaw_appell_log_actual μ F ha hF hL hr y u v (by decide : (0:ℕ)<1) hn
    change evalDirections u v (bicoeff (PowerSeries.logOf (1+mixedPolynomialSeries p)) 1 n) = _ at h
    rw [← first_bicoeff_logOf p hn,h,Nat.factorial_one,Nat.cast_one,one_mul,mul_comm (n.factorial : ℝ),
      div_mul_cancel₀ _ (by positivity)]

private theorem oneSlot_basis_expand (f : V ι → ℝ) (u : V ι) (n : ℕ) (j : Fin n → ι) :
    iteratedFDeriv ℝ (1+n) f 0 (Fin.append (fun _ : Fin 1 => u) (fun k => basisDir (j k))) =
      ∑ i : Fin 1 → ι, u (i 0)*frechetSplit f 1 n i j := by
  classical
  let D := iteratedFDeriv ℝ (1+n) f 0
  let v := fun k => basisDir (j k)
  let w := Fin.append (fun _ : Fin 1 => u) v
  let k₀ := Fin.castAdd n (0:Fin 1)
  let L := D.toContinuousLinearMap w k₀
  have he (b : V ι) : Function.update w k₀ b = Fin.append (fun _ : Fin 1 => b) v := by
    funext l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · rw [Subsingleton.elim i 0]
      simp [k₀]
    · rw [Function.update_of_ne]
      · simp [w]
      · intro h
        have hp := congrArg Fin.val h
        simp [k₀] at hp
  have hL (b : V ι) : L b = D (Fin.append (fun _ : Fin 1 => b) v) := by
    change D (Function.update w k₀ b) = _
    rw [he]
  let e : ι ≃ (Fin 1 → ι) :=
    { toFun := fun x _ => x
      invFun := fun x => x 0
      left_inv := fun _ => rfl
      right_inv := fun x => funext (fun k => congrArg x (Subsingleton.elim 0 k)) }
  change D (Fin.append (fun _ : Fin 1 => u) v) = _
  rw [← hL,show L u = L (∑ j, u j • basisDir j) from congrArg L (basisDir_sum u).symm,
    map_sum,← Fintype.sum_equiv e _ _ (fun _ => rfl)]
  apply sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,hL]
  rfl

/-- Pairing an actual Fréchet cumulant with a tested first vector and
an arbitrary coefficient tensor on all other slots equals the
previously verified normalized Appell contraction, times the factorial.
This is not a rank-one restriction on the remaining tensor. -/
theorem jointLaw_tested_frechet_eq_moment (μ : Measure (V ι)) [IsProbabilityMeasure μ]
    (F : V ι → ℝ) {a : NNReal} (ha : 0 < a) (hF : ContDiff ℝ 1 F) (hL : LipschitzWith a (fderiv ℝ F))
    {r : ℝ} (hr : 0 < r) (y : V ι) (u : V (Sum ι ι)) {n : ℕ} (hn : 0<n)
    (T : (Fin n → Sum ι ι) → ℝ) :
    let p := jointLaw μ r y F a
    (∑ j, T j * iteratedFDeriv ℝ (1+n) (vectorLogMgf p) 0
      (Fin.append (fun _ : Fin 1 => u) (fun k => basisDir (j k)))) =
      (n.factorial : ℝ)*∫ z, contract p 1 (fun i => u (i 0)) z * contract p n T z ∂p := by
  intro p
  have hq := jointLaw_polynomialMoments μ hr y F a hF hL
  simp_rw [oneSlot_basis_expand,show frechetSplit (vectorLogMgf p) 1 n = _ from
    jointLaw_frechet_one_block_appell μ F ha hF hL hr y hn]
  rw [← appMoment_pair_eq p hq]
  simp only [action,mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

omit [DecidableEq ι] in
private theorem prior_scaled_fderiv (U : V ι → ℝ) (hU : Differentiable ℝ U) (a : ℝ)
    (x : V ι) :
    fderiv ℝ (scaledPotential U a) x = Real.sqrt a • fderiv ℝ U (Real.sqrt a • x) := by
  have h := (hU (Real.sqrt a • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).const_smul (Real.sqrt a))
  convert h.fderiv using 1
  · rfl
  · ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]

omit [DecidableEq ι] in
private theorem prior_scaled_lipschitz {U : V ι → ℝ} (hd : Differentiable ℝ U)
    (a : NNReal) (hLip : ∀ x y, ‖fderiv ℝ U x - fderiv ℝ U y‖ ≤ ‖x-y‖) :
    LipschitzWith a (fderiv ℝ (scaledPotential U a)) := by
  let s := Real.sqrt (a:ℝ)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs₂ : s^2 = (a:ℝ) := Real.sq_sqrt a.coe_nonneg
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, prior_scaled_fderiv U hd a x, prior_scaled_fderiv U hd a y,
    ← smul_sub, norm_smul, dist_eq_norm]
  have hh := hLip (s • x) (s • y)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs] at hh
  rw [Real.norm_of_nonneg hs]
  refine (mul_le_mul_of_nonneg_left hh hs).trans_eq ?_
  rw [← hs₂]
  ring

/-- The true mixed Fréchet cumulants use the existing exact `√H`
normalization in the tested force slot, against an arbitrary HS tensor
in the remaining normalized coordinates. -/
theorem v13_jointLaw_tested_frechet_bound {U : V ι → ℝ} {κ : ℝ} {a : NNReal} {r : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hd : Differentiable ℝ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x - fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x, U x₀ ≤ U x) (y w : V ι)
    {n : ℕ} (hn : 0<n) (T : (Fin n → Sum ι ι) → ℝ) :
    let F := scaledPotential U a
    let p := jointLaw (gibbs F) r y F a
    |∑ j, T j * iteratedFDeriv ℝ (1+n) (vectorLogMgf p) 0
      (Fin.append (fun _ : Fin 1 => scoreTest w) (fun k => basisDir (j k)))| ≤
      (n.factorial : ℝ)*Real.sqrt (V13PosteriorForce.observationHessian F r y w/(2*(a:ℝ))) *
        Real.sqrt (energy T) := by
  intro F p
  have ha' : (0:ℝ) < a := ha
  have hm : 0 < κ⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hk)
  have hL := prior_scaled_lipschitz hd a hLip
  let S : V ι →L[ℝ] V ι := Real.sqrt (a:ℝ) • ContinuousLinearMap.id ℝ (V ι)
  have hDF : Differentiable ℝ F := hd.comp S.differentiable
  have hF : ContDiff ℝ 1 F := contDiff_one_iff_fderiv.mpr ⟨hDF,hL.continuous⟩
  have hZU := gibbs_integrable_of_mode hm hsc hd.continuous x₀ hmode
  have hZ : Integrable (fun z => Real.exp (-F z)) volume := scaled_integrable (U := U) ha' hZU
  let : IsProbabilityMeasure (gibbs F) := gibbs_probability hZ
  have he := jointLaw_tested_frechet_eq_moment (gibbs F) F ha hF hL hr y (scoreTest w) hn T
  change |∑ j, T j * iteratedFDeriv ℝ (1+n) (vectorLogMgf p) 0
      (Fin.append (fun _ : Fin 1 => scoreTest w) (fun k => basisDir (j k)))| ≤ _
  rw [he,abs_mul,abs_of_nonneg (show 0 ≤ (n.factorial : ℝ) by positivity)]
  exact (mul_le_mul_of_nonneg_left (v13_tested_score_moment hk ha hr hsc hd hLip x₀ hmode y w n T)
    (by positivity)).trans_eq (by unfold energy; ring)

section Compression

variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

private def zeroExtension (e : I ↪ K) (x : I → ℝ) (k : K) : ℝ :=
  @dite ℝ (∃ i, e i=k) (Classical.propDecidable _) (fun h => x (Classical.choose h)) (fun _ => 0)

omit [Fintype I] [Fintype K] in
private theorem zeroExtension_on_range (e : I ↪ K) (x : I → ℝ) (i : I) :
    zeroExtension e x (e i) = x i := by
  unfold zeroExtension
  have h : ∃ j, e j=e i := ⟨i,rfl⟩
  rw [dite_eq_left h]
  exact congrArg x (e.injective (Classical.choose_spec h))

omit [Fintype I] [Fintype K] in
private theorem zeroExtension_off_range (e : I ↪ K) (x : I → ℝ) {k : K}
    (hk : ¬ ∃ i, e i=k) : zeroExtension e x k = 0 := by
  simp [zeroExtension,hk]

private theorem sum_extension_mul (e : I ↪ K) (x : I → ℝ) (f : K → ℝ) :
    (∑ k, zeroExtension e x k*f k) = ∑ i, x i*f (e i) := by
  classical
  rw [← sum_subset (show (univ.map e : Finset K) ⊆ univ from subset_univ _) (f := fun k => zeroExtension e x k*f k)]
  · simp only [sum_map,zeroExtension_on_range]
  · intro k _ hk
    rw [zeroExtension_off_range e x (by simpa only [mem_map,mem_univ,true_and] using hk),zero_mul]

private theorem zeroExtension_energy (e : I ↪ K) (x : I → ℝ) :
    energy (zeroExtension e x) = energy x := by
  unfold energy
  simp_rw [pow_two]
  rw [sum_extension_mul]
  simp only [zeroExtension_on_range]

end Compression

private def positionWordEmbedding (n : ℕ) : (Fin n → ι) ↪ (Fin n → Sum ι ι) where
  toFun j := Sum.inl ∘ j
  inj' := fun _ _ h => funext (fun k => Sum.inl_injective (congrFun h k))

private theorem position_single (i : ι) : jointPositionDirection (basisDir i) = (basisDir (.inl i) : V (Sum ι ι)) := by
  apply PiLp.ext
  intro j
  cases j <;> simp [jointPositionDirection,basisDir,EuclideanSpace.single]

omit [DecidableEq ι] in
private theorem iteratedFDeriv_cast {f : V ι → ℝ} {d e : ℕ} (h : d=e) (v : Fin e → V ι) :
    iteratedFDeriv ℝ d f 0 (v ∘ Fin.cast h) = iteratedFDeriv ℝ e f 0 v := by
  subst e
  rfl

/-- Coordinate tensor left after testing the actual force output with
`w`, at an arbitrary positive Gaussian width. -/
def testedPhysicalTensor (μ : Measure (V ι)) (r : ℝ) (F : V ι → ℝ) (y w : V ι) (n : ℕ) :
    (Fin n → ι) → ℝ :=
  fun j => iteratedFDeriv ℝ n (fun d => physicalForce μ r F w (y+d)) 0 (fun k => basisDir (j k))

private theorem testedPhysicalTensor_eq_cumulant (μ : Measure (V ι)) [IsProbabilityMeasure μ]
    (F : V ι → ℝ) {a : NNReal} (ha : 0 < a) (hF : ContDiff ℝ 1 F) (hL : LipschitzWith a (fderiv ℝ F))
    {r : ℝ} (hr : 0 < r) (y w : V ι) (n : ℕ) (j : Fin n → ι) :
    let p := jointLaw μ r y F a
    testedPhysicalTensor μ r F y w n j = ((a:ℝ)*(Real.sqrt 2*r))*(Real.sqrt 2/r)^n *
      iteratedFDeriv ℝ (1+n) (vectorLogMgf p) 0
        (Fin.append (fun _ : Fin 1 => scoreTest w) (fun k => basisDir (positionWordEmbedding n j k))) := by
  intro p
  let f := vectorLogMgf p
  let : IsProbabilityMeasure p := jointLaw_isProbability μ r y F a hF hL
  have hE : HasRadialEnvelopes p := fun k _ hR => jointLaw_integrable_norm_exp μ F ha hL hr y k hR
  have hA : ContDiffAt ℝ ω f 0 := (vectorLogMgf_analytic p hE 0).contDiffAt
  have he := physicalForce_frechet μ F ha hF hL hr y w n (fun k => basisDir (j k))
  change testedPhysicalTensor μ r F y w n j = _ at he
  rw [he]
  congr 1
  simp only [position_single]
  change iteratedFDeriv ℝ (n+1) f 0 (Fin.snoc (fun k => basisDir ((Sum.inl (j k)) : Sum ι ι)) (scoreTest w)) = _
  rw [Fin.snoc_eq_cons_rotate]
  change iteratedFDeriv ℝ (n+1) f 0
      (Fin.cons (scoreTest w) (fun k => basisDir ((Sum.inl (j k)) : Sum ι ι)) ∘ finRotate (n+1)) =
    iteratedFDeriv ℝ (1+n) f 0 (Fin.append (fun _ : Fin 1 => scoreTest w)
      (fun k => basisDir ((Sum.inl (j k)) : Sum ι ι)))
  rw [hA.iteratedFDeriv_comp_perm,Fin.append_left_eq_cons]
  exact (iteratedFDeriv_cast (Nat.add_comm 1 n) _).symm

/-- Tested output HS estimate, at the source physical Gaussian width
and Hessian `H_s`; no dual test or ambient dimension occurs in the
statement. The only unrestricted directions are the actual Fréchet
position slots. -/
theorem v13_testedPhysicalTensor_hs_bound {U : V ι → ℝ} {κ : ℝ} {a : NNReal} {r : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hd : Differentiable ℝ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x - fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x, U x₀ ≤ U x) (y w : V ι) {n : ℕ} (hn : 0<n) :
    let F := scaledPotential U a
    Real.sqrt (energy (testedPhysicalTensor (gibbs F) r F y w n)) ≤
      (((a:ℝ)*(Real.sqrt 2*r))*(Real.sqrt 2/r)^n)*(n.factorial : ℝ)*
        Real.sqrt (V13PosteriorForce.observationHessian F r y w/(2*(a:ℝ))) := by
  intro F
  let c := ((a:ℝ)*(Real.sqrt 2*r))*(Real.sqrt 2/r)^n
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let P := testedPhysicalTensor (gibbs F) r F y w n
  let H := Real.sqrt (V13PosteriorForce.observationHessian F r y w/(2*(a:ℝ)))
  have hP : 0 ≤ energy P := energy_nonneg _
  let K := Real.sqrt (energy P)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hKK : K^2 = energy P := Real.sq_sqrt hP
  have ha' : (0:ℝ) < a := ha
  have hm : 0 < κ⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hk)
  have hL := prior_scaled_lipschitz hd a hLip
  let S : V ι →L[ℝ] V ι := Real.sqrt (a:ℝ) • ContinuousLinearMap.id ℝ (V ι)
  have hDF : Differentiable ℝ F := hd.comp S.differentiable
  have hF : ContDiff ℝ 1 F := contDiff_one_iff_fderiv.mpr ⟨hDF,hL.continuous⟩
  have hZU := gibbs_integrable_of_mode hm hsc hd.continuous x₀ hmode
  have hZ : Integrable (fun z => Real.exp (-F z)) volume := scaled_integrable (U := U) ha' hZU
  let : IsProbabilityMeasure (gibbs F) := gibbs_probability hZ
  let q := jointLaw (gibbs F) r y F a
  let C := fun j : Fin n → Sum ι ι => iteratedFDeriv ℝ (1+n) (vectorLogMgf q) 0
    (Fin.append (fun _ : Fin 1 => scoreTest w) (fun k => basisDir (j k)))
  let e := positionWordEmbedding (ι := ι) n
  have he j : P j = c*C (e j) := testedPhysicalTensor_eq_cumulant (gibbs F) F ha hF hL hr y w n j
  have htest := v13_jointLaw_tested_frechet_bound hk ha hr hsc hd hLip x₀ hmode y w hn (zeroExtension e P)
  change |∑ j, zeroExtension e P j*C j| ≤ (n.factorial : ℝ)*H*Real.sqrt (energy (zeroExtension e P)) at htest
  rw [zeroExtension_energy,sum_extension_mul] at htest
  have hstep : energy P ≤ c*((n.factorial : ℝ)*H*K) := by
    have hsum : energy P = c * ∑ i, P i * C (e i) := by
      unfold energy
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      rw [pow_two,mul_left_comm]
      nth_rw 2 [he i]
    rw [hsum]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans htest) hc
  change K ≤ c*((n.factorial : ℝ))*H
  by_cases h0 : K=0
  · rw [h0]; exact mul_nonneg (mul_nonneg hc (by positivity)) (Real.sqrt_nonneg _)
  · have hp : 0 < K := lt_of_le_of_ne hK (Ne.symm h0)
    apply le_of_mul_le_mul_right _ hp
    calc
      K*K = energy P := (pow_two _).symm.trans hKK
      _ ≤ c*((n.factorial : ℝ)*H*K) := hstep
      _ = _ := by ring

private theorem inner_position (F : V ι → ℝ) (a r : ℝ) (v z : V ι) :
    inner ℝ (jointMap F a r z) (jointPositionDirection v) = inner ℝ z v/(Real.sqrt 2*r) := by
  rw [real_inner_comm (jointPositionDirection v) (jointMap F a r z),
    real_inner_comm v z,PiLp.inner_apply,PiLp.inner_apply,Fintype.sum_sum_type]
  simp only [jointPositionDirection,PiLp.toLp_apply,Sum.elim_inl,Sum.elim_inr,
    Real.inner_apply,jointMap_position,zero_mul,Finset.sum_const_zero,add_zero,mul_div_assoc,
    Finset.sum_div]

private def positionCLM : V ι →L[ℝ] V (Sum ι ι) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Sum ι ι => ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi (Sum.elim (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ)) (fun _ : ι => 0)))

omit [DecidableEq ι] in
private theorem positionCLM_eq (v : V ι) : positionCLM v = jointPositionDirection v := by
  apply PiLp.ext
  intro j
  cases j <;> rfl

private theorem shiftedPotential_eq (μ : Measure (V ι)) [IsProbabilityMeasure μ]
    (F : V ι → ℝ) {a : NNReal} (ha : 0 < a)
    (hL : LipschitzWith a (fderiv ℝ F)) {r : ℝ} (hr : 0 < r) (y d : V ι) :
    smoothedPotential μ r (y+d) = smoothedPotential μ r y +
      (‖y+d‖^2-‖y‖^2)/(2*r^2) - vectorLogMgf (jointLaw μ r y F a) ((Real.sqrt 2/r) • jointPositionDirection d) := by
  let J := jointMap F a r
  let p := jointLaw μ r y F a
  let k := fun x : V ι => ∫ z, Real.exp (-‖x-z‖^2/(2*r^2)) ∂μ
  let C := (((Real.sqrt (2*Real.pi*r^2))⁻¹)^Module.finrank ℝ (V ι))
  let Δ := (‖y+d‖^2-‖y‖^2)/(2*r^2)
  let M := vectorMoment p [] ((Real.sqrt 2/r) • jointPositionDirection d)
  have hR : 0 < Real.sqrt 2 := by positivity
  have hk (x : V ι) : 0 < k x := by
    apply integral_exp_pos
    have hm : Continuous (fun z : V ι => Real.exp (-‖x-z‖^2/(2*r^2))) := by fun_prop
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    apply Filter.Eventually.of_forall
    intro z
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hC : 0 < C := by dsimp [C]; positivity
  have hJ : LipschitzWith ⟨r⁻¹,inv_nonneg.mpr hr.le⟩ J := jointMap_lipschitz F ha hr hL
  have hM : M = Real.exp Δ * k (y+d) / k y := by
    unfold M vectorMoment
    change (∫ z, (1:ℝ)*Real.exp (inner ℝ z ((Real.sqrt 2/r) • jointPositionDirection d)) ∂((posterior μ r y).map J)) = _
    simp only [one_mul]
    rw [integral_map hJ.continuous.measurable.aemeasurable
      ((by fun_prop : Continuous (fun z : V (Sum ι ι) =>
        Real.exp (inner ℝ z ((Real.sqrt 2/r) • jointPositionDirection d)))).aestronglyMeasurable)]
    dsimp only [J]
    simp_rw [real_inner_smul_right,inner_position F a r]
    have he (z : V ι) : Real.sqrt 2/r*(inner ℝ z d/(Real.sqrt 2*r)) = inner ℝ z d/r^2 := by field_simp
    simp_rw [he]
    unfold posterior k
    rw [integral_exp_tilted]
    simp_rw [norm_sub_rev _ y]
    congr 1
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      change Real.exp (-‖y-z‖^2/(2*r^2) + inner ℝ z d/r^2) =
        Real.exp Δ * Real.exp (-‖y+d-z‖^2/(2*r^2))
      rw [← Real.exp_add]
      congr 1
      dsimp [Δ]
      rw [show y+d-z = (y-z)+d by abel,norm_add_sq_real,norm_add_sq_real,inner_sub_left]
      ring
  change -Real.log (C*k (y+d)) = -Real.log (C*k y)+Δ-Real.log M
  rw [hM,Real.log_div (mul_ne_zero (Real.exp_ne_zero _) (hk _).ne') (hk y).ne',
    Real.log_mul (Real.exp_ne_zero _) (hk _).ne',Real.log_exp,
    Real.log_mul hC.ne' (hk _).ne',Real.log_mul hC.ne' (hk _).ne']
  ring

omit [DecidableEq ι] in
private theorem norm_sq_analytic (x : V ι) : AnalyticAt ℝ (fun z : V ι => ‖z‖^2) x := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  apply Finset.analyticAt_fun_sum
  intro i _
  exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) i).analyticAt x).pow _

/-- The true physical smoothed potential is jointly analytic in the
center, at every positive width. In particular its force-derivative
array is symmetric also across the score/output slot. -/
theorem shiftedPotential_analytic (μ : Measure (V ι)) [IsProbabilityMeasure μ]
    (F : V ι → ℝ) {a : NNReal} (ha : 0 < a) (hF : ContDiff ℝ 1 F)
    (hL : LipschitzWith a (fderiv ℝ F)) {r : ℝ} (hr : 0 < r) (y d : V ι) :
    AnalyticAt ℝ (fun z => smoothedPotential μ r (y+z)) d := by
  let p := jointLaw μ r y F a
  let : IsProbabilityMeasure p := jointLaw_isProbability μ r y F a hF hL
  have hE : HasRadialEnvelopes p := fun k _ hR => jointLaw_integrable_norm_exp μ F ha hL hr y k hR
  let T : V ι →L[ℝ] V (Sum ι ι) := (Real.sqrt 2/r) • positionCLM
  simp_rw [shiftedPotential_eq μ F ha hL hr y,← positionCLM_eq]
  exact (analyticAt_const.add (((norm_sq_analytic (y+d)).comp
    (analyticAt_const.add analyticAt_id)).sub analyticAt_const).div_const).sub
    ((vectorLogMgf_analytic p hE (T d)).comp (T.analyticAt d))

omit [DecidableEq ι] in
private theorem gradient_lipschitz_memLp (μ : Measure (V ι)) [IsProbabilityMeasure μ]
    {F : V ι → ℝ} {L : NNReal} (hL : LipschitzWith L (gradient F))
    {r : ℝ} (hr : 0 < r) (x : V ι) : MemLp (gradient F) 2 (posterior μ r x) := by
  let p := posterior μ r x
  have : IsProbabilityMeasure p := (PosteriorMoments.position_memLp μ hr x).1
  have hpos := (PosteriorMoments.position_memLp μ hr x).2
  let g := fun a => gradient F a - gradient F 0
  have hg : LipschitzWith L g := LipschitzWith.of_dist_le_mul fun a b => by
    simpa only [g, dist_eq_norm, sub_sub_sub_cancel_right] using hL.dist_le_mul a b
  have h := hg.comp_memLp (by simp [g]) hpos
  have hc : MemLp (fun _ : V ι => gradient F 0) 2 p := memLp_const _
  exact (memLp_congr_ae (Filter.Eventually.of_forall
    (fun a => by simp [g, Pi.add_apply]))).mp (h.add hc)

omit [DecidableEq ι] in
private theorem physicalForce_eq_fderiv_smoothed (F : V ι → ℝ) {a : NNReal}
    (hF : ContDiff ℝ 1 F) (hL : LipschitzWith a (fderiv ℝ F))
    (hZ : Integrable (fun z => Real.exp (-F z)) volume) {r : ℝ} (hr : 0 < r) (y w : V ι) :
    physicalForce (gibbs F) r F w y = fderiv ℝ (smoothedPotential (gibbs F) r) y w := by
  let μ := gibbs F
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  have hGL : LipschitzWith a (gradient F) := LipschitzWith.of_dist_le_mul fun a' b => by
    simpa only [dist_eq_norm,gradient,← map_sub,LinearIsometryEquiv.norm_map] using hL.norm_sub_le a' b
  let : IsProbabilityMeasure (posterior μ r y) := (PosteriorMoments.position_memLp μ hr y).1
  have hp : Integrable (gradient F) (posterior μ r y) :=
    (gradient_lipschitz_memLp μ hGL hr y).integrable (by norm_num)
  calc
    _ = ∫ z, inner ℝ w (gradient F z) ∂posterior μ r y := by
      unfold physicalForce; simp_rw [← inner_gradient_left,real_inner_comm w]
      rfl
    _ = inner ℝ w (ForceMixing.meanForce μ F r y) := (innerSL ℝ w).integral_comp_comm hp
    _ = _ := by
      rw [ForceMixing.meanForce_eq_gradient_smoothed hF hGL hZ hr]
      exact (real_inner_comm _ _).trans inner_gradient_left

private theorem testedPhysicalTensor_eq_potential (F : V ι → ℝ) {a : NNReal} (ha : 0 < a)
    (hF : ContDiff ℝ 1 F) (hL : LipschitzWith a (fderiv ℝ F))
    (hZ : Integrable (fun z => Real.exp (-F z)) volume) {r : ℝ} (hr : 0 < r) (y w : V ι)
    (n : ℕ) (j : Fin n → ι) :
    testedPhysicalTensor (gibbs F) r F y w n j =
      iteratedFDeriv ℝ (n+1) (fun d => smoothedPotential (gibbs F) r (y+d)) 0
        (Fin.snoc (fun k => basisDir (j k)) w) := by
  let μ := gibbs F
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let f := fun d => smoothedPotential μ r (y+d)
  let A := ContinuousLinearMap.apply ℝ ℝ (E := V ι) w
  have hAt : ContDiffAt ℝ ω f 0 := (shiftedPotential_analytic μ F ha hF hL hr y 0).contDiffAt
  have hfd : ContDiffAt ℝ ω (fderiv ℝ f) 0 := hAt.fderiv_right (by simp)
  have he : (fun d => physicalForce μ r F w (y+d)) = A ∘ fderiv ℝ f := by
    funext d
    change _ = fderiv ℝ f d w
    rw [physicalForce_eq_fderiv_smoothed F hF hL hZ hr,show fderiv ℝ f d = _ from fderiv_comp_add_left y]
  unfold testedPhysicalTensor
  rw [he,A.iteratedFDeriv_comp_left hfd (by simp),iteratedFDeriv_succ_apply_right,Fin.init_snoc,Fin.snoc_last]
  rfl


/-- Coordinate tensor of the actual force jet with `w` inserted in an
arbitrary slot. The derivative is taken of the smoothed scalar potential,
whose last derivative slot is the force output paired with a vector. -/
def testedRegSpaceTensor (F : V ι → ℝ) (r : ℝ) (y w : V ι) (n : ℕ)
    (slot : Fin (n+1)) (j : Fin n → ι) : ℝ :=
  iteratedFDeriv ℝ (n+1) (fun d => smoothedPotential (gibbs F) r (y+d)) 0
    (Fin.insertNth slot w (fun k => basisDir (j k)))

/-- Analytic scalar potential makes the complete physical force tensor
symmetric, so testing a derivative slot is exactly testing the output slot. -/
theorem testedRegSpaceTensor_eq_output (F : V ι → ℝ) {a : NNReal} (ha : 0 < a)
    (hF : ContDiff ℝ 1 F) (hL : LipschitzWith a (fderiv ℝ F))
    (hZ : Integrable (fun z => Real.exp (-F z)) volume) {r : ℝ} (hr : 0 < r) (y w : V ι)
    (n : ℕ) (slot : Fin (n+1)) :
    testedRegSpaceTensor F r y w n slot = testedPhysicalTensor (gibbs F) r F y w n := by
  let : IsProbabilityMeasure (gibbs F) := gibbs_probability hZ
  let e : Equiv.Perm (Fin (n+1)) := (finSuccEquiv' slot).trans finSuccEquivLast.symm
  funext j
  let v : Fin n → V ι := fun k => basisDir (j k)
  have he : Fin.insertNth slot w v = Fin.snoc v w ∘ e := by
    funext i
    refine Fin.succAboveCases slot ?_ (fun k => ?_) i
    · simp only [Fin.insertNth_apply_same,Function.comp_apply,e,Equiv.trans_apply,
        finSuccEquiv'_at,finSuccEquivLast_symm_none,Fin.snoc_last]
    · simp only [Fin.insertNth_apply_succAbove,Function.comp_apply,e,Equiv.trans_apply,
        finSuccEquiv'_succAbove,finSuccEquivLast_symm_some,Fin.snoc_castSucc]
  have hω : ContDiffAt ℝ ω (fun d => smoothedPotential (gibbs F) r (y+d)) 0 :=
    (shiftedPotential_analytic (gibbs F) F ha hF hL hr y 0).contDiffAt
  unfold testedRegSpaceTensor
  rw [testedPhysicalTensor_eq_potential F ha hF hL hZ hr]
  change iteratedFDeriv ℝ (n+1) (fun d => smoothedPotential (gibbs F) r (y+d)) 0
    (Fin.insertNth slot w v) = _
  rw [he,hω.iteratedFDeriv_comp_perm]


/-- Appendix A, `reg:space`: the actual tested Hilbert--Schmidt component
at every slot and every positive physical width, with the manuscript
coefficient. This multiplication form avoids dividing by the quadratic
form at a zero test. The untested split part is in ForceCumulantPullback. -/
theorem v13_regSpace_all_tested_slots {U : V ι → ℝ} {κ : ℝ} {a : NNReal} {r : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hd : Differentiable ℝ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x - fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x, U x₀ ≤ U x) (y w : V ι) {n : ℕ} (hn : 0<n)
    (slot : Fin (n+1)) :
    let F := scaledPotential U a
    Real.sqrt (a:ℝ) * Real.sqrt (energy (testedRegSpaceTensor F r y w n slot)) ≤
      ((2:ℝ)^n * (n.factorial : ℝ) * (a:ℝ) * r / r^n) *
        Real.sqrt (V13PosteriorForce.observationHessian F r y w) := by
  intro F
  have ha' : (0:ℝ)<a := ha
  have hL := prior_scaled_lipschitz hd a hLip
  let S : V ι →L[ℝ] V ι := Real.sqrt (a:ℝ) • ContinuousLinearMap.id ℝ (V ι)
  have hDF : Differentiable ℝ F := hd.comp S.differentiable
  have hF : ContDiff ℝ 1 F := contDiff_one_iff_fderiv.mpr ⟨hDF,hL.continuous⟩
  have hm : 0 < κ⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hk)
  have hZ : Integrable (fun z => Real.exp (-F z)) volume :=
    scaled_integrable ha' (gibbs_integrable_of_mode hm hsc hd.continuous x₀ hmode)
  rw [testedRegSpaceTensor_eq_output F ha hF hL hZ hr]
  let H := V13PosteriorForce.observationHessian F r y w
  let c := ((a:ℝ)*(Real.sqrt 2*r))*(Real.sqrt 2/r)^n
  have hb : Real.sqrt (energy (testedPhysicalTensor (gibbs F) r F y w n)) ≤
      c*(n.factorial:ℝ)*Real.sqrt (H/(2*(a:ℝ))) :=
    v13_testedPhysicalTensor_hs_bound hk ha hr hsc hd hLip x₀ hmode y w hn
  have hsa : Real.sqrt (a:ℝ) * Real.sqrt (H/(2*(a:ℝ))) = Real.sqrt (H/2) := by
    rw [← Real.sqrt_mul ha'.le]
    congr 1
    field_simp
  have hsH : Real.sqrt 2 * Real.sqrt (H/2) = Real.sqrt H := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1; ring
  have hsr : Real.sqrt 2/r ≤ 2/r :=
    div_le_div_of_nonneg_right ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num)) hr.le
  calc
    _ ≤ Real.sqrt (a:ℝ)*(c*(n.factorial:ℝ)*Real.sqrt (H/(2*(a:ℝ)))) :=
      mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)
    _ = ((Real.sqrt 2/r)^n*(n.factorial:ℝ)*(a:ℝ)*r)*Real.sqrt H := by
      calc
        _ = ((Real.sqrt 2/r)^n*(n.factorial:ℝ)*(a:ℝ)*r)*
            (Real.sqrt 2*(Real.sqrt (a:ℝ)*Real.sqrt (H/(2*(a:ℝ))))) := by dsimp [c]; ring
        _ = _ := by rw [hsa,hsH]
    _ ≤ ((2/r)^n*(n.factorial:ℝ)*(a:ℝ)*r)*Real.sqrt H := by gcongr
    _ = _ := by rw [div_pow]; ring


/-- Appendix A, `reg:space`: ordinary Hilbert split component for each
nonempty two-block split, with the same source coefficient as the
tested component. Slot labels may be permuted since the scalar potential
jet is symmetric. -/
theorem v13_regSpace_split (F : V ι → ℝ) {a : NNReal} (ha : 0 < a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ Set.univ F)
    (hL : LipschitzWith a (fderiv ℝ F))
    (hZ : Integrable (fun z => Real.exp (-F z)) volume)
    {r : ℝ} (hr : 0 < r) (y : V ι) (m n : ℕ) :
    splitBound (physicalForceSplit (gibbs F) r F y m n)
      ((2:ℝ)^(m+n+1)*((m+n+1).factorial : ℝ)*(a:ℝ)*r/r^(m+n+1)) := by
  let q := m+n
  let b := Real.sqrt 2
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b^2 = 2 := Real.sq_sqrt (by norm_num)
  have hb' : b ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hpow : b * b^(q+1) ≤ (2:ℝ)^(q+1) := by
    calc
      _ = b^q * b^2 := by rw [pow_succ]; ring
      _ = 2*b^q := by rw [hb2]; ring
      _ ≤ 2*2^q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hb' q) (by norm_num)
      _ = _ := by rw [pow_succ]; ring
  have hc : ((a:ℝ)*(b*r))*(b/r)^(q+1)*((q+1).factorial : ℝ) ≤
      (2:ℝ)^(q+1)*((q+1).factorial : ℝ)*(a:ℝ)*r/r^(q+1) := by
    rw [div_pow]
    calc
      _ = (b*b^(q+1))*(((q+1).factorial : ℝ)*(a:ℝ)*r/r^(q+1)) := by ring
      _ ≤ (2:ℝ)^(q+1)*(((q+1).factorial : ℝ)*(a:ℝ)*r/r^(q+1)) := by
        exact mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = _ := by ring
  have h := physicalForceSplit_bound F ha hF hcv hL hZ hr y m n
  intro x z
  refine (h x z).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by simpa only [q,b,Nat.add_assoc] using hc) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)

end

end ColdStartV13.ForceTestedFrechet
