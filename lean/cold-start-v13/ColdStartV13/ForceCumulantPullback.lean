import ColdStartV13.CumulantTensorCanonical
import ColdStartV13.GaussianObservation

/-!
# Exact pullback of the joint cumulant tensor to the Gaussian force jet

The first tested slot is the score; all remaining slots are arbitrary
position directions. The Euclidean block embeddings keep the tensor
normalization exact, and restriction of a split matrix costs no dimension.
-/

namespace ColdStartV13.ForceCumulantPullback

open ColdStartV13.GaussianSobolev ColdStartV13.GaussianConvolution
open ColdStartV13.AppellCoefficients ColdStartV13.CumulantMajorant
open ColdStartV13.CumulantAnalytic ColdStartV13.CumulantTensorCanonical
open ColdStartV13.JointPoincare ColdStartV13.PosteriorMixedJets
open MeasureTheory ProbabilityTheory Finset InnerProductSpace
open scoped ContDiff

noncomputable section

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

/-- Compressing each index block to an injective coordinate subspace
retains the operator norm, rather than applying an entrywise bound. -/
theorem splitBound_compress {A : K → L → ℝ} {C : ℝ} (h : splitBound A C)
    (e : I ↪ K) (f : J ↪ L) : splitBound (fun i j => A (e i) (f j)) C := by
  intro x y
  let x' := zeroExtension e x
  let y' := zeroExtension f y
  have h₁ := h x' y'
  have he' (i : I) : action A y' (e i) = action (fun i j => A (e i) (f j)) y i := by
    unfold action
    calc
      _ = ∑ l, y' l*A (e i) l := sum_congr rfl (fun _ _ => mul_comm _ _)
      _ = _ := by rw [sum_extension_mul]; exact sum_congr rfl (fun _ _ => mul_comm _ _)
  change |∑ k, zeroExtension e x k*action A y' k| ≤ C*Real.sqrt (energy (zeroExtension e x))*Real.sqrt (energy (zeroExtension f y)) at h₁
  rw [zeroExtension_energy,zeroExtension_energy,sum_extension_mul] at h₁
  simpa only [he'] using h₁

end Compression

section Force

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def positionCLM : V ι →L[ℝ] V (Sum ι ι) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Sum ι ι => ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi (Sum.elim (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ)) (fun _ : ι => 0)))

omit [DecidableEq ι] in
private theorem positionCLM_eq (v : V ι) : positionCLM v = jointPositionDirection v := by
  apply PiLp.ext
  intro j
  cases j <;> rfl

private theorem inner_position (F : V ι → ℝ) (a r : ℝ) (v z : V ι) :
    inner ℝ (jointMap F a r z) (jointPositionDirection v) =
      inner ℝ z v/(Real.sqrt 2*r) := by
  rw [real_inner_comm (jointPositionDirection v) (jointMap F a r z),
    real_inner_comm v z,PiLp.inner_apply,PiLp.inner_apply,Fintype.sum_sum_type]
  simp only [jointPositionDirection,PiLp.toLp_apply,Sum.elim_inl,Sum.elim_inr,
    Real.inner_apply,jointMap_position,zero_mul,Finset.sum_const_zero,add_zero,mul_div_assoc,
    Finset.sum_div]

private theorem inner_force (F : V ι → ℝ) (a r : ℝ) (v z : V ι) :
    inner ℝ (jointMap F a r z) (jointForceDirection v) =
      fderiv ℝ F z v/(a*(Real.sqrt 2*r)) := by
  rw [real_inner_comm (jointForceDirection v) (jointMap F a r z),
    ← inner_gradient_left,real_inner_comm v (gradient F z),PiLp.inner_apply,PiLp.inner_apply,
    Fintype.sum_sum_type]
  simp only [jointForceDirection,PiLp.toLp_apply,Sum.elim_inl,Sum.elim_inr,
    Real.inner_apply,jointMap_score,zero_mul,Finset.sum_const_zero,zero_add,mul_div_assoc,
    Finset.sum_div]

/-- The physical posterior force, tested against an arbitrary vector. -/
def physicalForce (p : Measure (V ι)) (r : ℝ) (F : V ι → ℝ) (w y : V ι) : ℝ :=
  ∫ z, fderiv ℝ F z w ∂posterior p r y

/-- Exact score-slot embedding of the physical force as the gradient
of the actual multivariate normalized joint log-mgf. The center shift
is arbitrary and independent of the score test. -/
theorem physicalForce_eq_logMgf_fderiv (μ : Measure (V ι)) [IsProbabilityMeasure μ]
    (F : V ι → ℝ) {a : NNReal} (ha : 0 < a) (hF : ContDiff ℝ 1 F) (hL : LipschitzWith a (fderiv ℝ F))
    {r : ℝ} (hr : 0 < r) (y w d : V ι) :
    physicalForce μ r F w (y+d) = ((a:ℝ)*(Real.sqrt 2*r)) *
      fderiv ℝ (vectorLogMgf (jointLaw μ r y F a))
        ((Real.sqrt 2/r) • jointPositionDirection d) (jointForceDirection w) := by
  let J := jointMap F a r
  let p := jointLaw μ r y F a
  let U := jointForceDirection w
  let Vd := jointPositionDirection d
  let A := (a:ℝ)*(Real.sqrt 2*r)
  let B := Real.sqrt 2/r
  let W := B • Vd
  let f := vectorLogMgf p
  let O := scoreObservable F hF hL w
  have hR : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hA : 0 < A := mul_pos ha (mul_pos hR hr)
  have hI : LipschitzWith ⟨r⁻¹,inv_nonneg.mpr hr.le⟩ J := jointMap_lipschitz F ha hr hL
  let : IsProbabilityMeasure p := jointLaw_isProbability μ r y F a hF hL
  have hE : HasRadialEnvelopes p := fun m _ hR' => jointLaw_integrable_norm_exp μ F ha hL hr y m hR'
  have hq (s : ℝ) : jointLogPartition μ r y O d s = f (W+(A*s) • U) := by
    unfold jointLogPartition f vectorLogMgf vectorMoment
    congr 1
    change _ = ∫ z, (1:ℝ)*Real.exp (inner ℝ z (W+(A*s) • U)) ∂((posterior μ r y).map J)
    simp only [one_mul]
    rw [integral_map hI.continuous.measurable.aemeasurable
      ((by fun_prop : Continuous (fun z => Real.exp (inner ℝ z (W+(A*s) • U)))).aestronglyMeasurable)]
    congr 1
    funext z
    congr 1
    simp only [W,inner_add_right,inner_smul_right]
    rw [
      show inner ℝ (J z) Vd = _ from inner_position F a r d z,
      show inner ℝ (J z) U = _ from inner_force F a r w z]
    change s * fderiv ℝ F z w + inner ℝ z d/r^2 = _
    dsimp [A,B]
    field_simp [hr.ne',hR.ne']
    ring
  have hline : HasDerivAt (fun s : ℝ => W+(A*s) • U) (A • U) 0 := by
    simpa only [id_eq,mul_one] using (((((hasDerivAt_id (0:ℝ)).const_mul A)).smul_const U).const_add W)
  have hdiff : DifferentiableAt ℝ f (W+ (A*0:ℝ) • U) :=
    (vectorLogMgf_smooth p hE).differentiable (by simp) _
  have hD := (hdiff.hasFDerivAt.comp_hasDerivAt 0 hline).deriv
  change deriv (fun t => f (W+(A*t) • U)) 0 = _ at hD
  rw [mul_zero,zero_smul,add_zero, map_smul,smul_eq_mul] at hD
  have hForce := (jointLogPartition_hasDerivAt_score_zero μ hr y d O rfl).deriv
  rw [funext hq,hD] at hForce
  exact hForce.symm

/-- Exact physical conversion in every Fréchet position direction.
There is one separately specified force test and no repeated-direction
restriction in this identity. -/
theorem physicalForce_frechet (μ : Measure (V ι)) [IsProbabilityMeasure μ]
    (F : V ι → ℝ) {a : NNReal} (ha : 0 < a) (hF : ContDiff ℝ 1 F) (hL : LipschitzWith a (fderiv ℝ F))
    {r : ℝ} (hr : 0 < r) (y w : V ι) (n : ℕ) (v : Fin n → V ι) :
    let f := vectorLogMgf (jointLaw μ r y F a)
    iteratedFDeriv ℝ n (fun d => physicalForce μ r F w (y+d)) 0 v =
      ((a:ℝ)*(Real.sqrt 2*r))*(Real.sqrt 2/r)^n *
        iteratedFDeriv ℝ (n+1) f 0 (Fin.snoc (fun j => jointPositionDirection (v j)) (jointForceDirection w)) := by
  intro f
  let p := jointLaw μ r y F a
  let U := jointForceDirection w
  let A := (a:ℝ)*(Real.sqrt 2*r)
  let B := Real.sqrt 2/r
  let T : V ι →L[ℝ] V (Sum ι ι) := B • positionCLM
  let S : (V (Sum ι ι) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ U
  let : IsProbabilityMeasure p := jointLaw_isProbability μ r y F a hF hL
  have hE : HasRadialEnvelopes p := fun m _ hR => jointLaw_integrable_norm_exp μ F ha hL hr y m hR
  have hs : ContDiff ℝ ∞ f := vectorLogMgf_smooth p hE
  have hfd : ContDiff ℝ ∞ (fderiv ℝ f) := hs.fderiv_right (by simp)
  have hS : ContDiff ℝ ∞ (S ∘ fderiv ℝ f) := S.contDiff.comp hfd
  have hST : ContDiff ℝ ∞ ((S ∘ fderiv ℝ f) ∘ T) := hS.comp T.contDiff
  have he (d : V ι) : physicalForce μ r F w (y+d) = A • (((S ∘ fderiv ℝ f) ∘ T) d) := by
    change _ = A * fderiv ℝ f (B • positionCLM d) U
    rw [positionCLM_eq]
    exact physicalForce_eq_logMgf_fderiv μ F ha hF hL hr y w d
  rw [funext he,iteratedFDeriv_const_smul_apply' (hST.of_le (by simp)).contDiffAt,
    T.iteratedFDeriv_comp_right hS 0 (show (n : ℕ∞ω) ≤ ∞ by simp),map_zero,
    S.iteratedFDeriv_comp_left hfd.contDiffAt (show (n : ℕ∞ω) ≤ ∞ by simp)]
  change A*(iteratedFDeriv ℝ n (fderiv ℝ f) 0 (fun j => T (v j)) U) = _
  rw [show (fun j => T (v j)) = (fun j => B • positionCLM (v j)) from rfl,
    ContinuousMultilinearMap.map_smul_univ,Finset.prod_const,card_univ,Fintype.card_fin]
  simp only [smul_apply,positionCLM_eq]
  rw [iteratedFDeriv_succ_apply_right,Fin.init_snoc,Fin.snoc_last]
  change A*(B^n*(iteratedFDeriv ℝ n (fderiv ℝ f) 0 (fun j => jointPositionDirection (v j)) U)) = _
  ring

private def scoreRowEmbedding (m : ℕ) : (Fin (m+1) → ι) ↪ (Fin (m+1) → Sum ι ι) where
  toFun i := Fin.cons (.inr (i 0)) (fun k => .inl (i k.succ))
  inj' := by
    intro i j h
    funext k
    refine Fin.cases ?_ (fun l => ?_) k
    · exact Sum.inr_injective (by simpa only [Fin.cons_zero] using congrFun h 0)
    · exact Sum.inl_injective (by simpa only [Fin.cons_succ] using congrFun h l.succ)

private def positionColumnEmbedding (n : ℕ) : (Fin n → ι) ↪ (Fin n → Sum ι ι) where
  toFun j := Sum.inl ∘ j
  inj' := fun _ _ h => funext (fun k => Sum.inl_injective (congrFun h k))

private theorem position_single (i : ι) : jointPositionDirection (basisDir i) = (basisDir (.inl i) : V (Sum ι ι)) := by
  apply PiLp.ext
  intro j
  cases j <;> simp [jointPositionDirection,basisDir,EuclideanSpace.single]

private theorem force_single (i : ι) : jointForceDirection (basisDir i) = (basisDir (.inr i) : V (Sum ι ι)) := by
  apply PiLp.ext
  intro j
  cases j <;> simp [jointForceDirection,basisDir,EuclideanSpace.single]

/-- Actual ordinary high force-jet tensor: a row's first index tests
force, all other indices are physical position derivative slots.
The vector arguments of the derivative are actual Euclidean basis
vectors, not assumed covariance or idealized force values. -/
def physicalForceSplit (μ : Measure (V ι)) (r : ℝ) (F : V ι → ℝ) (y : V ι)
    (m n : ℕ) : SplitTensor ι (m+1) (n+1) := fun i j =>
  iteratedFDeriv ℝ (m+(n+1)) (fun d => physicalForce μ r F (basisDir (i 0)) (y+d)) 0
    (Fin.append (fun k => basisDir (i k.succ)) (fun k => basisDir (j k)))

omit [DecidableEq ι] in
private theorem iteratedFDeriv_cast {f : V ι → ℝ} {d e : ℕ} (h : d=e) (v : Fin e → V ι) :
    iteratedFDeriv ℝ d f 0 (v ∘ Fin.cast h) = iteratedFDeriv ℝ e f 0 v := by
  subst e
  rfl

/-- Physical force jets of all orders, with freely chosen directions,
are restrictions of the genuine full Fréchet cumulant tensor. The
operator bound is unaffected by this block restriction. -/
theorem physicalForceSplit_bound (F : V ι → ℝ) {a : NNReal} (ha : 0 < a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ Set.univ F) (hL : LipschitzWith a (fderiv ℝ F))
    (hZ : Integrable (fun z => Real.exp (-F z)) volume)
    {r : ℝ} (hr : 0 < r) (y : V ι) (m n : ℕ) :
    splitBound (physicalForceSplit (GibbsCurvature.gibbs F) r F y m n)
      (((a:ℝ)*(Real.sqrt 2*r))*(Real.sqrt 2/r)^(m+(n+1))*((m+n+1).factorial : ℝ)) := by
  let μ := GibbsCurvature.gibbs F
  let p := jointLaw μ r y F a
  let f := vectorLogMgf p
  let c := ((a:ℝ)*(Real.sqrt 2*r))*(Real.sqrt 2/r)^(m+(n+1))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let : IsProbabilityMeasure μ := GibbsCurvature.gibbs_probability hZ
  let : IsProbabilityMeasure p := jointLaw_isProbability μ r y F a hF hL
  have hE : HasRadialEnvelopes p := fun m _ hR => jointLaw_integrable_norm_exp μ F ha hL hr y m hR
  have hs : ContDiffAt ℝ ω f 0 := (vectorLogMgf_analytic p hE 0).contDiffAt
  let M : SplitTensor (Sum ι ι) (m+1) (n+1) := frechetSplit f (m+1) (n+1)
  have hb : splitBound M ((m+n+1).factorial : ℝ) :=
    jointLaw_frechet_split_cumulant_bound F ha hF hcv hL hZ hr y m n
  have hrestrict := splitBound_compress hb (scoreRowEmbedding m) (positionColumnEmbedding (n+1))
  have he (i : Fin (m+1) → ι) (j : Fin (n+1) → ι) :
      physicalForceSplit μ r F y m n i j = c*M (scoreRowEmbedding m i) (positionColumnEmbedding (n+1) j) := by
    have ht := physicalForce_frechet μ F ha hF hL hr y (basisDir (i 0)) (m+(n+1))
      (Fin.append (fun k => basisDir (i k.succ)) (fun k => basisDir (j k)))
    change physicalForceSplit μ r F y m n i j = _ at ht
    rw [ht,force_single]
    have ha' : (fun k => jointPositionDirection ((Fin.append (fun l => basisDir (i l.succ))
        (fun l => basisDir (j l))) k)) =
      Fin.append (fun l => basisDir (Sum.inl (i l.succ))) (fun l => basisDir (Sum.inl (j l))) := by
      funext k
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp [position_single]
    rw [ha',Fin.snoc_eq_cons_rotate]
    let P : Fin (m+(n+1)) → V (Sum ι ι) := Fin.append (fun l => basisDir (Sum.inl (i l.succ)))
      (fun l => basisDir (Sum.inl (j l)))
    change c*iteratedFDeriv ℝ (m+(n+1)+1) f 0 (Fin.cons (basisDir (Sum.inr (i 0))) P ∘ finRotate _) =
      c*M (scoreRowEmbedding m i) (positionColumnEmbedding (n+1) j)
    rw [hs.iteratedFDeriv_comp_perm]
    congr 1
    unfold M frechetSplit
    have hi : (fun l => basisDir (scoreRowEmbedding m i l)) =
        Fin.cons (basisDir (Sum.inr (i 0))) (fun l => basisDir (Sum.inl (i l.succ))) := by
      funext l
      refine Fin.cases ?_ (fun k => ?_) l
      · change basisDir (@Fin.cons m (fun _ => Sum ι ι) (Sum.inr (i 0)) (fun k => Sum.inl (i k.succ)) 0) = _
        rw [Fin.cons_zero]; rfl
      · change basisDir (@Fin.cons m (fun _ => Sum ι ι) (Sum.inr (i 0)) (fun k => Sum.inl (i k.succ)) k.succ) = _
        rw [Fin.cons_succ]; rfl
    rw [hi,Fin.append_cons]
    exact (iteratedFDeriv_cast (Nat.add_right_comm m 1 (n+1)) _).symm
  intro x z
  have hs₁ (i : Fin (m+1) → ι) : action (physicalForceSplit μ r F y m n) z i =
      c * action (fun i j => M (scoreRowEmbedding m i) (positionColumnEmbedding (n+1) j)) z i := by
    simp only [action,he,Finset.mul_sum,mul_assoc]
  change |∑ i, x i*action (physicalForceSplit μ r F y m n) z i| ≤
    (c*((m+n+1).factorial : ℝ))*Real.sqrt (energy x)*Real.sqrt (energy z)
  simp_rw [hs₁,mul_left_comm (x _) c,← Finset.mul_sum,abs_mul,abs_of_nonneg hc]
  exact (mul_le_mul_of_nonneg_left (hrestrict x z) hc).trans_eq (by ring)

end Force

section ConditionalClock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def radialScale (ρ : ℝ) := Real.sqrt (1-ρ^2)

private theorem radialScale_pos {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) : 0 < radialScale ρ := by
  apply Real.sqrt_pos.mpr
  have h : 0 < (1-ρ)*(1+ρ) := mul_pos (sub_pos.mpr hρ₁) (by positivity)
  nlinarith only [h]

/-- The force primitive of the Gaussian conditional posterior of
Appendix A, with physical center `x+rρy` and width `r√(1−ρ²)`. -/
def conditionalForce (μ : Measure (V ι)) (F : V ι → ℝ) (r ρ : ℝ) (x w y : V ι) : ℝ :=
  physicalForce μ (r*radialScale ρ) F w (x+(r*ρ) • y)

/-- The genuine rescaled conditional derivative `ρ^{−q} D^q Mρ`,
with the output slot first in the row index. -/
def conditionalJetSplit (μ : Measure (V ι)) (F : V ι → ℝ) (r ρ : ℝ) (x y : V ι)
    (m n : ℕ) : SplitTensor ι (m+1) (n+1) := fun i j =>
  (ρ^(m+(n+1)))⁻¹ * iteratedFDeriv ℝ (m+(n+1))
    (fun d => conditionalForce μ F r ρ x (basisDir (i 0)) (y+d)) 0
    (Fin.append (fun k => basisDir (i k.succ)) (fun k => basisDir (j k)))

/-- Exact clock cancellation at every positive probability time.
The conditional derivative uses the observation-coordinate radius,
while the physical derivative uses the conditional posterior width. -/
theorem conditionalJetSplit_eq_physical (μ : Measure (V ι)) [IsProbabilityMeasure μ]
    (F : V ι → ℝ) {a : NNReal} (ha : 0 < a) (hF : ContDiff ℝ 1 F) (hL : LipschitzWith a (fderiv ℝ F))
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hρ₁ : ρ < 1) (x y : V ι) (m n : ℕ) :
    conditionalJetSplit μ F r ρ x y m n = fun i j => r^(m+(n+1)) *
      physicalForceSplit μ (r*radialScale ρ) F (x+(r*ρ) • y) m n i j := by
  have hv : 0 < radialScale ρ := radialScale_pos hρ hρ₁
  have hw := mul_pos hr hv
  let z := x+(r*ρ) • y
  let σ := r*radialScale ρ
  funext i j
  let w := basisDir (i 0)
  let P := fun d => physicalForce μ σ F w (z+d)
  let T : V ι →L[ℝ] V ι := (r*ρ) • ContinuousLinearMap.id ℝ (V ι)
  have he (d : V ι) : conditionalForce μ F r ρ x w (y+d) = P (T d) := by
    change physicalForce μ σ F w (x+(r*ρ) • (y+d)) =
      physicalForce μ σ F w (x+(r*ρ) • y+(r*ρ) • d)
    rw [smul_add,add_assoc]
  have hP : ContDiff ℝ ∞ P := by
    let p := jointLaw μ σ z F a
    let : IsProbabilityMeasure p := jointLaw_isProbability μ σ z F a hF hL
    have hE : HasRadialEnvelopes p := fun k _ hR => jointLaw_integrable_norm_exp μ F ha hL hw z k hR
    have hF' : ContDiff ℝ ∞ (fderiv ℝ (vectorLogMgf p)) := (vectorLogMgf_smooth p hE).fderiv_right (by simp)
    let S : V ι →L[ℝ] V (Sum ι ι) := (Real.sqrt 2/σ) • positionCLM
    let R := ContinuousLinearMap.apply ℝ ℝ (jointForceDirection w)
    have hh : P = fun d => ((a:ℝ)*(Real.sqrt 2*σ)) • (R ∘ fderiv ℝ (vectorLogMgf p) ∘ S) d := by
      funext d
      change _ = ((a:ℝ)*(Real.sqrt 2*σ)) * fderiv ℝ (vectorLogMgf p)
        ((Real.sqrt 2/σ) • positionCLM d) (jointForceDirection w)
      rw [positionCLM_eq]
      exact physicalForce_eq_logMgf_fderiv μ F ha hF hL hw z w d
    rw [hh]
    exact (R.contDiff.comp (hF'.comp S.contDiff)).const_smul _
  unfold conditionalJetSplit physicalForceSplit
  change _ * iteratedFDeriv ℝ (m+(n+1)) (fun d => conditionalForce μ F r ρ x w (y+d)) 0 _ = _
  rw [funext he]
  let v := Fin.append (fun k => basisDir (i k.succ)) (fun k => basisDir (j k))
  change (ρ^(m+(n+1)))⁻¹ * iteratedFDeriv ℝ (m+(n+1)) (P ∘ T) 0 v = _
  rw [T.iteratedFDeriv_comp_right hP 0 (by simp),map_zero]
  change (ρ^(m+(n+1)))⁻¹ * iteratedFDeriv ℝ (m+(n+1)) P 0 (fun j => (r*ρ) • v j) =
    r^(m+(n+1)) * iteratedFDeriv ℝ (m+(n+1)) P 0 v
  rw [ContinuousMultilinearMap.map_smul_univ,Finset.prod_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_pow]
  have hn : ρ^(m+(n+1)) ≠ 0 := pow_ne_zero _ hρ.ne'
  field_simp

private theorem splitBound_scale_nonneg {I J : Type*} [Fintype I] [Fintype J]
    {A : I → J → ℝ} {C b : ℝ} (hA : splitBound A C) (hb : 0 ≤ b) :
    splitBound (fun i j => b*A i j) (b*C) := by
  intro x y
  have he' i : action (fun i j => b*A i j) y i = b*action A y i := by
    simp only [action,Finset.mul_sum,mul_assoc]
  simp_rw [he',mul_left_comm (x _) b,← Finset.mul_sum,abs_mul,abs_of_nonneg hb]
  exact (mul_le_mul_of_nonneg_left (hA x y) hb).trans_eq (by ring)

/-- The actual `U_q` split norm at positive probability time, exact
version with `√2`, `q!`, `L = ar`, and `√(1−ρ²)^(q−1)` in the
denominator. This includes the output score slot. -/
theorem conditionalJetSplit_bound (F : V ι → ℝ) {a : NNReal} (ha : 0 < a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ Set.univ F) (hL : LipschitzWith a (fderiv ℝ F))
    (hZ : Integrable (fun z => Real.exp (-F z)) volume)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hρ₁ : ρ < 1) (x y : V ι) (m n : ℕ) :
    splitBound (conditionalJetSplit (GibbsCurvature.gibbs F) F r ρ x y m n)
      (((Real.sqrt 2)^(m+n+2))*((a:ℝ)*r)*((m+n+1).factorial : ℝ)/(radialScale ρ)^(m+n)) := by
  let μ := GibbsCurvature.gibbs F
  let : IsProbabilityMeasure μ := GibbsCurvature.gibbs_probability hZ
  have hv : 0 < radialScale ρ := radialScale_pos hρ hρ₁
  rw [conditionalJetSplit_eq_physical μ F ha hF hL hr hρ hρ₁]
  have hh := physicalForceSplit_bound F ha hF hcv hL hZ (mul_pos hr hv) (x+(r*ρ) • y) m n
  have hs := splitBound_scale_nonneg hh (pow_nonneg hr.le (m+(n+1)))
  convert hs using 1
  have hr0 := hr.ne'
  have hv0 := hv.ne'
  rw [show m+(n+1)=m+n+1 by omega,div_pow,mul_pow]
  rw [pow_succ (r : ℝ) (m+n),pow_succ (radialScale ρ) (m+n),pow_succ (Real.sqrt 2) (m+n+1)]
  field_simp

omit [DecidableEq ι] in
/-- The conditional force is the tested score under the true
probability kernel for the observation. The kernel's disintegration
is `GaussianObservation.scalarGain_disintegrates`. -/
theorem conditionalForce_eq_kernel_mean
    (μ : Measure (V ι)) [IsProbabilityMeasure μ] (F : V ι → ℝ)
    (r ρ : ℝ) (x w y : V ι) :
    conditionalForce μ F r ρ x w y =
      ∫ z, fderiv ℝ F z w ∂ColdStartV13.GaussianObservation.shiftedPosteriorKernel μ x r ρ (radialScale ρ) y := by
  rw [ColdStartV13.GaussianObservation.shiftedPosteriorKernel_apply]
  rfl

/-- The manuscript's slightly looser factor `2^(q+1)` follows from
the checked true conditional-force split estimate. In the notation
here `q=m+n+1` and `L=a*r`. -/
theorem conditionalJetSplit_bound_manuscript (F : V ι → ℝ) {a : NNReal} (ha : 0 < a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ Set.univ F) (hL : LipschitzWith a (fderiv ℝ F))
    (hZ : Integrable (fun z => Real.exp (-F z)) volume)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hρ₁ : ρ < 1) (x y : V ι) (m n : ℕ) :
    splitBound (conditionalJetSplit (GibbsCurvature.gibbs F) F r ρ x y m n)
      (((2:ℝ)^(m+n+2))*((a:ℝ)*r)*((m+n+1).factorial : ℝ)/(radialScale ρ)^(m+n)) := by
  have hv : 0 < radialScale ρ := radialScale_pos hρ hρ₁
  have hx : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hp := pow_le_pow_left₀ (Real.sqrt_nonneg 2) hx (m+n+2)
  have hmain := conditionalJetSplit_bound F ha hF hcv hL hZ hr hρ hρ₁ x y m n
  intro s t
  apply (hmain s t).trans
  gcongr

end ConditionalClock

end

end ColdStartV13.ForceCumulantPullback
