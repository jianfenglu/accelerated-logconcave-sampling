import ColdStartV13.VisitCoefficientTwoRows
/-! §6.2. Projected weighted Bochner with ONLY the priced directional derivatives
in its form domain. Finite KL does not provide all high array moments. -/
open MeasureTheory Filter Finset
open ColdStartV13.GaussianGibbsIBP
open ColdStartV13.GaussianSobolev (V partialD basisDir)
open ColdStartV13.WeightedRowBochner (divergence adjoint)
open ColdStartV13.VisitCoefficientProjectedBochner
open ColdStartV13.GibbsDensityLogSobolev
open AutoSamplingTheory.TechnicalLemmas.Analysis.Calculus.Cutoff
open private fatou_of_integral_bounds cutoff_pointwise_eventually cutoff_squared_energy_le from
  ColdStartV13.GibbsDensityLogSobolev
open private partial_contDiff partial_compact from ColdStartV13.GaussianSobolev
open private hcompact_sum from ColdStartV13.VisitCoefficientProjectedBochner
open scoped Topology ContDiff
open ColdStartV13.VisitCoefficientGlobalBochner
open private cost_cont divergence_cont from ColdStartV13.VisitCoefficientGlobalBochner
namespace ColdStartV13.VisitCoefficientPricedBochner
noncomputable section
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

omit [DecidableEq I] in
private theorem cutoff_directional {f : V I→ℝ} (hf : Differentiable ℝ f)
    {R K : ℝ} (hR : 1≤R) (hK : 0≤K) (hb : ∀ x : V I, ‖fderiv ℝ (radialSmoothCutoff R : V I→ℝ) x‖≤K/R)
    (x v : V I) : (fderiv ℝ (fun y => radialSmoothCutoff R y*f y) x v)^2 ≤
      2*(fderiv ℝ f x v)^2+(2*K^2*‖v‖^2)*(f x)^2 := by
  have hc := (radialSmoothCutoff_contDiff (E:=V I) (zero_lt_one.trans_le hR)).differentiable (by simp)
  rw [fderiv_fun_mul (hc x) (hf x)]
  simp only [add_apply,smul_apply,smul_eq_mul]
  let a := fderiv ℝ f x v
  let b := fderiv ℝ (radialSmoothCutoff R) x v
  let χ := radialSmoothCutoff R x
  have hχ := radialSmoothCutoff_mem_Icc R x
  have hp : (χ*a)^2≤a^2 := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right (by dsimp [χ]; nlinarith [hχ.1,hχ.2] : χ^2≤1) (sq_nonneg _)).trans_eq (one_mul _)
  have hb' : |b|≤K*‖v‖ := (ContinuousLinearMap.le_opNorm (fderiv ℝ (radialSmoothCutoff R) x) v).trans
    (mul_le_mul_of_nonneg_right ((hb x).trans (div_le_self hK hR)) (norm_nonneg _))
  have hb2 := pow_le_pow_left₀ (abs_nonneg _) hb' 2
  simp only [sq_abs,mul_pow] at hb2
  have hb3 := mul_le_mul_of_nonneg_left hb2 (sq_nonneg (f x))
  change (χ*a+f x*b)^2≤2*a^2+_
  nlinarith [sq_nonneg (χ*a-f x*b)]

set_option maxHeartbeats 1200000 in
theorem projected_form_domain (W : V I → ℝ) (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure (V I)))
    (C : Matrix I J ℝ) (f : J→V I→ℝ) (hf : ∀ a, ContDiff ℝ 2 (f a))
    (hf2 : ∀ a, Integrable (fun x => (f a x)^2) (gibbs W))
    (hdf2 : ∀ a b, Integrable (fun x => (fderiv ℝ (f a) x (dir C b))^2) (gibbs W))
    (L c : ℝ) (hL : 0 ≤ L)
    (hHess : ∀ x (v : I→ℝ), (∑ i, ∑ j, v i*(partialD i (partialD j W) x*v j))
      ≤ L * ∑ i, (v i)^2)
    (hC : ∀ v : J→ℝ, (∑ i, (∑ a, C i a * v a)^2) ≤ c^2 * ∑ a, (v a)^2) :
    Integrable (fun x => (divergence W (projected C f) x)^2) (gibbs W) ∧
    (∫ x, (divergence W (projected C f) x)^2 ∂gibbs W) ≤ ∫ x, cost C L c f x ∂gibbs W := by
  classical
  let μ := gibbs W
  let : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hZ
  let χ (n : ℕ) := radialSmoothCutoff ((n:ℝ)+1) (E:=V I)
  let fn (n : ℕ) (a : J) (x : V I) := χ n x*f a x
  have hc (n : ℕ) (a : J) : ContDiff ℝ 2 (fn n a) :=
    ((radialSmoothCutoff_contDiff (E:=V I) (show 0<(n:ℝ)+1 by positivity)).of_le (by simp)).mul (hf a)
  have hs (n : ℕ) (a : J) : HasCompactSupport (fn n a) :=
    (radialSmoothCutoff_hasCompactSupport (show 0<(n:ℝ)+1 by positivity)).mul_right
  have hloc (x : V I) : ∀ᶠ n : ℕ in atTop, ∀ a : J, fn n a =ᶠ[𝓝 x] f a :=
    eventually_all.mpr (fun a => cutoff_pointwise_eventually (f a) x)
  obtain ⟨K,hK,hKb⟩ := radialSmoothCutoff_fderiv_bound (E:=V I)
  let B (a b : J) (x : V I) := 2*(fderiv ℝ (f a) x (dir C b))^2 +
    (2*K^2*‖dir C b‖^2)*(f a x)^2
  let bound (x : V I) := L*c^2*(∑ a, (f a x)^2) + ∑ a, ∑ b, B a b x
  have hiB (a b : J) : Integrable (B a b) μ := ((hdf2 a b).const_mul 2).add ((hf2 a).const_mul _)
  have hib : Integrable bound μ := ((integrable_finsetSum _ (fun a _ => hf2 a)).const_mul _).add
    (integrable_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hiB a b)))
  have hpay : Tendsto (fun n => ∫ x, cost C L c (fn n) x ∂μ) atTop
      (𝓝 (∫ x, cost C L c f x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence bound
      (fun n => (cost_cont C L c (fn n) (hc n)).aestronglyMeasurable) hib
    · intro n
      apply ae_of_all
      intro x
      have hχ := radialSmoothCutoff_mem_Icc ((n:ℝ)+1) x
      have hχ' : (χ n x)^2 ≤ 1 := by dsimp [χ]; nlinarith [hχ.1,hχ.2]
      rw [Real.norm_of_nonneg (show 0≤cost C L c (fn n) x by unfold cost; positivity)]
      apply add_le_add
      · refine mul_le_mul_of_nonneg_left (sum_le_sum (fun a _ => ?_)) (by positivity)
        exact (mul_pow _ _ _).trans_le (by simpa using mul_le_mul_of_nonneg_right hχ' (sq_nonneg (f a x)))
      · refine sum_le_sum (fun a _ => sum_le_sum (fun b _ => ?_))
        rw [restricted_entry]
        exact cutoff_directional ((hf a).differentiable (by norm_num))
          (le_add_of_nonneg_left (Nat.cast_nonneg n)) hK.le (hKb _ (by positivity)) x (dir C b)
    · apply ae_of_all
      intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [hloc x] with n hn
      unfold cost
      simp_rw [restricted_entry]
      have hd (a : J) : fderiv ℝ (fn n a) x = fderiv ℝ (f a) x := (hn a).fderiv_eq
      simp only [hd, fun a => (hn a).self_of_nhds]
  let gn (n : ℕ) (x : V I) := (divergence W (projected C (fn n)) x)^2
  let g (x : V I) := (divergence W (projected C f) x)^2
  have hup (n : ℕ) (i : I) : ContDiff ℝ 2 (projected C (fn n) i) :=
    ContDiff.sum (fun a _ => contDiff_const.mul (hc n a))
  have hus (n : ℕ) (i : I) : HasCompactSupport (projected C (fn n) i) :=
    hcompact_sum _ (fun a => (hs n a).mul_left)
  have hgn (n : ℕ) : Continuous (gn n) := (divergence_cont W hW _ (hup n)).pow 2
  have hg : Continuous g := (divergence_cont W hW _ (fun i =>
    ContDiff.sum (fun a _ => contDiff_const.mul (hf a)))).pow 2
  have hgi (n : ℕ) : Integrable (gn n) μ := by
    apply (hgn n).integrable_of_hasCompactSupport
    have hdiv : HasCompactSupport (divergence W (projected C (fn n))) :=
      hcompact_sum _ (fun i => (hus n i).mul_left.sub (partial_compact (hus n i) i))
    have hh : HasCompactSupport (fun x => divergence W (projected C (fn n)) x *
        divergence W (projected C (fn n)) x) := hdiv.mul_right
    simpa only [gn,pow_two] using hh
  apply fatou_of_integral_bounds hg.measurable hgi (fun n => (hgn n).measurable)
    (fun _ => sq_nonneg _) (fun _ _ => sq_nonneg _) _ hpay
  · intro n
    exact projected_bochner W hW hZ C (fn n) (hc n) (hs n) L c hL hHess hC
  · intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [hloc x] with n hn
    have hproj (i : I) : projected C (fn n) i =ᶠ[𝓝 x] projected C f i := by
      filter_upwards [eventually_all.mpr hn] with y hy
      simp only [projected,hy]
    unfold g gn divergence adjoint partialD
    have hd (i : I) : fderiv ℝ (projected C (fn n) i) x = fderiv ℝ (projected C f i) x :=
      (hproj i).fderiv_eq
    simp only [hd, fun i => (hproj i).self_of_nhds]

end
section
open ProbabilityTheory ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientArrayCurvature
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientLieDivergence ColdStartV13.VisitCoefficientMaterialAdjoint ColdStartV13.VisitCoefficientTwoRows
variable {m d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d
theorem source_form_domain {J : Type*} [Fintype J]
    (μ : Measure X) [IsProbabilityMeasure μ] {β p : ℝ}
    (hb : 0<β) (hp : 0≤p) (hβ : β^2=p/(1+p)) (e : Fin m→ℝ) (he : (∑ i,e i^2)=β^2)
    (C : Matrix (Fin m×Fin d) J ℝ) (c : ℝ)
    (hC : ∀ v : J→ℝ, (∑ i, (∑ a, C i a * v a)^2) ≤ c^2 * ∑ a, (v a)^2)
    (f : J→Y→ℝ) (hf : ∀ a, ContDiff ℝ 2 (f a))
    (hf2 : ∀ a, Integrable (fun y => (f a y)^2) (sourceRetainedJoint μ (axis β e) β).fst)
    (hdf2 : ∀ a b, Integrable (fun y => (fderiv ℝ (f a) y (dir C b))^2) (sourceRetainedJoint μ (axis β e) β).fst) :
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    let W := arrayV μ β e
    Integrable (fun y => (ColdStartV13.WeightedRowBochner.divergence W (projected C f) y)^2) law ∧
    (∫ y, (ColdStartV13.WeightedRowBochner.divergence W (projected C f) y)^2 ∂law)
       ≤ ∫ y, cost C (1+p) c f y ∂law := by
  intro law W
  have hb' : β^2<1 := by rw [hβ];apply (div_lt_one₀ (by linarith)).mpr; linarith
  obtain ⟨hG,hZ⟩ := source_gibbs μ hb hb' e he
  rw [hG] at hf2 hdf2
  change Integrable _ (sourceRetainedJoint μ (axis β e) β).fst ∧ _ ≤ _
  unfold law
  rw [hG]
  exact projected_form_domain W (actual_C2 μ hb' e) hZ C f hf hf2 hdf2
    (1+p) c (by linarith) (actual_hessian_coordinates μ hb hp hβ e he) hC
theorem two_row_form_domain {J K : Type*} [Fintype J] [Fintype K]
    (μ : Measure X) [IsProbabilityMeasure μ] {β p : ℝ}
    (hb : 0<β) (hp : 0≤p) (hβ : β^2=p/(1+p)) (e : Fin m→ℝ) (he : (∑ i,e i^2)=β^2)
    (C : Matrix (Fin m×Fin d) J ℝ) (D : Matrix (Fin m×Fin d) K ℝ) (c b : ℝ)
    (hC : ∀ v : J→ℝ, (∑ i, (∑ a, C i a*v a)^2) ≤ c^2 * ∑ a, (v a)^2)
    (hD : ∀ v : K→ℝ, (∑ i, (∑ a, D i a*v a)^2) ≤ b^2 * ∑ a, (v a)^2)
    (f : J→Y→ℝ) (g : K→Y→ℝ) (B : Y→ℝ) (hf : ∀ a,ContDiff ℝ 2 (f a))
    (hg : ∀ a,ContDiff ℝ 2 (g a))
    (f2 : ∀ a, Integrable (fun x => (f a x)^2) (sourceRetainedJoint μ (axis β e) β).fst)
    (df2 : ∀ a b, Integrable (fun x => (fderiv ℝ (f a) x (dir C b))^2) (sourceRetainedJoint μ (axis β e) β).fst)
    (g2 : ∀ a, Integrable (fun x => (g a x)^2) (sourceRetainedJoint μ (axis β e) β).fst)
    (dg2 : ∀ a b, Integrable (fun x => (fderiv ℝ (g a) x (dir D b))^2) (sourceRetainedJoint μ (axis β e) β).fst)
    (B2 : Integrable (fun x => (B x)^2) (sourceRetainedJoint μ (axis β e) β).fst)
    (Bm : AEStronglyMeasurable B (sourceRetainedJoint μ (axis β e) β).fst) :
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    let W := arrayV μ β e
    let U := fun x => B x-rowAdjoint W (assemble C f-assemble D g) x
    Integrable (fun x => (U x)^2) law ∧
      (∫ x,(U x)^2 ∂law) ≤ 3*((∫ x,(B x)^2 ∂law)+(∫ x,cost C (1+p) c f x ∂law)+
        (∫ x,cost D (1+p) b g x ∂law)) := by
  intro law W U
  have hβ' : β^2<1 := by rw [hβ];apply (div_lt_one₀ (by linarith)).mpr;linarith
  have hW := actual_C2 (m:=m) μ hβ' e
  let R := fun x => ColdStartV13.WeightedRowBochner.divergence W (projected C f) x
  let P := fun x => ColdStartV13.WeightedRowBochner.divergence W (projected D g) x
  obtain ⟨hR2,hRC⟩ := source_form_domain μ hb hp hβ e he C c hC f hf f2 df2
  obtain ⟨hP2,hPC⟩ := source_form_domain μ hb hp hβ e he D b hD g hg g2 dg2
  have hRc : Continuous R := divergence_cont W hW _ (fun i => ContDiff.sum (fun a _ => contDiff_const.mul (hf a)))
  have hPc : Continuous P := divergence_cont W hW _ (fun i => ContDiff.sum (fun a _ => contDiff_const.mul (hg a)))
  have hF := diff_assemble C f (fun a => (hf a).differentiable (by norm_num))
  have hG := diff_assemble D g (fun a => (hg a).differentiable (by norm_num))
  have hU : U = fun x => B x-(R x-P x) := by
    funext x
    dsimp only [U]
    rw [adjoint_sub W _ _ hF hG,intrinsic W _ hF,intrinsic W _ hG]
    rfl
  have hm : AEStronglyMeasurable U law := by
    rw [hU]; exact Bm.sub (hRc.aestronglyMeasurable.sub hPc.aestronglyMeasurable)
  let Z := fun x => 3*((B x)^2+(R x)^2+(P x)^2)
  have hZi : Integrable Z law := ((B2.add hR2).add hP2).const_mul 3
  have hUZ (x : Y) : (U x)^2 ≤ Z x := by
    rw [hU];dsimp only [Z]
    nlinarith [sq_nonneg (B x+R x),sq_nonneg (B x-P x),sq_nonneg (R x+P x)]
  have hUi : Integrable (fun x => (U x)^2) law := hZi.mono' (hm.pow 2)
    (ae_of_all _ (fun x => (Real.norm_of_nonneg (sq_nonneg _)).le.trans (hUZ x)))
  refine ⟨hUi,(integral_mono hUi hZi hUZ).trans ?_⟩
  change (∫ x,3*((B x)^2+(R x)^2+(P x)^2) ∂law) ≤ _
  have hs : Integrable (fun x => (B x)^2+(R x)^2) law := B2.add hR2
  have ht : Integrable (fun x => (P x)^2) law := hP2
  have hB : Integrable (fun x => (B x)^2) law := B2
  have hR : Integrable (fun x => (R x)^2) law := hR2
  rw [integral_const_mul,integral_add hs ht,integral_add hB hR]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hRC) hPC) (by norm_num)

end
end ColdStartV13.VisitCoefficientPricedBochner
#print axioms ColdStartV13.VisitCoefficientPricedBochner.projected_form_domain
#print axioms ColdStartV13.VisitCoefficientPricedBochner.two_row_form_domain
