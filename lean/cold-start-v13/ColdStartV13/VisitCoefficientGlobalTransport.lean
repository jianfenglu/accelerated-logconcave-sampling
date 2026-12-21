import ColdStartV13.VisitCoefficientTransportEnergy
/-! Cutoff removal for transport under the actual source. There is no
compact-test, score L² or globally finite second-moment premise on the prior. -/
namespace ColdStartV13.VisitCoefficientGlobalTransport
open MeasureTheory ProbabilityTheory Set Filter
open ColdStartV13.RetainedWarmLikelihood
open scoped ENNReal
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitCoefficientMaterialLaw ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientScoreMotion ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientTransportEnergy
open AutoSamplingTheory.TechnicalLemmas.Analysis.Calculus.Cutoff
open private cutoff_pointwise_eventually from ColdStartV13.GibbsDensityLogSobolev
open scoped Topology
noncomputable section
variable {m d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "Γ" => stdGaussian Y

theorem global_test (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ}
    (hb : 0<β) (hβ : β^2<1) (e h : Fin m→ℝ) (he : (∑ i,e i^2)=β^2)
    (ho : (∑ i,e i*h i)=0) (g : Y→ℝ) (hg : ContDiff ℝ 1 g) :
    let w := velocity μ β e h
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    ∀ (_hL : Integrable (fun x => g x * inner ℝ (w x) x) law)
      (_hR : Integrable (fun x => fderiv ℝ g x (w x)) law)
      (_hF : Integrable (fun x => |g x| *‖w x‖) law),
    (∫ x, g x * inner ℝ (w x) x ∂law) = ∫ x,fderiv ℝ g x (w x) ∂law := by
  intro w law hL hR hF
  let χ (n : ℕ) := radialSmoothCutoff ((n:ℝ)+1) (E:=Y)
  let f := fun n y => χ n y*g y
  have hχ (n : ℕ) : ContDiff ℝ 1 (χ n) :=
    (radialSmoothCutoff_contDiff (E:=Y) (show 0<(n:ℝ)+1 by positivity)).of_le (by simp)
  have hf (n : ℕ) : ContDiff ℝ 1 (f n) := (hχ n).mul hg
  have hs (n : ℕ) : HasCompactSupport (f n) :=
    (radialSmoothCutoff_hasCompactSupport (show 0<(n:ℝ)+1 by positivity)).mul_right
  have hw := (velocity_C2 (d:=d) μ hβ e h).continuous
  have hx (x : Y) : ∀ᶠ n : ℕ in atTop,f n =ᶠ[𝓝 x] g := cutoff_pointwise_eventually g x
  have hleft : Tendsto (fun n => ∫ x, f n x * inner ℝ (w x) x ∂law) atTop
      (𝓝 (∫ x,g x*inner ℝ (w x) x ∂law)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => |g x*inner ℝ (w x) x|)
      (fun n => ((hf n).continuous.mul (hw.inner continuous_id)).aestronglyMeasurable) hL.abs
    · intro n
      apply ae_of_all;intro x
      have hC := radialSmoothCutoff_mem_Icc ((n:ℝ)+1) x
      change ‖χ n x*g x*inner ℝ (w x) x‖ ≤ _
      rw [mul_assoc,Real.norm_eq_abs,abs_mul,abs_of_nonneg hC.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hC.2
    · apply ae_of_all;intro x
      exact tendsto_const_nhds.congr' ((hx x).mono (fun n hn => congrArg (fun a => a * inner ℝ (w x) x) hn.self_of_nhds.symm))
  obtain ⟨K,hK,hKb⟩ := radialSmoothCutoff_fderiv_bound (E:=Y)
  let D := fun x => |fderiv ℝ g x (w x)| +K*(|g x| *‖w x‖)
  have hDi : Integrable D law := hR.abs.add (hF.const_mul K)
  have hright : Tendsto (fun n => ∫ x,fderiv ℝ (f n) x (w x) ∂law) atTop
      (𝓝 (∫ x,fderiv ℝ g x (w x) ∂law)) := by
    apply tendsto_integral_of_dominated_convergence D
      (fun n => (((hf n).continuous_fderiv (by norm_num)).clm_apply hw).aestronglyMeasurable) hDi
    · intro n;apply ae_of_all;intro x
      have hC := radialSmoothCutoff_mem_Icc ((n:ℝ)+1) x
      have hnorm : |fderiv ℝ (χ n) x (w x)| ≤ K*‖w x‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right ((hKb ((n:ℝ)+1) (by positivity) x).trans (div_le_self hK.le (le_add_of_nonneg_left (Nat.cast_nonneg n)))) (norm_nonneg _))
      have hd := ((hχ n).differentiable one_ne_zero x).hasFDerivAt.mul
        (hg.differentiable one_ne_zero x).hasFDerivAt
      change ‖fderiv ℝ (χ n*g) x (w x)‖≤_
      rw [hd.fderiv]
      simp only [add_apply,smul_apply,smul_eq_mul,Real.norm_eq_abs]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg hC.1]
      dsimp only [D]
      apply add_le_add
      · exact mul_le_of_le_one_left (abs_nonneg _) hC.2
      · exact (mul_le_mul_of_nonneg_left hnorm (abs_nonneg _)).trans_eq (by ring)
    · apply ae_of_all;intro x
      exact tendsto_const_nhds.congr' ((hx x).mono (fun n hn => congrArg (fun L : Y→L[ℝ]ℝ => L (w x)) hn.fderiv_eq.symm))
  have heq (n : ℕ) : (∫ x, f n x * inner ℝ (w x) x ∂law) =
      ∫ x,fderiv ℝ (f n) x (w x) ∂law :=
    source_transport_test μ hb hβ e h he ho (f n) (hf n) (hs n)
  exact tendsto_nhds_unique (hleft.congr heq) hright
theorem global_squared_energy (μ : Measure X) [IsProbabilityMeasure μ] {β t : ℝ} (hb : 0<β)
    (hβ : β^2<1) (e h : ℝ→Fin m→ℝ) (J : Set ℝ) (hJ : J∈𝓝 t)
    (he : ∀ s∈J,∀ i,HasDerivAt (fun r => e r i) (h s i) s)
    (hlen : ∀ s∈J,(∑ i,e s i^2)=β^2) (E D : ℝ→Y→ℝ)
    (hd : ∀ s∈J,∀ y,HasDerivAt (fun r => E r y) (D s y) s)
    (hE : ∀ s∈J,ContDiff ℝ 1 (E s)) 
    (hDt : Continuous (D t))
    (hE2 : Integrable (fun y => weight μ β (e t) y*(E t y)^2) Γ)
    (hEt : Integrable (fun y => E t y*D t y) (sourceRetainedJoint μ (axis β (e t)) β).fst)
    (hL : Integrable (fun y => (E t y)^2 * inner ℝ (velocity μ β (e t) (h t) y) y)
      (sourceRetainedJoint μ (axis β (e t)) β).fst)
    (hR : Integrable (fun y => E t y*fderiv ℝ (E t) y (velocity μ β (e t) (h t) y))
      (sourceRetainedJoint μ (axis β (e t)) β).fst)
    (hF : Integrable (fun y => (E t y)^2 * ‖velocity μ β (e t) (h t) y‖)
      (sourceRetainedJoint μ (axis β (e t)) β).fst)
    (K : Y→ℝ) (hiK : Integrable K Γ)
    (hK : ∀ᵐ y ∂Γ, ∀ s∈J, |weight μ β (e s) y *
      (2*E s y*D s y+(E s y)^2*inner ℝ (velocity μ β (e s) (h s) y) y)| ≤ K y) :
    let w := velocity μ β (e t) (h t)
    let law := fun s => (sourceRetainedJoint μ (axis β (e s)) β).fst
    HasDerivAt (fun s => ∫ y,(E s y)^2 ∂law s)
      (2*∫ y, E t y*(D t y+fderiv ℝ (E t) y (w y)) ∂law t) t := by
  intro w law
  have hJt := mem_of_mem_nhds hJ
  let T := fun s y => (E s y)^2 * inner ℝ (velocity μ β (e s) (h s) y) y
  let S := fun s y => 2*E s y*D s y
  let F := fun s y => weight μ β (e s) y * (E s y)^2
  let F' := fun s y => weight μ β (e s) y * (S s y+T s y)
  have hwgt (s : ℝ) : Continuous (weight (m:=m) μ β (e s)) :=
    Real.continuous_exp.comp ((ell_contDiff μ hβ).continuous.comp (normalizedRead β (e s)).continuous)
  have hFm : ∀ᶠ s in 𝓝 t,AEStronglyMeasurable (F s) Γ := by
    filter_upwards [hJ] with s hs'
    exact ((hwgt s).mul ((hE s hs').continuous.pow 2)).aestronglyMeasurable
  have het := hE t hJt
  have hFint : Integrable (F t) Γ := hE2
  have hsC : Continuous (S t) := (continuous_const.mul het.continuous).mul hDt
  have hw := (velocity_C2 (d:=d) μ hβ (e t) (h t)).continuous
  have htC : Continuous (T t) := (het.continuous.pow 2).mul (hw.inner continuous_id)
  have hF'm : AEStronglyMeasurable (F' t) Γ := ((hwgt t).mul (hsC.add htC)).aestronglyMeasurable
  have hFdiff : ∀ᵐ y ∂Γ,∀ s∈J,HasDerivAt (fun r => F r y) (F' s y) s := by
    apply ae_of_all
    intro y s hsj
    have hh := (weight_time μ hβ e (h s) (he s hsj) y).mul ((hd s hsj y).pow 2)
    apply hh.congr_deriv
    dsimp [F',S,T]
    ring
  obtain ⟨_,hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hJ hFm hFint hF'm
    (by simpa only [F',T,S,Real.norm_eq_abs] using hK) hiK hFdiff
  have hEq : (fun s => ∫ y,(E s y)^2 ∂law s) =ᶠ[𝓝 t] fun s => ∫ y,F s y ∂Γ := by
    filter_upwards [hJ] with s hs'
    exact expect_density μ hb hβ (e s) (hlen s hs') _
  apply (hder.congr_of_eventuallyEq hEq).congr_deriv
  rw [← expect_density μ hb hβ (e t) (hlen t hJt) (fun y => S t y+T t y)]
  have hSi : Integrable (S t) (law t) := by
    simpa only [S,mul_assoc] using hEt.const_mul 2
  have hTi : Integrable (T t) (law t) := hL
  have hco : (∑ i,e t i*h t i)=0 := m_perp_dot (h t) (he t hJt) (Filter.mem_of_superset hJ (fun s hs' => hlen s hs'))
  have hg (y : Y) : fderiv ℝ (fun x => (E t x)^2) y (w y) = 2*E t y*(fderiv ℝ (E t) y (w y)) := by
    rw [((het.differentiable one_ne_zero y).hasFDerivAt.pow 2).fderiv]
    simp [Nat.cast_ofNat,smul_eq_mul,mul_assoc]
  have hD : Continuous (fun y => fderiv ℝ (E t) y (w y)) := (het.continuous_fderiv (by norm_num)).clm_apply hw
  have hDR : Integrable (fun x => fderiv ℝ (fun y => (E t y)^2) x (w x)) (law t) := by
    simp_rw [hg,mul_assoc]
    exact hR.const_mul 2
  have hF' : Integrable (fun y => |(E t y)^2| * ‖w y‖) (law t) := by
    simp_rw [show ∀ x : ℝ,|x^2| = x^2 from fun x => abs_of_nonneg (sq_nonneg x)]
    exact hF
  have hT := global_test μ hb hβ (e t) (h t) (hlen t hJt) hco (fun y => (E t y)^2)
    (het.pow 2) hL hDR hF'
  have hT' : (∫ y,T t y ∂law t)=∫ y,2*(E t y*fderiv ℝ (E t) y (w y)) ∂law t := by
    change (∫ y,T t y ∂law t) = ∫ x,fderiv ℝ (fun y => (E t y)^2) x (w x) ∂law t at hT
    simpa only [hg,mul_assoc] using hT
  change (∫ y,S t y+T t y ∂law t) = _
  rw [integral_add hSi hTi,hT']
  dsimp only [S]
  simp_rw [mul_assoc,mul_add]
  rw [integral_const_mul,integral_const_mul,integral_add hEt hR]
  ring

end
end ColdStartV13.VisitCoefficientGlobalTransport
#print axioms ColdStartV13.VisitCoefficientGlobalTransport.global_test
#print axioms ColdStartV13.VisitCoefficientGlobalTransport.global_squared_energy
