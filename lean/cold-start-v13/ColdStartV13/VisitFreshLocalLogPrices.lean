import ColdStartV13.VisitFreshActualPairChart
import ColdStartV13.VisitFreshPairForce
import ColdStartV13.VisitFreshScheduledTaylor
namespace ColdStartV13.VisitFreshLocalLogPrices
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ComparisonTableBounds ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitArrayConditioning
open ColdStartV13.ComparisonMomentStep ColdStartV13.GainActualForwardClock
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.Precision
open ColdStartV13.VisitFreshPullback ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo
open ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshActualPairChart
open ColdStartV13.VisitFreshPhysicalTriple ColdStartV13.VisitFreshLocalRows ColdStartV13.GaussianSobolev
open ColdStartV13.VisitFreshPairScore ColdStartV13.VisitFreshPairHessian ColdStartV13.VisitFreshPairEnergy
open ColdStartV13.VisitFreshPairForce ColdStartV13.VisitFreshPairCentering ColdStartV13.VisitFreshPairInverse
open ColdStartV13.VisitFreshRootHigher ColdStartV13.VisitFreshTapeJets ColdStartV13.GaussianPosterior
open scoped NNReal ContDiff BigOperators
noncomputable section
private local instance {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedAddCommGroup (X→L[ℝ]Y) := ContinuousLinearMap.toNormedAddCommGroup
private local instance {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedSpace ℝ (X→L[ℝ]Y) := ContinuousLinearMap.toNormedSpace

theorem actual_local_prices {d B K s : ℕ} {κ r g₁ g₂ : ℝ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x) (u : Times) (hg : g₁^2+g₂^2<1) :
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let a := Precision.a B K
    let q := Precision.q B K
    let μ := gibbs (scaledPotential U a)
    let C := 14680064*q⁻¹^9*a
    let c₂ := 18*C*r⁻¹
    let c₃ := 162*C*(r⁻¹)^2
    let k := (Module.finrank ℝ (V (Fin d)):ℝ)
    let γ := (stdGaussian (V (Fin d))).prod (stdGaussian (V (Fin d)))
    ∃ θ : V (Fin d)→(V (Fin d) × V (Fin d))≃ᵐ(V (Fin d) × V (Fin d)),
      (∀ x z, θ x z=z+correction F hr hr1 u x z) ∧
      let J := fun z : Triple (Fin d)=>fderiv ℝ (θ z.1) z.2
      let j := fun z : Triple (Fin d)=>chartLog gaussianPairPDF (fun y=>gaussianPairPDF y*pairForceWeight μ z.1 r g₁ g₂ y)
        (θ z.1) (fun a=>J (z.1,a)) z.2
      let σ := fun x=>((pairObservationJoint μ x r g₁ g₂).fst).map (θ x).symm
      (∀ x,LipschitzWith 2 (θ x).symm) ∧ (∀ x, σ x = γ.withDensity (fun z=>ENNReal.ofReal (exp (-j (x,z))))) ∧
      ContDiff ℝ 2 j ∧ ∀ z,
        let m := ‖z.2‖+∫ a, ‖a‖ ∂σ z.1
        ‖fderiv ℝ j z‖≤38*m+4*k*c₂ ∧
        ‖fderiv ℝ (fderiv ℝ j) z‖≤36+16*m*c₂+2*k*(2*c₃+4*c₂^2) := by
  intro F a q μ C c₂ c₃ k γ
  obtain ⟨θ,he,hl,ht⟩ := actual_pair_chart hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode u
  refine ⟨θ,he,?_⟩
  intro J j σ
  let ψ := fun z : Triple (Fin d)=>θ z.1 z.2
  let W := scaledPotential U a
  have ha : 0<a := Precision.a_pos (by omega : 1≤K)
  have hq : 0<q := (scheduled_row_inputs hB hK hdy hCut).2.1
  have ha1 : a≤1 := by
    have p := scheduled_row_inputs hB hK hdy hCut
    exact pow_le_one₀ p.2.1.le (p.2.2.1.trans (by norm_num))
  have hc₂ : 0≤c₂ := by dsimp [c₂,C];positivity
  have hc₃ : 0≤c₃ := by dsimp [c₃,C];positivity
  have hk0 : 0≤k := Nat.cast_nonneg _
  let S : V (Fin d)→L[ℝ]V (Fin d) := sqrt a • ContinuousLinearMap.id ℝ (V (Fin d))
  have hW : ContDiff ℝ 1 W := hU.comp S.contDiff
  have hWL := GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip (⟨a,ha.le⟩:NNReal)
  have hZ := scaled_integrable ha (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let R := r • (g₁ • ContinuousLinearMap.fst ℝ (V (Fin d)) (V (Fin d))+g₂ • ContinuousLinearMap.snd ℝ (V (Fin d)) (V (Fin d)))
  obtain ⟨hs,hg₁,hg₂,hR⟩ := pair_gain_bounds (E:=V (Fin d)) hr hr1 hg
  have hψ : ContDiff ℝ 3 ψ := ht.1.of_le (by simp)
  have hψ₂ := hψ.of_le (by norm_num : (2:ℕ∞ω)≤3)
  have hJ : ContDiff ℝ 2 J := tapeJacobian_C2 ψ hψ
  have hpos (z : Triple (Fin d)) : 0<(J z).det := (ht.2 z).2.1
  have hdψ := hψ.differentiable (by norm_num : (3:ℕ∞ω)≠0)
  have hdJ := hJ.differentiable (by norm_num : (2:ℕ∞ω)≠0)
  refine ⟨fun x=>(hl x).2,?_,pair_joint_log_C2 μ g₁ g₂ hr hs θ J hpos hψ₂ hJ,?_⟩
  · intro x
    apply pair_observation_pullback μ x hr hg (θ x) (fun z=>J (x,z))
    · intro z
      have hy : Differentiable ℝ (fun y : V (Fin d)×V (Fin d)=>(x,y)) := by fun_prop
      exact ((hdψ.comp hy) z).hasFDerivAt
    · exact fun z=>hpos (x,z)
    · exact (ContinuousLinearMap.continuous_det.comp (hJ.continuous.comp (continuous_const.prodMk continuous_id))).measurable
  intro z m
  let Q := fun z : Triple (Fin d)=>meanForce μ W (r*noiseScale g₁ g₂)
    (z.1+r • (g₁ • (ψ z).1+g₂ • (ψ z).2))
  let Q₀ := fun z : Triple (Fin d)=>meanForce μ W r z.1
  let P := ((ψ z).1+(r*g₁) • Q z,(ψ z).2+(r*g₂) • Q z)
  have hm : ‖z.2‖≤m := le_add_of_nonneg_right (integral_nonneg fun a=>norm_nonneg a)
  have hm0 := (norm_nonneg _).trans hm
  have hF := v13_pair_preadjoint_growth hk ha hr hr1 hg hU hsc hLip x₀ hmode z.1 (θ z.1) (hl _).1 (hl _).2 z.2
  have hG : a*‖R‖*((2:NNReal):ℝ)≤4 := by
    norm_num only [NNReal.coe_ofNat]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul ha1 hR (norm_nonneg _) zero_le_one) (by norm_num : (0:ℝ)≤2)).trans_eq (by norm_num)
  have hQ : ‖Q z-Q₀ z‖≤4*m := hF.1.trans (mul_le_mul_of_nonneg_right hG hm0)
  have hp : ‖P‖ ≤ 8*m := by
    have heP : P = (θ z.1 z.2-z.2+((r*g₁) • Q z,(r*g₂) • Q z))+z.2 := by ext <;> simp [P,ψ] <;> abel
    rw [heP]
    have hG' : (2:NNReal)+max ‖r*g₁‖ ‖r*g₂‖*(a*‖R‖*((2:NNReal):ℝ)) ≤ (6:ℝ) := by
      have h' := mul_le_mul (max_le hg₁ hg₂) hG (by positivity : 0≤a*‖R‖*((2:NNReal):ℝ)) zero_le_one
      norm_num only [NNReal.coe_ofNat] at *; linarith only [h']
    exact (norm_add_le ..).trans ((add_le_add hF.2 hm).trans (by
      change ‖z.2‖+_ * m+m ≤ _
      linarith only [hm,mul_le_mul_of_nonneg_right hG' hm0]))
  have hpψ : ‖fderiv ℝ ψ z‖≤2 := (ht.2 z).1.trans (by norm_num)
  have hinv : ‖Ring.inverse (J z)‖≤2 := (ht.2 z).2.2.1
  have hdd : ‖fderiv ℝ (fderiv ℝ ψ) z‖≤c₂ := (ht.2 z).2.2.2.1
  have hthird : ‖iteratedFDeriv ℝ 3 ψ z‖≤c₃ := (ht.2 z).2.2.2.2
  let : NormedAddCommGroup ((V (Fin d)×V (Fin d))→L[ℝ](V (Fin d)×V (Fin d))) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ ((V (Fin d)×V (Fin d))→L[ℝ](V (Fin d)×V (Fin d))) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup ((Triple (Fin d))→L[ℝ]((V (Fin d)×V (Fin d))→L[ℝ](V (Fin d)×V (Fin d)))) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ ((Triple (Fin d))→L[ℝ]((V (Fin d)×V (Fin d))→L[ℝ](V (Fin d)×V (Fin d)))) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup ((Triple (Fin d))→L[ℝ]((Triple (Fin d))→L[ℝ]((V (Fin d)×V (Fin d))→L[ℝ](V (Fin d)×V (Fin d))))) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ ((Triple (Fin d))→L[ℝ]((Triple (Fin d))→L[ℝ]((V (Fin d)×V (Fin d))→L[ℝ](V (Fin d)×V (Fin d))))) := ContinuousLinearMap.toNormedSpace
  have hddJ : ‖fderiv ℝ (fderiv ℝ J) z‖≤c₃ := (tape_jacobian_hessian ψ hψ z).trans hthird
  have hdJz : ‖fderiv ℝ J z‖≤c₂ := (tapeJacobian_bound ψ hψ₂ z).2.trans hdd
  obtain ⟨hdQ,hdQ₀,hpQ,hpQ₀⟩ := actual_pair_force_jets hk ha hr hr1 hg hU hsc hLip x₀ hmode ψ z (hdψ z)
  have hq' : ‖fderiv ℝ Q z‖≤5 := hpQ.trans (by nlinarith only [ha1,hpψ, mul_le_mul_of_nonneg_left hpψ ha.le])
  let J' := ((J z).toLinearMap.equivOfDetNeZero (hpos z).ne').toContinuousLinearEquiv
  have hJe : J z = (J' : (V (Fin d)×V (Fin d))→L[ℝ](V (Fin d)×V (Fin d))) := rfl
  let e : ((V (Fin d)×V (Fin d))→L[ℝ](V (Fin d)×V (Fin d)))ˣ := ⟨J',J'.symm,by apply ContinuousLinearMap.ext; intro v; exact J'.apply_symm_apply v,by apply ContinuousLinearMap.ext; intro v; exact J'.symm_apply_apply v⟩
  have hJe' : (e : (V (Fin d)×V (Fin d))→L[ℝ](V (Fin d)×V (Fin d)))=J z := hJe.symm
  have hJu : Ring.inverse (J z)=(J'.symm : (V (Fin d)×V (Fin d))→L[ℝ](V (Fin d)×V (Fin d))) := by rw [←hJe',Ring.inverse_unit];rfl
  have hcap := pair_gradient_cap hW hWL hZ g₁ g₂ hr hs θ J hpos z _ (hdψ z).hasFDerivAt _ (hdJ z).hasFDerivAt J' hJe
  have hhcap := pair_hessian_norm hW hWL hZ g₁ g₂ hr hs θ J hpos z hdψ hdJ
    ((hψ₂.fderiv_right (m:=1) (by norm_num)).differentiable_one _)
    ((hJ.fderiv_right (m:=1) (by norm_num)).differentiable_one _) hdQ hdQ₀
  rw [hJu] at hinv
  constructor
  · change ‖fderiv ℝ j z‖ ≤ ‖Q z-Q₀ z‖+2*‖P‖*‖fderiv ℝ ψ z‖+2*‖z.2‖+2*k*‖(J'.symm : ((V (Fin d)×V (Fin d))→L[ℝ](V (Fin d)×V (Fin d))))‖*‖fderiv ℝ J z‖ at hcap
    calc _ ≤ _ := hcap
         _ ≤ 4*m+2*(8*m)*2+2*m+2*k*2*c₂ := by gcongr
         _ = _ := by ring
  · rw [←hJu] at hinv
    change ‖fderiv ℝ (fderiv ℝ j) z‖ ≤ ‖fderiv ℝ Q z‖+‖fderiv ℝ Q₀ z‖+2*‖P‖*‖fderiv ℝ (fderiv ℝ ψ) z‖+
      (2*‖fderiv ℝ ψ z‖+(‖r*g₁‖+‖r*g₂‖)*‖fderiv ℝ Q z‖)*‖fderiv ℝ ψ z‖+2+
      2*k*(‖Ring.inverse (J z)‖*‖fderiv ℝ (fderiv ℝ J) z‖+‖Ring.inverse (J z)‖^2*‖fderiv ℝ J z‖^2) at hhcap
    calc _ ≤ _ := hhcap
         _ ≤ 5+1+2*(8*m)*c₂+(2*2+(1+1)*5)*2+2+2*k*(2*c₃+2^2*c₂^2) := by gcongr; exact hpQ₀.trans ha1
         _ = _ := by ring
#print axioms actual_local_prices
end
end ColdStartV13.VisitFreshLocalLogPrices

