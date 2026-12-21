import ColdStartV13.VisitGaussianPostfitSameTable
import ColdStartV13.VisitCoefficientToleranceDyadic
import ColdStartV13.OrderedGainLaw

namespace ColdStartV13.VisitStackAuxiliaryPostfitCoupling
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.VisitArrayConditioning ColdStartV13.GaussianSobolev
open ColdStartV13.VisitGrid ColdStartV13.QuadratureTensor ColdStartV13.VisitShift
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.GaussianObservationTwo ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.GainAngleFlow ColdStartV13.GainAngleRead ColdStartV13.OrderedGainLaw
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientLocalNativeLagThreshold ColdStartV13.VisitCoefficientPhysicalDyadic
open ColdStartV13.VisitCoefficientActualEightPortWiring ColdStartV13.VisitCoefficientDerivativeFixture
open ColdStartV13.VisitGaussianActualPostfitLocal ColdStartV13.VisitGaussianPostfitThetaReader
open ColdStartV13.VisitCoefficientToleranceDyadic
open scoped ContDiff
noncomputable section

private theorem sq_exact {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) {F : Ω→E} (hF : MemLp F 2 μ) :
    (∫z,‖F z‖^2 ∂μ)=(eLpNorm F 2 μ).toReal^2 := by
  have h := hF.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  have hp : (0:ℝ)≤∫z,‖F z‖^2 ∂μ := integral_nonneg fun _=>sq_nonneg _
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at h
  rw [h,ENNReal.toReal_ofReal (Real.rpow_nonneg hp _),←one_div,←Real.sqrt_eq_rpow,Real.sq_sqrt hp]

/-- Uniform exact arbitrary-cube same-branch coupling. The same
A, φ and Ψ from the actual fit give the exact target observation
law and both numerical output bounds. Neither fitted chart nor law
is replaced at the terminal angular/grid read. -/
theorem actual (n : ℕ) :
    ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d), Amin≤C.A→
    ∀(i : Root C.p) (a : Prefix C.p C.H),
    let E := Space d
    let Z := E×E
    let r := radius C.q i.val (List.ofFn a.2)
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
    let μ := gibbs (scaledPotential C.U C.a)
    let γ := (stdGaussian E).prod (stdGaussian E)
    ∃ A φ Ψ,SmoothGenuine C r A φ Ψ ∧ ∀(u : Times) (θ : E→Z≃ᵐZ) (t : ℝ),
      (∀x z,θ x z=z+correction C.frame hr.1 hr.2 u x z) →
      0≤t → t≤(base C)^n →
      let g₁ := time C.p (C.q^2) u.2.1
      let g₂ := tilt (C.q^2) C.L u.2.2
      let T := fun x (z : Z)=> (orderedRead A r x (Ψ x u.1 z).1 (Ψ x u.1 z).2 g₁ g₂,
        A g₂ 0 x (Ψ x u.1 z).2)
      g₁^2+g₂^2<1 ∧ ∀x,Measurable (T x) ∧ γ.map (T x)=(pairObservationJoint μ x r g₁ g₂).fst ∧
        MemLp (fun z=>T x z-θ x z) 2 γ ∧
        (∫ z,‖T x z-θ x z‖^2 ∂γ)≤(τ C r t)⁻¹^322/4 := by
  obtain ⟨L,hL⟩ := VisitCoefficientToleranceDyadic.scheduled n
  obtain ⟨Amin,hFit⟩ := VisitGaussianPostfitSameTable.actual (L+1)
  refine ⟨Amin,?_⟩
  intro d C hA i a E Z r hr μ γ
  obtain ⟨A,φ,Ψ,HG,hBank⟩ := hFit C hA i a
  refine ⟨A,φ,Ψ,HG,?_⟩
  intro u θ t hθ ht ht₁ g₁ g₂ T
  obtain ⟨hs,hs₁,hb,he,hTime,_,hTilt⟩ := VisitCoefficientDerivativeFixture.geo C
  have h₁ : g₁∈Icc 0 (VisitCoefficientDerivativeFixture.s C) := hTime u.2.1 u.2.1.2
  have h₂ : g₂∈Ioo (-tube C) (tube C) ∧ |g₂|≤tiltRadius C := hTilt u.2.2 u.2.2.2
  have hT : g₁∈Ioo (-tube C) (tube C) :=
    ⟨(neg_lt_zero.mpr (hs.trans hb)).trans_le h₁.1,h₁.2.trans_lt hb⟩
  have hδ := HG.2.2.2.1 g₁ hT g₂ h₂.2
  refine ⟨by linarith,fun x=>?_⟩
  have hψ : MeasurePreserving (Ψ x u.1) γ γ := ((HG.1.2.2.2 x).2 u.1 u.1.2).1
  have hPart {q b : ℝ} (hq : q∈Ioo (-tube C) (tube C)) :
      ContDiff ℝ 1 (fun y : Z=>A q b y.1 y.2) := by
    rw [←contDiffOn_univ]
    have h : ContDiff ℝ 1 (fun y : Z=>((q,b,y.1,y.2) : AngleState E)) := by fun_prop
    exact HG.2.1.comp h.contDiffOn (fun _ _=>⟨hq,mem_univ _⟩)
  have hG : Measurable (fun y : Z=>A g₂ 0 x y.2) :=
    (hPart (b:=0) h₂.1).continuous.measurable.comp (measurable_const.prodMk measurable_snd)
  have hCtr : Measurable (fun y : Z=>x+(r*g₂) • A g₂ 0 x y.2) :=
    measurable_const.add (show Measurable (fun y : Z=>(r*g₂) • A g₂ 0 x y.2) from by
      change Measurable ((r*g₂) • (fun y : Z=>A g₂ 0 x y.2))
      exact hG.const_smul (r*g₂))
  have hW : Measurable (fun y : Z=>orderedRead A r x y.1 y.2 g₁ g₂) :=
    (hPart (b:=g₂) hT).continuous.measurable.comp (hCtr.prodMk measurable_fst)
  have hLaw := v13_ordered_gain_law C.hk C.pars.1 hr.1 hr.2 C.hU C.hsc C.hlip C.x₀ C.hmode
    hs hb he x A HG.1.1 HG.2.1 HG.2.2.2.1 HG.1.2.1 g₂ g₁ h₂.2 (abs_lt.mpr h₂.1) h₁
  have hPush := ordered_law_after_preserving_map μ x r g₂ g₁ A (Ψ x u.1)
    hψ.measurable.aemeasurable hψ.map_eq (hW.prodMk hG) hLaw
  refine ⟨(hW.prodMk hG).comp hψ.measurable,hPush,?_⟩
  obtain ⟨Y,Q,hY,hQ,hNodes,hRead⟩ := hBank x
  let W := thetaError C hr.1 hr.2 x A (Ψ x) u.1 u.2.1 u.2.2 false
  let G := thetaError C hr.1 hr.2 x A (Ψ x) u.1 u.2.1 u.2.2 true
  have hWb := ((hRead u.1 u.1.2).2 u.2.1 u.2.1.2 u.2.2 u.2.2.2 false)
  have hGb := ((hRead u.1 u.1.2).2 u.2.1 u.2.1.2 u.2.2 u.2.2.2 true)
  change MemLp W 2 γ ∧ _ at hWb
  change MemLp G 2 γ ∧ _ at hGb
  have hE : (fun z=>T x z-θ x z)=fun z=>(-W z,-G z) := by
    funext z
    rw [hθ]
    exact Prod.ext (neg_sub _ _).symm (neg_sub _ _).symm
  have hE₂ : MemLp (fun z=>T x z-θ x z) 2 γ := by
    rw [hE]
    exact MemLp.of_fst_snd ⟨hWb.1.neg,hGb.1.neg⟩
  refine ⟨hE₂,?_⟩
  let ε := (base C)⁻¹
  have hb₀ : 2≤base C := (list_budget C i a).1
  have hbP : 0<base C := (by norm_num : (0:ℝ)<2).trans_le hb₀
  have hε : 0≤ε := inv_nonneg.mpr hbP.le
  have hε₂ : ε≤1/2 := by
    rw [one_div]
    exact (inv_le_inv₀ hbP (by norm_num : (0:ℝ)<2)).2 hb₀
  have hε₁ : ε≤1 := hε₂.trans (by norm_num)
  have hW₂ : (∫z,‖W z‖^2 ∂γ)≤(ε^(L+1))^2 := by
    rw [sq_exact γ hWb.1]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hWb.2 2
  have hG₂ : (∫z,‖G z‖^2 ∂γ)≤(ε^(L+1))^2 := by
    rw [sq_exact γ hGb.1]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hGb.2 2
  have hNorm (z : Z) : ‖T x z-θ x z‖^2≤‖W z‖^2+‖G z‖^2 := by
    rw [congrFun hE z,Prod.norm_def,norm_neg,norm_neg]
    rcases le_total ‖W z‖ ‖G z‖ with h|h
    · rw [max_eq_right h]
      linarith [sq_nonneg ‖W z‖]
    · rw [max_eq_left h]
      linarith [sq_nonneg ‖G z‖]
  have hWint := hWb.1.integrable_norm_pow (p:=2) (by decide)
  have hGint := hGb.1.integrable_norm_pow (p:=2) (by decide)
  have hSum := integral_mono (hE₂.integrable_norm_pow (p:=2) (by decide)) (hWint.add hGint) hNorm
  change (∫ z : Z,‖T x z-θ x z‖^2 ∂γ)≤∫ z : Z,‖W z‖^2+‖G z‖^2 ∂γ at hSum
  rw [integral_add hWint hGint] at hSum
  have hsml : ε^(L+1)≤1/2 := by
    calc _≤ε^1:=pow_le_pow_of_le_one hε hε₁ (by omega)
         _≤_:=by simpa only [pow_one] using hε₂
  have hPow : 2*(ε^(L+1))^2≤ε^L := by
    apply (show 2*(ε^(L+1))^2≤ε^(L+1) by
      nlinarith [mul_nonneg (pow_nonneg hε (L+1)) (sub_nonneg.mpr hsml)]).trans
    exact pow_le_pow_of_le_one hε hε₁ (by omega)
  exact hSum.trans ((add_le_add hW₂ hG₂).trans
    ((show (ε^(L+1))^2+(ε^(L+1))^2≤ε^L by linarith only [hPow]).trans
      (hL ⟨d,C,i,a,t⟩ ht ht₁).2))
end
end ColdStartV13.VisitStackAuxiliaryPostfitCoupling
#print axioms ColdStartV13.VisitStackAuxiliaryPostfitCoupling.actual
