import ColdStartV13.V0903TimeFreshPDE
import ColdStartV13.V0903TimeTestMap
import ColdStartV13.VisitTerminalBetaFlatFreshLaw
import ColdStartV13.VisitTerminalBetaGaussianMassMeasure

namespace ColdStartV13.V0903TimeTape
open Filter Real MeasureTheory ProbabilityTheory ContinuousLinearMap
open ClockWeightedDivergence (divergence)
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos stdDensity_contDiff pairDensity)
open ColdStartV13.VisitTerminalBetaGaussianMassMeasure (HasGaussianMass)
open ColdStartV13.V0903TimeWindow (window)
open ColdStartV13.V0903TimeFreshPDE (extend)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped Topology ENNReal
noncomputable section
variable {S Y : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  {d : ℕ}
local notation "X" => Space d
local notation "Z" => (S×X)×X

theorem window_one (x:X) : window 1 0 x=stdDensity x := by
  simp [window,stdDensity]

private theorem unweight {A:Type*} [MeasurableSpace A] (m:Measure A) (f g:A→ℝ)
    (mf:Measurable f) (pf:∀x,0≤f x) :
    (∫x,g x ∂densityLaw m f)=(∫x,f x*g x ∂m) := by
  unfold densityLaw
  rw [integral_withDensity_eq_integral_toReal_smul mf.ennreal_ofReal (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x=>by simp only [ENNReal.toReal_ofReal (pf x),smul_eq_mul])

/-- Weak tangent on the actual original two-fresh tape. The s-derivative
is the sum of the pushed native full-tree velocity and the moving row
derivative. The measure (including both fresh factors) is the same on
both sides, before conditional projection. -/
theorem actual (m : Measure S) [SFinite m] [m.IsAddHaarMeasure] (gm:HasGaussianMass m)
    (μ : ℝ→Measure S) (f j : ℝ→S→ℝ) (V:S→S) {s:ℝ} (hf : ContDiff ℝ 1 (f s))
    (cv : ContDiff ℝ 1 V) {K:ℝ} (hK:0≤K) (vbd:∀z,‖V z‖≤K*(1+‖z‖))
    (law : ∀ᶠ t in 𝓝 s,μ t=densityLaw m (f t))
    (eq : ∀z,HasDerivAt (fun t=>log (f t z)) (-divergence V z-fderiv ℝ (log ∘ f s) z (V z)) s)
    {L U H a b:ℝ} (hL:0<L) (hU:0<U) (hH:0≤H) (ha:0<a) (hb:0<b)
    (hOld : ∀ᶠ t in 𝓝 s,Continuous (f t) ∧ Continuous (j t) ∧ ∀z,HasDerivAt (fun v=>f v z) (j t z) t ∧
      L*exp (-b*‖z‖^2)≤f t z ∧ f t z≤U*exp (-a*‖z‖^2) ∧ ‖j t z‖≤H*exp (-a*‖z‖^2))
    (T : ℝ→Z→L[ℝ]Y) (hT:ContDiffAt ℝ 1 T s) (φ:Y→ℝ) (hφ:ContDiff ℝ 2 φ)
    {B:ℝ} (hB:0≤B) (bd:∀y,‖φ y‖≤B ∧ ‖fderiv ℝ φ y‖≤B) :
    let P := fun t=>((μ t).prod (stdGaussian X)).prod (stdGaussian X)
    HasDerivAt (fun t=>∫y,φ y ∂(P t).map (T t))
      (∫z,fderiv ℝ φ (T s z) (T s ((V z.1.1,0),0)+deriv T s z) ∂P s) s := by
  intro P
  let F := fun t (z:S×X)=>f t z.1*window 1 0 z.2
  let G := fun t (z:Z)=>F t z.1*window 1 0 z.2
  let J := fun t (z:S×X)=>j t z.1*window 1 0 z.2
  let I := fun t (z:Z)=>J t z.1*window 1 0 z.2
  let W : Z→Z := V0903TimeFreshPDE.extend (show S×X→S×X from V0903TimeFreshPDE.extend V)
  let v₁ := m.prod (volume : Measure X)
  let v₂ := v₁.prod (volume : Measure X)
  let : v₁.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : v₂.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have gm₁ := VisitTerminalBetaGaussianMassMeasure.prod _ _ gm (VisitTerminalBetaGaussianMassMeasure.haar (A:=X))
  have gm₂ := VisitTerminalBetaGaussianMassMeasure.prod _ _ gm₁ (VisitTerminalBetaGaussianMassMeasure.haar (A:=X))
  have pw (x:X) : 0<window 1 0 x := window_one x ▸ stdDensity_pos x
  have cw : ContDiff ℝ 1 (window 1 (0:X)) := by
    rw [show window 1 (0:X)=stdDensity from funext window_one]
    exact stdDensity_contDiff.of_le (by norm_num)
  have pos := hOld.mono (fun t ht z=>(mul_pos hL (exp_pos _)).trans_le (ht.2.2 z).2.1)
  obtain ⟨l,pl,u,pu,h,ph,r,pr,b',pb,xj⟩ := V0903TimeFreshPDE.fresh_jet (d:=d) f j hL hU hH ha hb hOld
  obtain ⟨_,pl',u',pu',h',ph',r',pr',_,_,xk⟩ := V0903TimeFreshPDE.fresh_jet (d:=d) F J pl pu ph pr pb xj
  obtain ⟨cv₁,cf₁,d₁⟩ := V0903TimeFreshPDE.product f _ V s cv hf cw pos pw eq
  have pp : ∀ᶠ t in 𝓝 s,∀w:S×X,0<F t w := pos.mono fun _ h z=>mul_pos (h _) (pw _)
  obtain ⟨cv₂,cf₂,d₂⟩ := V0903TimeFreshPDE.product F _ (show S×X→S×X from V0903TimeFreshPDE.extend V) s cv₁ cf₁ cw pp pw d₁
  have pp' : ∀ᶠ t in 𝓝 s,∀w:Z,0<G t w := pp.mono fun _ h z=>mul_pos (h _) (pw _)
  have vbd' (z:Z) : ‖W z‖≤K*(1+‖z‖) := by
    have e : ‖W z‖=‖V z.1.1‖ := by simp [W,V0903TimeFreshPDE.extend,Prod.norm_def]
    rw [e];exact (vbd _).trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) ((norm_fst_le z.1).trans (norm_fst_le z))) hK)
  have dw := V0903TimeTestMap.actual v₂ gm₂ G I s W cf₂ cv₂ pp'.self_of_nhds vbd' d₂ pu'.le ph' pr'
    (xk.mono fun t ht=>⟨ht.1,ht.2.1,fun z=>⟨(ht.2.2 z).1,by
      rw [norm_of_nonneg ((mul_pos pl' (exp_pos _)).le.trans (ht.2.2 z).2.1)]
      exact (ht.2.2 z).2.2.1,(ht.2.2 z).2.2.2⟩⟩) T hT φ hφ hB bd
  have pLaw : ∀ᶠ t in 𝓝 s,P t=densityLaw v₂ (G t) := by
    filter_upwards [law,pos,hOld,pp,xj] with t lt pf hF pF hJ
    have mF : Measurable (F t) := hJ.1.measurable
    have e₁ := VisitTerminalBetaFlatFreshLaw.actual (E:=X) m (f t) hF.1.measurable (fun z=>(pf z).le)
    have e₂ := VisitTerminalBetaFlatFreshLaw.actual (E:=X) v₁ (F t) mF (fun z=>(pF z).le)
    have e' : F t=pairDensity (f t) := funext fun z=>congrArg (f t z.1*·) (window_one z.2)
    have e'' : G t=pairDensity (F t) := funext fun z=>congrArg (F t z.1*·) (window_one z.2)
    dsimp only [P];rw [lt,e₁,←e',e₂,e'']
  have tangent := unweight v₂ (G s) (fun z=>fderiv ℝ φ (T s z) (T s (W z)+deriv T s z)) (xk.self_of_nhds.1.measurable)
    (fun z=>(pp'.self_of_nhds z).le)
  rw [←pLaw.self_of_nhds] at tangent
  apply (dw.congr_deriv tangent.symm).congr_of_eventuallyEq
  filter_upwards [pLaw,pp',xk] with t lt pf hc
  rw [integral_map (T t).continuous.measurable.aemeasurable hφ.continuous.aestronglyMeasurable,lt,
    unweight _ _ _ hc.1.measurable (fun z=>(pf z).le)]

end
end ColdStartV13.V0903TimeTape
#assert_standard_axioms ColdStartV13.V0903TimeTape.actual
