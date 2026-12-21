import ColdStartV13.V0903TimeScoreCoordinates
import ColdStartV13.V0903TimeNativeLog
import ColdStartV13.V0903TimeAnalyticRead
import ColdStartV13.V0903TimeKeptScore

namespace ColdStartV13.V0903TimeOriginalSign
open Real Filter MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open V0903TimePhysicalKL
open VisitArrayConditioning (Space ArraySpace)
open VisitNativeAncestralDensity (State vol)
open VisitTerminalRankLift (gain)
open VisitTerminalPaddedFrame (act ncol)
open VisitTerminalFrozenSide (side slot)
open VisitTerminalOriginalPhaseVectors (momentum)
open VisitSubarrayCoordinates (spareCompletion)
open VisitFiniteGaussianProjection (TameRatio)
open VisitPostChartFourthTransport (fourth)
open ExponentialSquareMoment (HasMoment)
open RelativeDeBruijn (densityLaw logRatio)
open V0903TimeTwoNoise (shear)
open VisitTerminalBetaGaussianMassMeasure (HasGaussianMass)
open scoped ContDiff Topology
noncomputable section
variable {m d:ℕ}
local notation "X" => Space d
local notation "S" => State d (m+1)
local notation "Z" => (S×X)×X
local notation "A" => (X×X)×X
local notation "E" => X×X

/-- The core signed current equality, separated from construction of the
retained positive smooth density's spatial log-jet. Its analytic premise
does not mention either entropy derivative or a time current. -/
theorem tested (μ:ℝ→Measure S) (s:ℝ) [IsProbabilityMeasure (μ s)] (mom:HasMoment (μ s))
    (f j:ℝ→S→ℝ) (η:ℝ→Fin m→ℝ) (i:Fin m) {p:ℝ} (hp:10≤p) (hi:0<η s i)
    (hη:ContDiffAt ℝ 1 η s) (hc:ContDiffAt ℝ 1 (fun t=>spareCompletion (η t)) s)
    (mass:∑k,(η s k)^2≤1/128) (fa:ContDiff ℝ ω (f s)) (pf:∀z,0<f s z) (tf:TameRatio (f s) 1)
    (f4:fourth (μ s) (f s)≠⊤)
    (law:∀ᶠ t in 𝓝 s,μ t=densityLaw (vol d (m+1)) (f t))
    {L U H a b:ℝ} (hL:0<L) (hU:0<U) (hH:0≤H) (ha:0<a) (hb:0<b)
    (old:∀ᶠ t in 𝓝 s,Continuous (f t) ∧ Continuous (j t) ∧ ∀z,HasDerivAt (fun r=>f r z) (j t z) t ∧
      L*exp (-b*‖z‖^2)≤f t z ∧ f t z≤U*exp (-a*‖z‖^2) ∧ ‖j t z‖≤H*exp (-a*‖z‖^2))
    (V:S→S) (cv:ContDiff ℝ 1 V) {K:ℝ} (hK:0≤K) (vbd:∀z,‖V z‖≤K*(1+‖z‖))
    (pde:∀z,HasDerivAt (fun t=>log (f t z))
      (-ClockWeightedDivergence.divergence V z-fderiv ℝ (log ∘ f s) z (V z)) s)
    (g:A→ℝ) (q:E→ℝ) (tg:TameRatio g 1) (tq:TameRatio q 1)
    (cg:ContDiff ℝ 2 (log ∘ g)) (cq:ContDiff ℝ 2 (log ∘ q))
    (regular:∀w:A→ℝ, Continuous w → (∀x,0<w x) →
      moved μ η i (gain p) s=densityLaw (((volume:Measure X).prod (volume:Measure X)).prod (volume:Measure X)) w →
      ContDiff ℝ 2 (log ∘ w) ∧ ∃K≥0,∃r:ℕ,∀x,‖fderiv ℝ (log ∘ w) x‖≤K*(1+‖x‖)^r) :
    let b₀:=gain p
    let ν:=(volume : Measure X).prod (volume : Measure X)
    let baseVol:=ν.prod (volume : Measure X)
    let B:=((μ s).prod (stdGaussian X)).prod (stdGaussian X)
    let T:=fun t=>fullRead (d:=d) (η t) i b₀
    let D: A→L[ℝ]E := (shear (1/2)).prodMap (ContinuousLinearMap.id ℝ X)
    let F₀:=normalized volume V0903TimePhysicalDrop.keep.symm (integrand f η i b₀ 1 0) s
    let F₁:=normalized (vol d (m+1)) V0903TimePhysicalDrop.projected.symm
      (integrand f η i b₀ (1/2) (fst ℝ X (ArraySpace (m+1) d))) s
    let W:=V0903TimeNativeLog.current η i s b₀ V (f s)
    let J:=fun t=>(klDiv (moved μ η i b₀ t) (densityLaw baseVol g)).toReal
    let Q:=fun t=>(klDiv (kept μ η i b₀ t) (densityLaw ν q)).toReal
    ((B.map (T s)=densityLaw baseVol F₀ ∧ V0903TimeScoreCoordinates.Domain («X»:=X) baseVol F₀ g) ∧
      (B.map (D.comp (T s))=densityLaw ν F₁ ∧ V0903TimeScoreCoordinates.Domain («X»:=X) ν F₁ q)) ∧
    MemLp W 2 B ∧
    HasDerivAt (J-Q)
      ((∫z,fderiv ℝ (logRatio F₀ g) (T s z) (W z) ∂B)-
       (∫z,fderiv ℝ (logRatio F₁ q) (D (T s z)) (D (W z)) ∂B)) s := by
  intro b₀ ν baseVol B T D F₀ F₁ W J Q
  let d₀:=tangent volume V0903TimePhysicalDrop.keep.symm (integrand f η i b₀ 1 0) s
  let d₁:=tangent (vol d (m+1)) V0903TimePhysicalDrop.projected.symm
    (integrand f η i b₀ (1/2) (fst ℝ X (ArraySpace (m+1) d))) s
  have p₀:0<p:=by linarith
  have b₂:b₀^2<1 := by
    change (sqrt (p/(1+p)))^2<1
    rw [sq_sqrt (by positivity)]
    exact (div_lt_one (by positivity)).2 (by linarith)
  have nt:=native μ η i b₂ hi hη hc f j law hL hU hH ha hb old g q tg tq
  obtain ⟨_,_,dJ,_,⟨l₀,c₀,d₀c,fp₀,te₀,l,pl,u,pu,a',pa,b',pb,H',pH,bd⟩,
      ⟨l₁,c₁,d₁c,fp₁,te₁,l',pl',u',pu',aa,pa',bb,pb',hh,ph',bd'⟩⟩ := nt
  have eq₀ (t:ℝ) : moved μ η i b₀ t=(((μ t).prod (stdGaussian X)).prod (stdGaussian X)).map (T t) :=
    congrArg (fun R=>(((μ t).prod (stdGaussian X)).prod (stdGaussian X)).map R) (funext (fun z=>(fullRead_apply (η t) i b₀ z).symm))
  have eq₁ (t:ℝ) : kept μ η i b₀ t=(((μ t).prod (stdGaussian X)).prod (stdGaussian X)).map (D.comp (T t)) :=
    congrArg (fun R=>(((μ t).prod (stdGaussian X)).prod (stdGaussian X)).map R) (funext (fun z=>(keptRead_apply (η t) i b₀ z).symm))
  have gmX:=VisitTerminalBetaGaussianMassMeasure.haar («A»:=X)
  have gmE:=VisitTerminalBetaGaussianMassMeasure.prod _ _ gmX gmX
  have gmA:=VisitTerminalBetaGaussianMassMeasure.prod _ _ gmE gmX
  have gmS:=VisitTerminalBetaGaussianMassMeasure.prod (volume : Measure X) (volume : Measure (ArraySpace (m+1) d))
    gmX VisitTerminalBetaGaussianMassMeasure.haar
  let : (vol d (m+1)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have cF:ContDiff ℝ 2 (f s):=fa.of_le (by simp)
  have mc:TameRatio (f s) 1:=tf
  obtain ⟨la,Ga,ha',r,ba⟩:=regular F₀ c₀ fp₀ l₀
  let vₓ: S→L[ℝ]X:=fst ℝ X (ArraySpace (m+1) d)+(1/2:ℝ) • mean (η s) i
  let vₒ: S→L[ℝ]X:=b₀ • activeMap (η s)
  have keptLaw : B.map (fun z:Z=>(vₓ z.1.1+((1/2:ℝ)*η s i) • z.1.2, vₒ z.1.1+sqrt (1-b₀^2) • z.2))=densityLaw ν F₁ := by
    rw [←l₁,eq₁]
    apply congrArg (fun R=>B.map R)
    exact funext (fun z=>(kept_window (η s) i b₀ z).symm)
  obtain ⟨lc,Gc,hGc,bc⟩:=V0903TimeKeptScore.actual (μ s) vₓ vₒ vₓ.continuous.measurable vₒ.continuous.measurable
    (mul_pos (by norm_num) hi) (sqrt_pos.mpr (sub_pos.mpr b₂)) F₁ c₁ fp₁ keptLaw
  have rt:=reads_smooth (d:=d) η i b₀ s hη hc
  have hVelPrice:=hK
  have hRead {Y:Type}[NormedAddCommGroup Y][NormedSpace ℝ Y][MeasurableSpace Y][BorelSpace Y]
      (R:ℝ→Z→L[ℝ]Y) (cr:ContDiffAt ℝ 1 R s) (σ:Measure Y) (v:Y→ℝ)
      (weak:∀φ:Y→ℝ,Measurable φ→∀K:ℝ,0≤K→(∀x,‖φ x‖≤K)→
        HasDerivAt (fun t=>∫y,φ y ∂(((μ t).prod (stdGaussian X)).prod (stdGaussian X)).map (R t)) (∫x,φ x*v x ∂σ) s) :
      tapeReads σ v B R V s := by
    intro φ cφ K hK bd
    exact (weak φ cφ.continuous.measurable K hK (fun y=>(bd y).1)).unique
      (V0903TimeTape.actual (vol d (m+1)) gmS μ f j V (cF.of_le (by norm_num)) cv hVelPrice vbd law pde hL hU hH ha hb old R cr φ cφ hK bd)
  have read₀:tapeReads baseVol d₀ B T V s := hRead (Y:=A) T rt.1 baseVol d₀ (by
    intro φ hφ K hK hB;simpa only [eq₀] using te₀ φ hφ K hK hB)
  have read₁:tapeReads ν d₁ B (fun t=>D.comp (T t)) V s := hRead (Y:=E) (fun t=>D.comp (T t)) rt.2 ν d₁ (by
    intro φ hφ K hK hB;simpa only [eq₁] using te₁ φ hφ K hK hB)
  have pay₀ := V0903TimeNativeLog.actual (μ s) mom (f s) law.self_of_nhds cF pf mc f4 V cv.continuous hK vbd η i s b₀
    hη hc (mass.trans_lt (by norm_num)) (ContinuousLinearMap.id ℝ A) baseVol gmA F₀ g d₀ c₀ d₀c tg cg la ha' r ba
    pl pu pa pb pH bd ((eq₀ s).symm.trans l₀) (by simpa only [id_comp] using read₀)
  have pay₁:=V0903TimeNativeLog.actual (μ s) mom (f s) law.self_of_nhds cF pf mc f4 V cv.continuous hK vbd η i s b₀
    hη hc (mass.trans_lt (by norm_num)) D ν gmE F₁ q d₁ c₁ d₁c tq cq lc hGc 1
    (by simpa only [pow_one] using bc) pl' pu' pa' pb' ph' bd' ((eq₁ s).symm.trans l₁) read₁
  refine ⟨⟨⟨(eq₀ s).symm.trans l₀,V0903TimeScoreCoordinates.complete baseVol gmA F₀ g c₀ fp₀ la cg tg pu pa ha' r
    (fun y=>(bd y).2.1) ba⟩,⟨(eq₁ s).symm.trans l₁,V0903TimeScoreCoordinates.complete ν gmE F₁ q c₁ fp₁ lc cq tq
    pu' pa' hGc 1 (fun y=>(bd' y).2.1) (by simpa only [pow_one] using bc)⟩⟩,pay₀.1,?_⟩
  apply dJ.congr_deriv
  exact congrArg₂ (·-·) pay₀.2 pay₁.2


/-- Exact signed physical entropy-current identity on the original law.
Both terms on the right are differentials at the *same sample*, and the
lower term acts on the shear of exactly the same corrected velocity.
The precision has not been averaged and no entropy rate is supplied
as a premise. -/
theorem actual (μ:ℝ→Measure S) (s:ℝ) [IsProbabilityMeasure (μ s)] (mom:HasMoment (μ s))
    (f j:ℝ→S→ℝ) (η:ℝ→Fin m→ℝ) (i:Fin m) {p:ℝ} (hp:10≤p) (hi:0<η s i)
    (hη:ContDiffAt ℝ 1 η s) (hc:ContDiffAt ℝ 1 (fun t=>spareCompletion (η t)) s)
    (mass:∑k,(η s k)^2≤1/128) (fa:ContDiff ℝ ω (f s)) (pf:∀z,0<f s z) (tf:TameRatio (f s) 1)
    (f4:fourth (μ s) (f s)≠⊤)
    (jet:∀j,∃K≥1,∀x,‖iteratedFDeriv ℝ j (f s) x‖≤K*(1+‖x‖)^((j+1)*j)*f s x)
    (law:∀ᶠ t in 𝓝 s,μ t=densityLaw (vol d (m+1)) (f t))
    {L U H a b:ℝ} (hL:0<L) (hU:0<U) (hH:0≤H) (ha:0<a) (hb:0<b)
    (old:∀ᶠ t in 𝓝 s,Continuous (f t) ∧ Continuous (j t) ∧ ∀z,HasDerivAt (fun r=>f r z) (j t z) t ∧
      L*exp (-b*‖z‖^2)≤f t z ∧ f t z≤U*exp (-a*‖z‖^2) ∧ ‖j t z‖≤H*exp (-a*‖z‖^2))
    (V:S→S) (cv:ContDiff ℝ 1 V) {K:ℝ} (hK:0≤K) (vbd:∀z,‖V z‖≤K*(1+‖z‖))
    (pde:∀z,HasDerivAt (fun t=>log (f t z))
      (-ClockWeightedDivergence.divergence V z-fderiv ℝ (log ∘ f s) z (V z)) s)
    (g:A→ℝ) (q:E→ℝ) (tg:TameRatio g 1) (tq:TameRatio q 1)
    (cg:ContDiff ℝ 2 (log ∘ g)) (cq:ContDiff ℝ 2 (log ∘ q)) :
    let b₀:=gain p
    let ν:=(volume : Measure X).prod (volume : Measure X)
    let baseVol:=ν.prod (volume : Measure X)
    let B:=((μ s).prod (stdGaussian X)).prod (stdGaussian X)
    let T:=fun t=>fullRead (d:=d) (η t) i b₀
    let D: A→L[ℝ]E := (shear (1/2)).prodMap (ContinuousLinearMap.id ℝ X)
    let F₀:=normalized volume V0903TimePhysicalDrop.keep.symm (integrand f η i b₀ 1 0) s
    let F₁:=normalized (vol d (m+1)) V0903TimePhysicalDrop.projected.symm
      (integrand f η i b₀ (1/2) (fst ℝ X (ArraySpace (m+1) d))) s
    let W:=V0903TimeNativeLog.current η i s b₀ V (f s)
    let J:=fun t=>(klDiv (moved μ η i b₀ t) (densityLaw baseVol g)).toReal
    let Q:=fun t=>(klDiv (kept μ η i b₀ t) (densityLaw ν q)).toReal
    ((B.map (T s)=densityLaw baseVol F₀ ∧ V0903TimeScoreCoordinates.Domain («X»:=X) baseVol F₀ g) ∧
      (B.map (D.comp (T s))=densityLaw ν F₁ ∧ V0903TimeScoreCoordinates.Domain («X»:=X) ν F₁ q)) ∧
    MemLp W 2 B ∧
    HasDerivAt (J-Q)
      ((∫z,fderiv ℝ (logRatio F₀ g) (T s z) (W z) ∂B)-
       (∫z,fderiv ℝ (logRatio F₁ q) (D (T s z)) (D (W z)) ∂B)) s := by
  apply tested μ s mom f j η i hp hi hη hc mass fa pf tf f4 law hL hU hH ha hb old V cv hK vbd pde g q tg tq cg cq
  exact fun F c pos lawF=>V0903TimeAnalyticRead.retained (μ s) (f s) law.self_of_nhds fa pf tf jet (η s) i mass hp F c pos lawF

end
end ColdStartV13.V0903TimeOriginalSign
#assert_standard_axioms ColdStartV13.V0903TimeOriginalSign.actual
