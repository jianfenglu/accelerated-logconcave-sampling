import ColdStartV13.V0903TimeCompactJets
import ColdStartV13.V0903TimeLogPayment
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace ColdStartV13.V0903TimeSplitPayment
open MeasureTheory Real ContinuousLinearMap
open VisitFiniteGaussianProjection (TameRatio)
open VisitTerminalBetaGaussianMassMeasure (HasGaussianMass)
open RelativeDeBruijn (densityLaw logRatio)
noncomputable section
variable {A E Z:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace A] [BorelSpace A] in
private theorem pull_jets (D:A→L[ℝ]E) (φ:E→ℝ) (cφ:ContDiff ℝ 2 φ) {K:ℝ} (hK:0≤K)
    (bd:∀x,‖fderiv ℝ φ x‖≤K ∧ ‖fderiv ℝ (fderiv ℝ φ) x‖≤K) :
    ∃B,∀x,‖fderiv ℝ (φ ∘ D) x‖≤B ∧ ‖fderiv ℝ (fderiv ℝ (φ ∘ D)) x‖≤B := by
  refine ⟨K*‖D‖+K*‖D‖^2,fun x=>⟨?_,?_⟩⟩
  · rw [fderiv_comp _ (cφ.differentiable (by norm_num) _) D.differentiableAt,D.fderiv]
    exact ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (bd _).1 (norm_nonneg _))).trans (le_add_of_nonneg_right (by positivity))
  · have ds (ψ:A→ℝ) (y:A) : ‖fderiv ℝ (fderiv ℝ ψ) y‖=‖iteratedFDeriv ℝ 2 ψ y‖ := by
      rw [←norm_iteratedFDeriv_one (𝕜:=ℝ) (f:=fderiv ℝ ψ),norm_iteratedFDeriv_fderiv]
    have ds' (ψ:E→ℝ) (y:E) : ‖fderiv ℝ (fderiv ℝ ψ) y‖=‖iteratedFDeriv ℝ 2 ψ y‖ := by
      rw [←norm_iteratedFDeriv_one (𝕜:=ℝ) (f:=fderiv ℝ ψ),norm_iteratedFDeriv_fderiv]
    rw [ds,D.iteratedFDeriv_comp_right cφ _ (by norm_num)]
    have hh := ContinuousMultilinearMap.norm_compContinuousLinearMap_le (iteratedFDeriv ℝ 2 φ (D x)) (fun _=>D)
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hh
    apply hh.trans
    rw [←ds']
    exact (mul_le_mul_of_nonneg_right (bd _).2 (sq_nonneg _)).trans (le_add_of_nonneg_left (by positivity))

/-- The same fixed post-read may be the identity or the terminal shear
and projection. Signed moving-coordinate IBP is performed *before*
testing a relative log, so the uncontrolled Hessian of that log is
never an integrability assumption. All three currents live on P. -/
theorem actual (m:Measure E) (gm:HasGaussianMass m) (P:Measure Z) [IsProbabilityMeasure P]
    (T U B G:Z→A) (mt:Measurable T) (u:MemLp U 2 P) (b:MemLp B 2 P) (g:MemLp G 2 P)
    (mu:Measurable U) (mb:Measurable B) (mg:Measurable G) (D:A→L[ℝ]E)
    (p q j:E→ℝ) (cp:Continuous p) (cj:Continuous j) (hp:P.map (D ∘ T)=densityLaw m p)
    (tq:TameRatio q 1) (cq:ContDiff ℝ 2 (log ∘ q)) (lcp:ContDiff ℝ 2 (log ∘ p))
    {C:ℝ} (hC:0≤C) (r:ℕ) (score:∀x,‖fderiv ℝ (log ∘ p) x‖≤C*(1+‖x‖)^r)
    {l₀ u₀ a₀ b₀ H:ℝ} (hl:0<l₀) (hu:0<u₀) (ha:0<a₀) (hb:0<b₀) (hH:0≤H)
    (env:∀x,l₀*exp (-b₀*‖x‖^2)≤p x ∧ p x≤u₀*exp (-a₀*‖x‖^2) ∧ ‖j x‖≤H*exp (-a₀*‖x‖^2))
    (weak:∀φ:E→ℝ,ContDiff ℝ 2 φ→∀K:ℝ,0≤K→(∀y,‖φ y‖≤K ∧ ‖fderiv ℝ φ y‖≤K)→
      (∫x,φ x*j x ∂m)=(∫z,fderiv ℝ φ (D (T z)) (D (U z+B z)) ∂P))
    (row:∀ψ:A→ℝ,ContDiff ℝ 2 ψ→∀K:ℝ,(∀y,‖fderiv ℝ ψ y‖≤K ∧ ‖fderiv ℝ (fderiv ℝ ψ) y‖≤K)→
      (∫z,fderiv ℝ ψ (T z) (B z) ∂P)=(∫z,fderiv ℝ ψ (T z) (G z) ∂P)) :
    (∫x,j x*logRatio p q x ∂m)=(∫z,fderiv ℝ (logRatio p q) (D (T z)) (D (U z+G z)) ∂P) := by
  apply V0903TimeLogPayment.actual m gm P (D ∘ T) (fun z=>D (U z+G z))
    (D.continuous.measurable.comp mt) (D.continuous.measurable.comp (mu.add mg)) ((u.add g).continuousLinearMap_comp D)
    p q j cp cj hp tq cq lcp hC r score hl hu ha hb hH env
  intro φ cφ sφ
  obtain ⟨K,hK,bd⟩ := V0903TimeCompactJets.bounded φ cφ sφ
  obtain ⟨M,b'⟩ := pull_jets D φ cφ hK (fun y=>(bd y).2)
  let ψ := φ ∘ D
  have dψ (x:A) : fderiv ℝ ψ x=(fderiv ℝ φ (D x)).comp D :=
    ((cφ.differentiable (by norm_num) _).hasFDerivAt.comp x D.hasFDerivAt).fderiv
  have W := weak φ cφ K hK (fun y=>⟨(bd y).1,(bd y).2.1⟩)
  have R := row ψ (cφ.comp D.contDiff) M b'
  let F := fun (x:Z) (y:A)=>fderiv ℝ ψ (T x) y
  have iF (V:Z→A) (hV:MemLp V 2 P) (mV:Measurable V) : Integrable (fun z=>F z (V z)) P := by
    have cA : Continuous (fun z:(A→L[ℝ]ℝ)×A=>z.1 z.2) := continuous_fst.clm_apply continuous_snd
    apply (((hV.integrable (by norm_num)).norm).const_mul M).mono'
      (cA.measurable.comp ((((cφ.comp D.contDiff).continuous_fderiv (by norm_num)).measurable.comp mt).prodMk mV)).aestronglyMeasurable
    exact ae_of_all _ fun z=>((fderiv ℝ ψ (T z)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (b' _).1 (norm_nonneg _))
  change (∫z,F z (B z) ∂P)=(∫z,F z (G z) ∂P) at R
  have sum (V:Z→A) (hV:MemLp V 2 P) (mV:Measurable V) :
      (∫z,fderiv ℝ φ (D (T z)) (D (U z+V z)) ∂P)=(∫z,F z (U z) ∂P)+(∫z,F z (V z) ∂P) := by
    rw [←integral_add (iF U u mu) (iF V hV mV)]
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by simp only [F,dψ,comp_apply,map_add]
  exact W.trans ((sum B b mb).trans ((congrArg (fun z=>(∫w,F w (U w) ∂P)+z) R).trans (sum G g mg).symm))
end
end ColdStartV13.V0903TimeSplitPayment
#assert_standard_axioms ColdStartV13.V0903TimeSplitPayment.actual
