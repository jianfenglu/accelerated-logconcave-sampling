import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticRandomPosterior
import ColdStartV13.KineticRandomShiftedPlane

/-! The integrated source plane with the original position entropy and costs. -/
namespace ColdStartV13.KineticRandomPlaneMeasure
open MeasureTheory ProbabilityTheory InformationTheory Set Filter InnerProductSpace
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint ColdStartV13.GaussianPosterior
open ColdStartV13.SourceShiftedPlane ColdStartV13.KineticRandomPosterior
open ColdStartV13.KineticRandomShiftedPlane
open ColdStartV13.GibbsCurvature ColdStartV13.EntropyJacobian
open ColdStartV13.ShiftedPlane ColdStartV13.ScoreAlgebra ColdStartV13.HeatPosteriorUpper
open scoped ENNReal RealInnerProductSpace ProbabilityTheory MeasureTheory
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The posterior mixture under the selected noisy-position plan has
the original prior exactly, including when both endpoints are retained. -/
theorem randomized_posterior_prior (p : Measure E) [IsProbabilityMeasure p]
    {v : ℝ} (hv : 0 < v) (K : Kernel E E) [IsMarkovKernel K] :
    (((heatLaw p v) ⊗ₘ K) ⊗ₘ
      (posteriorKernel p (Real.sqrt v)).comap Prod.fst measurable_fst).snd = p := by
  let μ := p.prod (stdGaussian E)
  let Y := fun z : E×E => z.1+Real.sqrt v • z.2
  have hY : Measurable Y := by unfold Y; fun_prop
  let A := fun z : (E×E)×E => ((Y z.1,z.2),z.1.1)
  have hA : Measurable A := by unfold A; fun_prop
  let σ := μ ⊗ₘ K.comap Y hY
  have h := randomized_gaussian_posterior p (X:=id) measurable_id hv K
  dsimp only at h
  simp only [Measure.map_id,id_eq] at h
  change σ.map A = _ at h
  rw [← h, Measure.snd,Measure.map_map measurable_snd hA]
  change σ.map ((Prod.fst : E×E→E) ∘ (Prod.fst : (E×E)×E→E×E)) = p
  rw [← Measure.map_map measurable_fst measurable_fst]
  have hfst : σ.map Prod.fst = μ := Measure.fst_compProd μ (K.comap Y hY)
  rw [hfst,← Measure.fst]
  unfold μ
  rw [Measure.fst_prod]

/-- The literal lower bound after integrating the random crossed
plane: original relative entropy, original mean force gap, original
marginal Fisher, and mixed likelihood/crossed force on the lifted plan. -/
theorem randomized_shifted_plane_cost
    {U V : E→ℝ} (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    (hTail : DensityTail (normalizedDensity U))
    {m : ℝ} {L : NNReal} (hm : 0 < m) (hSC : StrongConvexOn (univ : Set E) m V)
    (hLip : LipschitzWith L (fderiv ℝ V))
    {v ξ : ℝ} (hv : 0 < v) (hξ : 0 < ξ) (hwindow : 2*ξ*v ≤ 1)
    (K : Kernel E E) [IsMarkovKernel K] (g : E→E) :
    let p := gibbs U
    let q := gibbs V
    letI : IsProbabilityMeasure p := gibbs_probability hIU
    let Γ := heatLaw p v ⊗ₘ K
    let J := Γ ⊗ₘ (posteriorKernel p (Real.sqrt v)).comap Prod.fst measurable_fst
    let l := fun z : E×E =>
      Real.log (HeatEquation.density p v z.1)-Real.log (HeatEquation.density q v z.2)
    let cross := fun a : (E×E)×E => inner ℝ (a.1.1-a.1.2) (g a.2)
    let gap := fun x => forceGap V x (gradient V x) (g x) ξ
    let FI := fun x => ‖gradient V x-gradient U x‖^2
    Integrable (gibbsLogRatio U V) p → Integrable gap p → Integrable FI p →
      Integrable l Γ → Integrable cross J →
    (klDiv p q).toReal-(∫ x, gap x ∂p)-v*(∫ x, FI x ∂p) ≤
      (∫ z, l z ∂Γ)+(∫ a, cross a ∂J) := by
  dsimp only
  let p := gibbs U
  let q := gibbs V
  let : IsProbabilityMeasure p := gibbs_probability hIU
  let : IsProbabilityMeasure q := gibbs_probability hIV
  let Γ := heatLaw p v ⊗ₘ K
  let LK := posteriorKernel p (Real.sqrt v)
  let J := Γ ⊗ₘ LK.comap (Prod.fst : E×E→E) measurable_fst
  let l := fun z : E×E =>
    Real.log (HeatEquation.density p v z.1)-Real.log (HeatEquation.density q v z.2)
  let cross := fun a : (E×E)×E => inner ℝ (a.1.1-a.1.2) (g a.2)
  let gap := fun x => forceGap V x (gradient V x) (g x) ξ
  let FI := fun x => ‖gradient V x-gradient U x‖^2
  change Integrable (gibbsLogRatio U V) p → Integrable gap p → Integrable FI p →
    Integrable l Γ → Integrable cross J →
    (klDiv p q).toReal-(∫ x, gap x ∂p)-v*(∫ x, FI x ∂p) ≤ (∫ z, l z ∂Γ)+(∫ a, cross a ∂J)
  intro hLog hGap hFI hL hC
  have hdP : J.map Prod.snd = p := randomized_posterior_prior p hv K
  have liftI {f : E→ℝ} (hf : Integrable f p) : Integrable (f ∘ Prod.snd) J := by
    let H := show Integrable f (J.map Prod.snd) from hdP.symm ▸ hf
    exact (integrable_map_measure H.aestronglyMeasurable measurable_snd.aemeasurable).1 H
  have liftE {f : E→ℝ} (hf : Integrable f p) :
      (∫ a, (f ∘ Prod.snd) a ∂J) = ∫ x, f x ∂p := by
    let H := show Integrable f (J.map Prod.snd) from hdP.symm ▸ hf
    calc
      _ = ∫ x, f x ∂(J.map Prod.snd) := (integral_map measurable_snd.aemeasurable H.aestronglyMeasurable).symm
      _ = _ := by rw [hdP]
  let F := fun a : (E×E)×E => conclusionIntegrand U V ξ v a.2 (g a.2) (a.1.2-a.1.1)
  have hF : F = (((gibbsLogRatio U V ∘ Prod.snd)-cross)-(gap ∘ Prod.snd))-
        (fun a => v*(FI ∘ Prod.snd) a) := by
    funext a
    unfold F conclusionIntegrand cross gap FI
    simp only [Pi.sub_apply,Function.comp_apply,inner_sub_left,inner_sub_right]
    rw [real_inner_comm (g a.2) a.1.2,real_inner_comm (g a.2) a.1.1]
    ring
  have hF₁ := liftI hLog
  have hF₂ := liftI hGap
  have hF₃ := (liftI hFI).const_mul v
  have hI : Integrable F J := hF.symm ▸ (((hF₁.sub hC).sub hF₂).sub hF₃)
  change Integrable (fun a : (E×E)×E =>
    conclusionIntegrand U V ξ v a.2 (g a.2) (a.1.2-a.1.1)) J at hI
  have h := integrated_random_shifted_plane hU hV hIU hIV hTail hm hSC hLip hv hξ hwindow K g hI hL
  change (∫ a, F a ∂J) ≤ ∫ z, l z ∂Γ at h
  rw [hF] at h
  simp only [Pi.sub_apply] at h
  have hL₁ : (∫ a, ((gibbsLogRatio U V ∘ Prod.snd) a-cross a) ∂J) =
       (∫ a, (gibbsLogRatio U V ∘ Prod.snd) a ∂J)-(∫ a, cross a ∂J) := integral_sub hF₁ hC
  have hL₂ : (∫ a, ((gibbsLogRatio U V ∘ Prod.snd) a-cross a)-(gap ∘ Prod.snd) a ∂J) =
       (∫ a, ((gibbsLogRatio U V ∘ Prod.snd) a-cross a) ∂J)-(∫ a, (gap ∘ Prod.snd) a ∂J) :=
       integral_sub (hF₁.sub hC) hF₂
  have hL₃ : (∫ a, ((gibbsLogRatio U V ∘ Prod.snd) a-cross a)-(gap ∘ Prod.snd) a-v*(FI ∘ Prod.snd) a ∂J) =
       (∫ a, ((gibbsLogRatio U V ∘ Prod.snd) a-cross a)-(gap ∘ Prod.snd) a ∂J)-
         (∫ a, v*(FI ∘ Prod.snd) a ∂J) :=
       integral_sub ((hF₁.sub hC).sub hF₂) hF₃
  rw [hL₃,hL₂,hL₁,integral_const_mul,liftE hLog,liftE hGap,liftE hFI] at h
  have hAbs : p ≪ q := (tilted_absolutelyContinuous _ _).trans (absolutelyContinuous_tilted hIV)
  have hEnt : (klDiv p q).toReal = ∫ x, gibbsLogRatio U V x ∂p := by
    rw [toReal_klDiv_of_measure_eq hAbs (by simp)]
    exact integral_congr_ae (gibbsLogRatio_ae U V hU.continuous hIU hIV)
  rw [hEnt]
  linarith only [h]

end
end ColdStartV13.KineticRandomPlaneMeasure

#print axioms ColdStartV13.KineticRandomPlaneMeasure.randomized_shifted_plane_cost

#assert_standard_axioms ColdStartV13.KineticRandomPlaneMeasure.randomized_posterior_prior
#assert_standard_axioms ColdStartV13.KineticRandomPlaneMeasure.randomized_shifted_plane_cost
