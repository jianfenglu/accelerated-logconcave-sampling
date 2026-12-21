import ColdStartV13.VisitMeanForceSourceWeak
import ColdStartV13.VisitCoefficientCompactMotion
import ColdStartV13.VisitImpulseLocalRawMoments

/-! Bounded compact raw tests satisfy the local domination required for
signed weak differentiation on the original physical source. No global
pointwise Gaussian-reference domination of a pushed leaf test is assumed. -/
namespace ColdStartV13.VisitMeanForceCompactSource
open MeasureTheory ProbabilityTheory Set Filter
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientTransportEnergy ColdStartV13.VisitCoefficientCompactMotion
open ColdStartV13.VisitCoefficientScoreMotion ColdStartV13.VisitMeanForceSourceWeak
open scoped Topology ENNReal
noncomputable section
variable {m d:ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "Γ" => stdGaussian Y

theorem compact_integrable {A:Type*} [TopologicalSpace A] [MeasurableSpace A]
    [BorelSpace A] (ρ:Measure A) [IsFiniteMeasure ρ]
    {C:Set A} (hC:IsCompact C) {f:A→ℝ} (hf:Continuous f)
    (hz:∀x∉C,f x=0):Integrable f ρ:=by
  obtain ⟨K,hK⟩:=hC.exists_bound_of_continuousOn hf.continuousOn
  refine (integrable_const (max K 0)).mono' hf.aestronglyMeasurable ?_
  exact ae_of_all _ fun x=>by
    by_cases hx:x∈C
    · exact (hK x hx).trans (le_max_left _ _)
    · rw [hz x hx,norm_zero]
      exact le_max_right _ _

theorem actual (μ:Measure X) [IsProbabilityMeasure μ] {β t:ℝ}
    (hb:0<β) (hβ:β^2<1) (e h:ℝ→Fin m→ℝ) (J:Set ℝ) (hJ:J∈𝓝 t)
    (hc:IsCompact J)
    (he:∀s∈J,∀i,HasDerivAt (fun r=>e r i) (h s i) s)
    (hh:∀i,ContinuousOn (fun s=>h s i) J)
    (hlen:∀s∈J,(∑ i,e s i^2)=β^2)
    (g:Y→ℝ) (hg:ContDiff ℝ 1 g) (hs:HasCompactSupport g):
    HasDerivAt (fun s=>∫y,g y ∂rawLaw μ β (e s))
      (∫y,fderiv ℝ g y (velocity μ β (e t) (h t) y) ∂rawLaw μ β (e t)) t:=by
  have ht:=mem_of_mem_nhds hJ
  let C:=tsupport g
  let w:=velocity μ β (e t) (h t)
  let ρ:=rawLaw μ β (e t)
  let : IsProbabilityMeasure ρ:=VisitImpulseLocalRawMoments.probability μ β (e t)
  have hC:IsCompact C:=hs
  have hz (y:Y) (hy:y∉C):g y=0:=image_eq_zero_of_notMem_tsupport hy
  have hzD (y:Y) (hy:y∉C):fderiv ℝ g y=0:=
    image_eq_zero_of_notMem_tsupport (fun h=>hy (tsupport_fderiv_subset ℝ h))
  have hec:∀i,ContinuousOn (fun s=>e s i) J:=
    fun i s hsj=>(he s hsj i).continuousAt.continuousWithinAt
  have hWeight:ContinuousOn (fun q:ℝ×Y=>weight μ β (e q.1) q.2) (J ×ˢ univ):=
    wt_cont μ hβ hec
  have hWS:ContinuousOn (fun q:ℝ×Y=>velocity μ β (e q.1) (h q.1) q.2) (J ×ˢ univ):=
    w_cont μ hβ hec hh
  have hwt:Continuous (weight μ β (e t)):=fixed_law_slice ht hWeight
  have hw:Continuous w:=fixed_law_slice ht hWS
  have hI:Integrable (fun y=>weight μ β (e t) y*g y) Γ:=
    compact_integrable Γ hC (hwt.mul hg.continuous) (fun y hy=>by rw [hz y hy,mul_zero])
  have hL:Integrable (fun y=>g y*inner ℝ (w y) y) ρ:=
    compact_integrable ρ hC (hg.continuous.mul (hw.inner continuous_id))
      (fun y hy=>by rw [hz y hy,zero_mul])
  have hR:Integrable (fun y=>fderiv ℝ g y (w y)) ρ:=
    compact_integrable ρ hC ((hg.continuous_fderiv (by norm_num)).clm_apply hw)
      (fun y hy=>by rw [hzD y hy,_root_.zero_apply])
  have hF:Integrable (fun y=>|g y| * ‖w y‖) ρ:=
    compact_integrable ρ hC (hg.continuous.abs.mul hw.norm)
      (fun y hy=>by rw [hz y hy,abs_zero,zero_mul])
  let V:=fun q:ℝ×Y=>weight μ β (e q.1) q.2*
    (g q.2*inner ℝ (velocity μ β (e q.1) (h q.1) q.2) q.2)
  have hV:ContinuousOn V (J ×ˢ univ):=
    hWeight.mul ((hg.continuous.comp continuous_snd).continuousOn.mul
      (hWS.inner continuous_snd.continuousOn))
  have hBox:IsCompact (J ×ˢ C):=hc.prod hC
  have hVC:ContinuousOn V (J ×ˢ C):=hV.mono (fun q hq=>⟨hq.1,Set.mem_univ _⟩)
  obtain ⟨K,hK⟩:=hBox.exists_bound_of_continuousOn hVC
  apply signed_test μ hb hβ e h J hJ he hlen g hg hI hL hR hF
    (fun _=>max K 0) (integrable_const _)
  exact ae_of_all _ (fun y s hsj=>by
    by_cases hy:y∈C
    · exact (hK (s,y) ⟨hsj,hy⟩).trans (le_max_left _ _)
    · rw [hz y hy,zero_mul,mul_zero,abs_zero]
      exact le_max_right _ _)

end
end ColdStartV13.VisitMeanForceCompactSource
#print axioms ColdStartV13.VisitMeanForceCompactSource.actual
