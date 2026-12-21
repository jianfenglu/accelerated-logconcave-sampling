import ColdStartV13.VisitCoefficientGlobalTransport

/-! Signed weak continuity on the actual finite-precision retained source,
and its fixed smooth readout. This is the linear-test form used for the
conditional physical mean-force transport, before conditional projection. -/
namespace ColdStartV13.VisitMeanForceSourceWeak
open MeasureTheory ProbabilityTheory Set Filter
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientScoreMotion
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientTransportEnergy
open ColdStartV13.VisitCoefficientGlobalTransport
open scoped Topology ENNReal
noncomputable section
variable {m d:ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "Γ" => stdGaussian Y

def rawLaw (μ:Measure X) (β:ℝ) (e:Fin m→ℝ):Measure Y :=
  (sourceRetainedJoint μ (axis β e) β).fst

theorem signed_test (μ:Measure X) [IsProbabilityMeasure μ] {β t:ℝ}
    (hb:0<β) (hβ:β^2<1) (e h:ℝ→Fin m→ℝ) (J:Set ℝ) (hJ:J∈𝓝 t)
    (he:∀s∈J,∀i,HasDerivAt (fun r=>e r i) (h s i) s)
    (hlen:∀s∈J,(∑ i,e s i^2)=β^2)
    (g:Y→ℝ) (hg:ContDiff ℝ 1 g)
    (hI:Integrable (fun y=>weight μ β (e t) y*g y) Γ)
    (hL:Integrable (fun y=>g y*inner ℝ (velocity μ β (e t) (h t) y) y) (rawLaw μ β (e t)))
    (hR:Integrable (fun y=>fderiv ℝ g y (velocity μ β (e t) (h t) y)) (rawLaw μ β (e t)))
    (hF:Integrable (fun y=>|g y| * ‖velocity μ β (e t) (h t) y‖) (rawLaw μ β (e t)))
    (K:Y→ℝ) (hiK:Integrable K Γ)
    (hK:∀ᵐ y ∂Γ,∀s∈J, |weight μ β (e s) y*
      (g y*inner ℝ (velocity μ β (e s) (h s) y) y)|≤K y):
    HasDerivAt (fun s=>∫y,g y ∂rawLaw μ β (e s))
      (∫y,fderiv ℝ g y (velocity μ β (e t) (h t) y) ∂rawLaw μ β (e t)) t:=by
  have ht:=mem_of_mem_nhds hJ
  let T:=fun s y=>g y*inner ℝ (velocity μ β (e s) (h s) y) y
  let F:=fun s y=>weight μ β (e s) y*g y
  let D:=fun s y=>weight μ β (e s) y*T s y
  have hw (s:ℝ):Continuous (weight (m:=m) μ β (e s)):=
    Real.continuous_exp.comp ((ell_contDiff μ hβ).continuous.comp (normalizedRead β (e s)).continuous)
  have hFm:∀ᶠ s in 𝓝 t,AEStronglyMeasurable (F s) Γ:=
    Filter.Eventually.of_forall fun s=>((hw s).mul hg.continuous).aestronglyMeasurable
  have hD0:Continuous (velocity μ β (e t) (h t)):=(velocity_C2 (d:=d) μ hβ (e t) (h t)).continuous
  have hDm:AEStronglyMeasurable (D t) Γ:=
    ((hw t).mul (hg.continuous.mul (hD0.inner continuous_id))).aestronglyMeasurable
  have hDiff:∀ᵐ y ∂Γ,∀s∈J,HasDerivAt (fun r=>F r y) (D s y) s:=by
    apply ae_of_all
    intro y s hs
    have hh:=(weight_time μ hβ e (h s) (he s hs) y).mul_const (g y)
    apply hh.congr_deriv
    dsimp only [D,T]
    ring
  obtain ⟨_,hDeriv⟩:=hasDerivAt_integral_of_dominated_loc_of_deriv_le hJ hFm hI hDm
    (by simpa only [D,T,Real.norm_eq_abs] using hK) hiK hDiff
  have hEq:(fun s=>∫y,g y ∂rawLaw μ β (e s))=ᶠ[𝓝 t] fun s=>∫y,F s y ∂Γ:=by
    filter_upwards [hJ] with s hs
    exact expect_density μ hb hβ (e s) (hlen s hs) g
  apply (hDeriv.congr_of_eventuallyEq hEq).congr_deriv
  change (∫y,weight μ β (e t) y*T t y ∂Γ)=_
  rw [←expect_density μ hb hβ (e t) (hlen t ht) (T t)]
  have ho:∑i,e t i*h t i=0:=
    m_perp_dot (h t) (he t ht) (Filter.mem_of_superset hJ (fun s hs=>hlen s hs))
  exact global_test μ hb hβ (e t) (h t) (hlen t ht) ho g hg hL hR hF

theorem push_signed_test {L:ℝ→Measure Y} {t:ℝ} (w:Y→Y)
    {A:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [MeasurableSpace A] [BorelSpace A]
    (F:Y→A) (hF:ContDiff ℝ 1 F) (ψ:A→ℝ) (hψ:ContDiff ℝ 1 ψ)
    (hWeak:HasDerivAt (fun s=>∫y,ψ (F y) ∂L s)
      (∫y,fderiv ℝ (ψ ∘ F) y (w y) ∂L t) t):
    HasDerivAt (fun s=>∫v,ψ v ∂(L s).map F)
      (∫y,fderiv ℝ ψ (F y) (fderiv ℝ F y (w y)) ∂L t) t:=by
  have hMap:(fun s=>∫v,ψ v ∂(L s).map F)=fun s=>∫y,ψ (F y) ∂L s:=by
    funext s
    exact integral_map hF.continuous.measurable.aemeasurable hψ.continuous.measurable.aestronglyMeasurable
  rw [hMap]
  apply hWeak.congr_deriv
  apply integral_congr_ae
  exact ae_of_all _ fun y=>by
    change fderiv ℝ (ψ ∘ F) y (w y)=fderiv ℝ ψ (F y) (fderiv ℝ F y (w y))
    exact congrArg (fun q:Y→L[ℝ]ℝ=>q (w y))
      (((hψ.differentiable one_ne_zero (F y)).hasFDerivAt.comp y
        ((hF.differentiable one_ne_zero y).hasFDerivAt)).fderiv)

end
end ColdStartV13.VisitMeanForceSourceWeak
#print axioms ColdStartV13.VisitMeanForceSourceWeak.signed_test
#print axioms ColdStartV13.VisitMeanForceSourceWeak.push_signed_test
