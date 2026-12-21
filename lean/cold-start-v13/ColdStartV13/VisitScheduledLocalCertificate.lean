import ColdStartV13.VisitDriverDecoderNoise
import ColdStartV13.VisitCertifiedLocalTV
import ColdStartV13.KineticSourceHistoryParam
import ColdStartV13.ModerateInitializationBudget

/-! Source local certificates of the actual implementation. The
certificates carry mean-square discrepancies and exact law equalities,
not a TV premise. The condition on a physical length uses its true
independent scalar law. -/
namespace ColdStartV13.VisitScheduledLocalCertificate
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace Real GaussianConvolution
open ColdStartV13.VisitDriverTape ColdStartV13.VisitDriverReadout ColdStartV13.VisitDriverDecoderNoise
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitCertifiedLocalTV
open ColdStartV13.VisitRMS ColdStartV13.VisitPathMetric ColdStartV13.KineticSourceHistoryParam
open ColdStartV13.KineticLengthHistoryLaw ColdStartV13.VisitArrayConditioning
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianPosterior
open ColdStartV13.ModerateDecoderTransfer ColdStartV13.TVTransfer
open scoped ENNReal NNReal ProbabilityTheory
noncomputable section
variable {p d : ℕ}

structure ActualPhysicalCertificate (actual ideal : Measure (Space d×Space d))
    (w : Space d×Space d) (e ξ : ℝ) where
  A : Kernel ℝ (Space d×Space d)
  B : Kernel ℝ (Space d×Space d)
  hA : IsMarkovKernel A
  hB : IsMarkovKernel B
  hActual : A ∘ₘ lengthScalarLaw=actual
  hIdeal : B ∘ₘ lengthScalarLaw=ideal
  hFit : ∀ᵐ s ∂lengthScalarLaw, Nonempty (PhysicalLocalFit A B w (baseMeasure d) e ξ s)

theorem actual_physical_from_certificate {actual ideal : Measure (Space d×Space d)}
    (w : Space d×Space d) {e ξ N R : ℝ}
    (he : 0<e) (he₁ : e≤1) (hξ : 0<ξ) (hR : √(d:ℝ)≤R)
    (hN : ξ⁻¹≤N) (hSmall : N+R≤e^(-(1/16:ℝ)))
    (cert : ActualPhysicalCertificate actual ideal w e ξ) :
    eventTV actual ideal≤e^2*(1+‖w.1‖+‖w.2‖) := by
  let : IsMarkovKernel cert.A := cert.hA
  let : IsMarkovKernel cert.B := cert.hB
  have hs : ∀ᵐ s ∂lengthScalarLaw, 0≤s ∧ s≤1 :=
    fresh_scalar_supported.mono fun s hs => ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
  calc
    _ = eventTV (cert.A ∘ₘ lengthScalarLaw) (cert.B ∘ₘ lengthScalarLaw) :=
      congrArg₂ eventTV cert.hActual.symm cert.hIdeal.symm
    _ ≤ _ := physical_step_from_local_fit lengthScalarLaw cert.A cert.B (baseMeasure d) w he he₁ hξ
      (by simpa only [finrank_euclideanSpace_fin] using hR) hN hSmall hs cert.hFit

/-- For the specified real production read, the source *comparison*
center is coupled to the executable leaf. The fitted posterior path
belongs to the comparison ray, not to the executable's off-tree state. -/
structure ActualDecoderCertificate (q e L : ℝ) (K H k : ℕ) (g : ColdStartV13.VisitController.Vec d→
    ColdStartV13.VisitController.Vec d) {F : Space d→ℝ}
    (hP : IsProbabilityMeasure (gibbs F)) (x : Space d) where
  comparisonCenter : Realization d→Space d
  radius : ℝ
  budgetExponent : ℕ
  errors : ℕ→ℝ
  hCenter : Measurable comparisonCenter
  hCenterL2 : MemLp comparisonCenter 2 (baseMeasure d)
  hRMSL2 : MemLp (fun ω => bareLeaf (p:=p) q L k g x ω-comparisonCenter ω) 2 (baseMeasure d)
  hRadius : 0<radius
  hRadiusSmall : radius≤q^(K-2)
  hK : 4*(budgetExponent+4)≤K
  hH : H≤K
  hEtaPos : ∀ j<H, 0≤errors j
  hEta : ∀ j<H, errors j≤e^8
  hRMS : rms (baseMeasure d) (fun ω => bareLeaf (p:=p) q L k g x ω-comparisonCenter ω)≤
      e^3*(1+√(d:ℝ)+‖x‖)
  hMoment : (∫ ω, ‖comparisonCenter ω‖^2 ∂baseMeasure d)≤
      ((q^budgetExponent)⁻¹*(1+√(d:ℝ)+‖x‖))^2
  hPath : letI := hP
    distance (posteriorKernel (gibbs F) radius ∘ₘ (baseMeasure d).map comparisonCenter)
      (posterior (gibbs F) 1 x)≤ENNReal.ofReal (∑ i∈Finset.range H, errors i)

attribute [local irreducible] bareLeaf decoderMap

set_option maxHeartbeats 400000 in
theorem actual_decoder_from_certificate {F : Space d→ℝ} (hF : Differentiable ℝ F)
    {α : ℝ} (hα : 0<α) (hSC : StrongConvexOn univ α F)
    (hMode : ∀ x, F 0≤F x) {a : ℝ≥0} (ha : a≤1)
    (hLip : LipschitzWith a (gradient F)) {q e L : ℝ} {H K k : ℕ}
    (hq : 0<q) (hq₂ : q≤1/2) (hFour : 4∣K) (he : e=q^(K/4))
    (g : ColdStartV13.VisitController.Vec d→ColdStartV13.VisitController.Vec d)
    (hLeaf : Measurable (fun z : Space d×Realization d => bareLeaf (p:=p) q L k g z.1 z.2))
    (w : Space d×Space d) (hd : 1≤d) (hP : IsProbabilityMeasure (gibbs F))
    (cert : ActualDecoderCertificate (p:=p) q e L K H k g hP w.1) :
    letI := hP
    eventTV (blockKernel (decoderMap (p:=p) q L e k g) w) (idealDecoder (gibbs F) w)≤
      4*e*(√(d:ℝ)+‖w.1‖) := by
  let : IsProbabilityMeasure (gibbs F) := hP
  have hY : Measurable (bareLeaf (p:=p) q L k g w.1) := by
    change Measurable ((fun z : Space d×Realization d => bareLeaf (p:=p) q L k g z.1 z.2) ∘
      (fun ω : Realization d => (w.1,ω)))
    exact hLeaf.comp (measurable_const.prodMk measurable_id)
  have hs := actual_decoder_smooth (p:=p) q L e k g hLeaf w
  have hd' : 1≤Module.finrank ℝ (Space d) := by rwa [finrank_euclideanSpace_fin]
  have ht := decoder_from_path_fit hF hα hSC hMode ha hLip hq hq₂ hFour cert.hK he cert.hRadius
    cert.hRadiusSmall cert.hH cert.errors cert.hEtaPos cert.hEta (baseMeasure d)
    cert.hCenter hY cert.hCenterL2 cert.hRMSL2 w hd' _ hs
  simp only [finrank_euclideanSpace_fin] at ht
  exact ht cert.hRMS cert.hMoment cert.hPath

end
end ColdStartV13.VisitScheduledLocalCertificate

#print axioms ColdStartV13.VisitScheduledLocalCertificate.actual_physical_from_certificate
#print axioms ColdStartV13.VisitScheduledLocalCertificate.actual_decoder_from_certificate
