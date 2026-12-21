import ColdStartV13.VisitTerminalBetaProjectedTameDomain
import ColdStartV13.VisitTerminalBetaProjectedContinuity
import ColdStartV13.VisitTerminalBetaGaussianMassMeasure

namespace ColdStartV13.VisitTerminalBetaSignedHaarTestDomain
open Real Filter MeasureTheory
open ColdStartV13.VisitTerminalBetaGaussianJet (var varDeriv rate)
open ColdStartV13.VisitTerminalBetaGaussianDensityJet (density)
open ColdStartV13.VisitTerminalBetaGaussianMassMeasure (HasGaussianMass)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open scoped Topology
noncomputable section

variable {S A E : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace (S×E)] [BorelSpace (S×E)]

/-- The literal normalized signed Haar tangent has an integrable
local absolute majorant on the same observed Haar measure. This
pays the exact smooth compact test without requiring a pointwise
conditional density or changing the order of the original cut. -/
theorem actual (m : Measure (S×E)) (hm : HasGaussianMass m)
    (g : S×A→ℝ) (hg : TameRatio g 1) (R : A→L[ℝ](E×E))
    (k K χ : ℝ) (hK : 0<K) {b : ℝ} (hb : b≠0) (hv : 0<var χ b) :
    let F := fun t (w : S×E)=>∫ y,density k K χ t (R y) w.2*g (w.1,y) ∂volume
    let δ := fun t (w : S×E)=>∫ y,density k K χ t (R y) w.2*
      (rate χ t (R y) w.2+k*varDeriv χ t/(var χ t))*g (w.1,y) ∂volume
    ∃ U : Set ℝ,U∈𝓝 b ∧
      (∀ t∈U,t≠0 ∧ 0<var χ t ∧ Continuous (F t) ∧ Continuous (δ t) ∧
        (∀w,0<F t w) ∧ Integrable (F t) m) ∧
      ∃ B : S×E→ℝ, Integrable B m ∧
        ∀ w t,t∈U→‖δ t w‖≤B w := by
  intro F δ
  obtain ⟨D,hD,U,L,H,a,d,hU,hL,_hH,ha,_hd,hEnv⟩ :=
    VisitTerminalBetaProjectedTameDomain.actual g hg R k K χ hK hb hv
  obtain ⟨V,hV,hCont⟩ := VisitTerminalBetaProjectedContinuity.actual g hg R k K χ hK hb hv
  have hCommF (t : ℝ) :
      (fun w : S×E=>∫ y,g (w.1,y)*density k K χ t (R y) w.2 ∂volume)=F t :=
    funext (fun _=>integral_congr_ae (ae_of_all _ (fun _=>mul_comm _ _)))
  have hCommD (t : ℝ) :
      (fun w : S×E=>∫ y,(g (w.1,y)*density k K χ t (R y) w.2)*
        (rate χ t (R y) w.2+k*varDeriv χ t/(var χ t)) ∂volume)=δ t :=
    funext (fun _=>integral_congr_ae (ae_of_all _ (fun _=>by dsimp only [δ]; ring)))
  let W := D∩V
  refine ⟨W,inter_mem hD hV,?_,fun w=>H*exp (-a*‖w‖^2),(hm a ha).const_mul H,?_⟩
  · intro t ht
    have hC := (hCont t ht.2)
    have hCf : Continuous (F t) := by
      rw [←hCommF t]
      exact hC.1
    have hCd : Continuous (δ t) := by
      rw [←hCommD t]
      exact hC.2
    have hT := (hEnv t ht.1)
    have hF (w : S×E) : L*exp (-d*‖w‖^2)≤F t w ∧ F t w≤U*exp (-a*‖w‖^2) := by
      rw [←congrFun (hCommF t) w]
      exact ⟨(hT.2.2 w).1,(hT.2.2 w).2.1⟩
    have hp (w : S×E) : 0<F t w := (mul_pos hL (exp_pos _)).trans_le (hF w).1
    refine ⟨hT.1,hT.2.1,hCf,hCd,hp,?_⟩
    exact ((hm a ha).const_mul U).mono' hCf.aestronglyMeasurable
      (ae_of_all _ (fun w=>by rw [norm_of_nonneg (hp w).le]; exact (hF w).2))
  · intro w t ht
    have hh := (hEnv t ht.1).2.2 w
    have h := congrFun (hCommD t) w
    rw [←h]
    exact hh.2.2

end
end ColdStartV13.VisitTerminalBetaSignedHaarTestDomain
#print axioms ColdStartV13.VisitTerminalBetaSignedHaarTestDomain.actual
