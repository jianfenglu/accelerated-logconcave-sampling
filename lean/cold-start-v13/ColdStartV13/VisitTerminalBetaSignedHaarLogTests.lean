import ColdStartV13.VisitTerminalBetaProjectedTameDomain
import ColdStartV13.VisitTerminalBetaProjectedContinuity
import ColdStartV13.VisitTerminalBetaEntropyAbsoluteDomain
import ColdStartV13.VisitTerminalBetaObservedLogL2

namespace ColdStartV13.VisitTerminalBetaSignedHaarLogTests
open Real Filter MeasureTheory
open ColdStartV13.VisitTerminalBetaGaussianJet (var varDeriv rate)
open ColdStartV13.VisitTerminalBetaGaussianDensityJet (density)
open ColdStartV13.VisitTerminalBetaGaussianMassMeasure (HasGaussianMass)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.RelativeDeBruijn (logRatio densityLaw)
open scoped Topology ENNReal
noncomputable section

variable {S A E : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace (S×E)] [BorelSpace (S×E)]

/-- Same signed normalized physical Haar density, same stationary
Gibbs--Gaussian reference, and its actual noncompact log test.
The signed-gain derivative has its original absolute integrability,
and the log itself is in L² under the native output law, using only
the actual old Tame witness and true normalized Gaussian row. -/
theorem actual (m : Measure (S×E)) (hm : HasGaussianMass m)
    (g : S×A→ℝ) (hg : TameRatio g 1) (R : A→L[ℝ](E×E))
    (s : S×E→ℝ) (hs : TameRatio s 1)
    (k K χ : ℝ) (hK : 0<K) {b : ℝ} (hb : b≠0) (hv : 0<var χ b) :
    let F := fun t (w : S×E)=>∫ y,density k K χ t (R y) w.2*g (w.1,y) ∂volume
    let δ := fun t (w : S×E)=>∫ y,density k K χ t (R y) w.2*
      (rate χ t (R y) w.2+k*varDeriv χ t/(var χ t))*g (w.1,y) ∂volume
    let L := logRatio (F b) s
    Continuous (F b) ∧ Continuous (δ b) ∧ (∀x,0<F b x) ∧
      MemLp L 2 (densityLaw m (F b)) ∧ Integrable (fun x=>L x*δ b x) m := by
  intro F δ L
  obtain ⟨D,hD,U,P,H,a,d,hU,hP,hH,ha,hd,hEnv⟩ :=
    VisitTerminalBetaProjectedTameDomain.actual g hg R k K χ hK hb hv
  obtain ⟨V,hV,hCont⟩ := VisitTerminalBetaProjectedContinuity.actual g hg R k K χ hK hb hv
  obtain ⟨hsC,Us,Ls,aS,bS,_Bs,hUs,hLs,has,hbs,_,hsU,hsL,_⟩ := hs
  have hCommF (t : ℝ) :
      (fun w : S×E=>∫ y,g (w.1,y)*density k K χ t (R y) w.2 ∂volume)=F t :=
    funext (fun _=>integral_congr_ae (ae_of_all _ (fun _=>mul_comm _ _)))
  have hCommD (t : ℝ) :
      (fun w : S×E=>∫ y,(g (w.1,y)*density k K χ t (R y) w.2)*
        (rate χ t (R y) w.2+k*varDeriv χ t/(var χ t)) ∂volume)=δ t :=
    funext (fun _=>integral_congr_ae (ae_of_all _ (fun _=>by dsimp only [δ]; ring)))
  let W := D∩V
  have hbW : b∈W := mem_of_mem_nhds (inter_mem hD hV)
  have hF (t : ℝ) (ht : t∈W) : Continuous (F t) := by
    rw [←hCommF t]
    exact (hCont t ht.2).1
  have hδ (t : ℝ) (ht : t∈W) : Continuous (δ t) := by
    rw [←hCommD t]
    exact (hCont t ht.2).2
  have hG (t : ℝ) (ht : t∈W) (x : S×E) :
      P*exp (-d*‖x‖^2)≤F t x ∧ F t x≤U*exp (-a*‖x‖^2) ∧
        ‖δ t x‖≤H*exp (-a*‖x‖^2) := by
    rw [←congrFun (hCommF t) x,←congrFun (hCommD t) x]
    exact (hEnv t ht.1).2.2 x
  obtain ⟨hPs,_,hPf,B,hB,hBd⟩ := VisitTerminalBetaEntropyAbsoluteDomain.actual
    m hm F δ s W hF hsC.continuous hP hU hH ha hd hLs hUs has hbs hG (fun x=>⟨hsL x,hsU x⟩)
  have hLp : MemLp L 2 (densityLaw m (F b)) :=
    VisitTerminalBetaObservedLogL2.actual m hm (F b) s (hF b hbW) hsC.continuous
      hP hU ha hd hLs hUs has hbs (fun x=>⟨(hG b hbW x).1,(hG b hbW x).2.1⟩)
      (fun x=>⟨hsL x,hsU x⟩)
  have hLog : Continuous L :=
    ((hF b hbW).log (fun x=>((hPf b hbW).1 x).ne')).sub (hsC.continuous.log (fun x=>(hPs x).ne'))
  refine ⟨hF b hbW,hδ b hbW,(hPf b hbW).1,hLp,?_⟩
  refine hB.mono' (hLog.mul (hδ b hbW)).aestronglyMeasurable (ae_of_all _ (fun x=>?_))
  simpa only [mul_comm,L] using hBd x b hbW

end
end ColdStartV13.VisitTerminalBetaSignedHaarLogTests
#print axioms ColdStartV13.VisitTerminalBetaSignedHaarLogTests.actual
