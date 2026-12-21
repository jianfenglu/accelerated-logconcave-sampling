import ColdStartV13.VisitTerminalLowerCurrentContinuity
import ColdStartV13.VisitTerminalPositiveSideUpgrade
import ColdStartV13.VisitTerminalOriginalFibreReads
namespace ColdStartV13.VisitTerminalNativeVelocityPointwise
open Filter MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitTerminalActualCompactGain (safeStd)
open ColdStartV13.VisitTerminalRowLikelihood (var post)
open ColdStartV13.VisitTerminalKernelContinuity (vel)
open ColdStartV13.VisitTerminalPaidPhysical (curr)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitPositiveNormalizedFibre (mass)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal ContDiff RealInnerProductSpace MeasureTheory ProbabilityTheory
noncomputable section
set_option maxHeartbeats 1200000
variable {A X K:Type*}[MeasurableSpace A][StandardBorelSpace A][Nonempty A]
 [NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X]
 [NormedAddCommGroup K][InnerProductSpace ℝ K][FiniteDimensional ℝ K][MeasurableSpace K][BorelSpace K]

/-- Genuine pointwise velocity on a conull set of original N fibres.
Only the original current is moved to the canonically split Haar prior;
the equality is then upgraded by joint continuity on Y times O. -/
theorem actual (τ:Measure A)[IsProbabilityMeasure τ](T:A≃ᵐ((X×X)×K))
    (g:(X×X)×K→ℝ){j:ℕ}(ht:TameRatio g j)(hg:∀z,0<g z)
    (hτ:τ.map T=densityLaw (((volume:Measure X).prod volume).prod (volume:Measure K)) g)
    (R:A→X×X)(mR:Measurable R)(RW RD:(X×K)→L[ℝ]X)
    (hR:∀y n k,R (T.symm ((y,n),k))=(RW (n,k),RD (n,k)))
    (C:X×K→L[ℝ]X){s β χ p h:ℝ}(hv:0<var β χ p h)(hs:(safeStd s)^2=var β χ p h)
    (hc:∀y n k,s • C (y,k)=β • (RW (n,k)+h • RD (n,k)))
    (P:Measure X)(hP:P≪volume)(m:X→ℝ)(hm:∀n,0<m n)
    (hT:∀n,TameRatio (fun z:X×K=>g ((z.1,n),z.2)/m n) 1)
    (φ:(X×X)×X→X)(hφ:∀n,Continuous (fun z:X×X=>φ ((z.1,n),z.2)))(q:X):
    let S:=Prod.fst ∘ T
    let κ:=condDistrib id S τ
    let gN:=fun n (z:X×K)=>g ((z.1,n),z.2)/m n
    let prior:=fun n y=>densityLaw (volume:Measure K) (fun k=>gN n (y,k)/(∫u:K,gN n (y,u)))
    let r:=fun (n:X)(k:K)=>((RW (n,k),RD (n,k)):X×X)
    (fun z=>post (κ z.1) R β χ p h z.2 (fun a=>⟪q,vel β χ p h (R a) z.2⟫_ℝ))
       =ᵐ[(τ.map S).prod (volume:Measure X)] (fun z=>β*⟪φ z,q⟫_ℝ) →
    ∀ᵐ n∂P,∀z:X×X,curr (b:=β) (χ:=χ) (p:=p) (h:=h) (prior n z.1) (r n) (fun _=>1) q z.2=
      β*⟪φ ((z.1,n),z.2),q⟫_ℝ:=by
  intro S κ gN prior r e
  let V:=fun z:(X×X)×X=>curr (b:=β) (χ:=χ) (p:=p) (h:=h) (prior z.1.2 z.1.1) (r z.1.2) (fun _=>1) q z.2
  let τ₀:=τ.map T
  let G:=ENNReal.ofReal ∘ g
  have nS:τ₀.fst=τ.map S:=by
    change Measure.map Prod.fst (τ.map T)=τ.map S
    rw [Measure.map_map measurable_fst T.measurable]
  have gM:Measurable G:=ht.1.continuous.measurable.ennreal_ofReal
  have gm(z:X×X):mass (volume:Measure K) G z=ENNReal.ofReal (∫k:K,g (z,k)):=
    (ofReal_integral_eq_lintegral_ofReal (VisitTerminalFixedSideKernel.slice g ht z).1
      (ae_of_all _ (fun k=>(hg (z,k)).le))).symm
  have hG₀(z:X×X):mass (volume:Measure K) G z≠0:=by
    rw [gm]
    exact (ENNReal.ofReal_pos.mpr (VisitTerminalFixedSideKernel.slice g ht z).2).ne'
  have hG₁(z:X×X):mass (volume:Measure K) G z≠⊤:=by rw [gm];exact ENNReal.ofReal_ne_top
  have hN:=VisitTerminalSamePhysicalFibrePosterior.actual τ T g ht hτ R mR
  have hNP:∀ᵐ z∂(τ.map S).prod (volume:Measure X),∀(o:X)(U:((X×X)×K)→ℝ),Measurable U →
      post (κ z.1) R β χ p h o (U ∘ T)=
      post (densityLaw (volume:Measure K) (fun k=>g (z.1,k)/(∫u:K,g (z.1,u))))
        (fun k=>R (T.symm (z.1,k))) β χ p h o (fun k=>U (z.1,k)):=
    ((Measure.quasiMeasurePreserving_fst (μ:=τ.map S) (ν:=(volume:Measure X))).ae hN).mono
      (fun z hz o U mU=>(hz β χ p h o U mU).2)
  have vAE:∀ᵐ z∂τ₀.fst.prod (volume:Measure X),V z=β*⟪φ z,q⟫_ℝ:=by
    rw [nS]
    filter_upwards [e,hNP] with z hz hpz
    let U:=fun a:((X×X)×K)=>⟪q,vel β χ p h (R (T.symm a)) z.2⟫_ℝ
    have uM:Measurable U:=by
      have mA:Measurable (fun a:((X×X)×K)=>R (T.symm a)):=mR.comp T.symm.measurable
      have c:Continuous (fun a:X×X=>⟪q,vel β χ p h a z.2⟫_ℝ):=by
        unfold vel VisitTerminalMarkedBayes.center
        fun_prop
      exact c.measurable.comp mA
    have H:=hpz z.2 U uM
    have eh:U ∘ T=(fun a:A=>⟪q,vel β χ p h (R a) z.2⟫_ℝ):=
      funext (fun a=>by simp only [Function.comp_apply,U,T.symm_apply_apply])
    have eh':(fun k:K=>R (T.symm (z.1,k)))=r z.1.2:=funext (fun k=>hR z.1.1 z.1.2 k)
    have eU:(fun k:K=>U (z.1,k))=(fun k=>⟪vel β χ p h (r z.1.2 k) z.2,q⟫_ℝ):=
      funext (fun k=>by
        change ⟪q,vel β χ p h (R (T.symm (z.1,k))) z.2⟫_ℝ=
          ⟪vel β χ p h (RW (z.1.2,k),RD (z.1.2,k)) z.2,q⟫_ℝ
        rw [hR z.1.1 z.1.2 k,real_inner_comm q])
    have eμ:prior z.1.2 z.1.1=
        densityLaw (volume:Measure K) (fun k=>g (z.1,k)/(∫u:K,g (z.1,u))):=
      (VisitTerminalNNormalizationCancellation.actual g ht.1 hg z.1.2 z.1.1 q (hm z.1.2) (0:K)).1
    rw [eh,eh',eU,←eμ] at H
    change V z=β*⟪φ z,q⟫_ℝ
    unfold V curr
    simpa only [one_mul] using H.symm.trans hz
  have he:=VisitTerminalPositiveSideUpgrade.native (volume:Measure X) (volume:Measure X) (volume:Measure X)
    (volume:Measure K) τ₀ G gM hG₀ hG₁ hτ P hP (fun z=>V z=β*⟪φ z,q⟫_ℝ) vAE
  filter_upwards [he] with n hn
  have cV:Continuous (fun z:X×X=>V ((z.1,n),z.2)):=
    VisitTerminalLowerCurrentContinuity.actual (gN n) (hT n) (fun z=>div_pos (hg _) (hm n))
      RW RD n q C hv hs (fun y k=>hc y n k)
  have cφ:Continuous (fun z:X×X=>β*⟪φ ((z.1,n),z.2),q⟫_ℝ):=by
    let L:=innerSL ℝ q
    have E:(fun z:X×X=>β*⟪φ ((z.1,n),z.2),q⟫_ℝ)=(fun z=>β*L (φ ((z.1,n),z.2))):=by
      funext z
      exact congrArg (fun u:ℝ=>β*u) (real_inner_comm _ _)
    rw [E]
    exact (L.continuous.comp (hφ n)).const_mul β
  exact fun z=>congrFun (Measure.eq_of_ae_eq hn cV cφ) z
end
end ColdStartV13.VisitTerminalNativeVelocityPointwise
#print axioms ColdStartV13.VisitTerminalNativeVelocityPointwise.actual
