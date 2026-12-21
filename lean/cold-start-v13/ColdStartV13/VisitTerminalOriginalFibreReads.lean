import ColdStartV13.VisitTerminalOriginalNHigh
import ColdStartV13.VisitTerminalPhysicalConditionalFibre
import ColdStartV13.VisitTerminalGlobalBayesFrameRead
namespace ColdStartV13.VisitTerminalOriginalObsPointwise
open Set Real ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalFrozenSide
open ColdStartV13.VisitTerminalImpulseFiber ColdStartV13.VisitTerminalNativeLikelihood
open ColdStartV13.VisitTerminalFixedNPhysicalRead ColdStartV13.VisitTerminalActualCompactGain
open ColdStartV13.VisitScaledPrecisionGain ColdStartV13.VisitTerminalNoisyRow
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitTerminalRowLikelihood (var)
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 750000

/-- Literal pathwise test, retaining the same old mark from the original Z
tape alongside (Y,N,O_h). This strengthens the already named observed-law
identity exactly as needed for the same-tape marked posterior. -/
theorem actual {m d:ℕ}(η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128)
    {h p:ℝ}(hh:0≤h)(hh₁:h≤1/10)(hp:10≤p)(hw:h*(p+2)≤3/2)(z:Z m d)(G:Space d):
    let _X:=Space d
    let n:=ncol η i
    let hn:inner ℝ n n=1:=(dirs η i hη).2.2.2.2.2.1
    let A:=(bc m d).trans (physical n hn)
    let χ:=(rho η)⁻¹^2
    let e:=act η
    let l:=ldir η
    let g:=scaledGain χ h p
    let C:=fixedRead n e l hn χ h
    let u:=A z
    (side n z,VisitTerminalMarkedBayes.center (gain p) h (pair e l z)+sqrt (var (gain p) χ p h) • G)=
      (u.1,g • C (u.1.1,u.2)+safeStd g • G):=by
  intro X n hn A χ e l g C u
  obtain ⟨_,_,_,hln,hen,_,hχ,hχ'⟩:=dirs η i hη
  have hne : inner ℝ n e=0:=(real_inner_comm _ _).trans hen
  have hnl : inner ℝ n l=0:=(real_inner_comm _ _).trans hln
  have hp₀:0<p:=by linarith
  let t:=(bc m d) z
  have ht:(physical n hn).symm u=t:=(physical n hn).symm_apply_apply _
  have E:=VisitTerminalFixedNPhysicalRead.actual n e l hn hne hnl u.1.1 u.1.2 u.2 G hχ hχ' hh hh₁ hp hw
  dsimp only at E
  rw [show ((u.1.1,u.1.2),u.2)=u by rfl,ht] at E
  have hObs:obs t.2 l e h p χ G=
      VisitTerminalMarkedBayes.center (gain p) h (pair e l z)+sqrt (var (gain p) χ p h) • G:=by
    unfold obs
    rw [map_add,map_smul]
    have hβ:0≤gain p:=(VisitTerminalJointFactor.gain_pos hp₀).le
    have hv:sqrt (var (gain p) χ p h)=gain p*sqrt (1/p-χ*h^2):=by
      unfold var
      rw [sqrt_mul (sq_nonneg _),sqrt_sq hβ]
    change _=gain p • (t.2 e+h • t.2 (e-l))+sqrt (var (gain p) χ p h) • G
    rw [hv,smul_add,smul_smul]
  exact congrArg₂ Prod.mk rfl (hObs.symm.trans E.2.2)
end
end ColdStartV13.VisitTerminalOriginalObsPointwise
#print axioms ColdStartV13.VisitTerminalOriginalObsPointwise.actual
namespace ColdStartV13.VisitTerminalSamePhysicalFibrePosterior
open Set Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitTerminalRowLikelihood (var post num w)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ProbabilityTheory MeasureTheory
noncomputable section
set_option maxHeartbeats 760000
variable {A X K:Type*} [MeasurableSpace A][StandardBorelSpace A][Nonempty A]
 [NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X]
 [NormedAddCommGroup K][InnerProductSpace ℝ K][FiniteDimensional ℝ K][MeasurableSpace K][BorelSpace K]

/-- The original conditional law at fixed (Y,N) and its positive Haar
nuisance fiber are the same for every physical output and every measurable
test, including the affine normal/current marks depending on that output.
A single fixed-side law equality is used, not an uncountable AE intersection. -/
theorem actual (μ:Measure A)[IsProbabilityMeasure μ](T:A≃ᵐ((X×X)×K))
    (g:(X×X)×K→ℝ){j:ℕ}(hT:TameRatio g j)
    (hμ:μ.map T=densityLaw (((volume:Measure X).prod volume).prod (volume:Measure K)) g)
    (R:A→X×X)(mR:Measurable R):
    let S:=Prod.fst ∘ T
    let κ:=condDistrib id S μ
    let ν:=fun yn:(X×X)=>densityLaw (volume:Measure K) (fun k=>g (yn,k)/(∫u:K,g (yn,u)))
    let r:=fun yn:(X×X)=>fun k:K=>R (T.symm (yn,k))
    ∀ᵐ yn∂μ.map S,∀(β χ p h:ℝ)(o:X)(U:((X×X)×K)→ℝ),Measurable U →
      num (κ yn) R β χ p h o (U ∘ T)=num (ν yn) (r yn) β χ p h o (fun k=>U (yn,k)) ∧
      post (κ yn) R β χ p h o (U ∘ T)=post (ν yn) (r yn) β χ p h o (fun k=>U (yn,k)):=by
  intro S κ ν r
  let H:=((volume:Measure X).prod (volume:Measure X))
  have E:=VisitTerminalPhysicalConditionalFibre.actual μ T H g hT hμ
  filter_upwards [E] with yn eν
  intro β χ p h o U mU
  have change_num(G:((X×X)×K)→ℝ)(mG:Measurable G):
      num (κ yn) R β χ p h o (G ∘ T)=
        num (ν yn) (r yn) β χ p h o (fun k=>G (yn,k)):=by
    let L:=fun z:((X×X)×K)=>w β χ p h (R (T.symm z)) o*G z
    have lM:Measurable L:=by dsimp [L,w,VisitTerminalRowLikelihood.residual];fun_prop
    calc
      _ = ∫a,L (T a) ∂κ yn:=by
        unfold num
        exact integral_congr_ae (ae_of_all _ (fun a=>by simp only [L,T.symm_apply_apply,Function.comp_apply]))
      _ = ∫z,L z ∂(κ yn).map T:=(integral_map T.measurable.aemeasurable lM.aestronglyMeasurable).symm
      _ = ∫z,L z ∂(ν yn).map (Prod.mk yn):=by rw [eν]
      _ = _:=integral_map measurable_prodMk_left.aemeasurable lM.aestronglyMeasurable
  refine ⟨change_num U mU,?_⟩
  unfold post
  rw [change_num U mU]
  have C:=change_num (fun _=>1) measurable_const
  exact congrArg₂ (· / ·) rfl C
end
end ColdStartV13.VisitTerminalSamePhysicalFibrePosterior
#print axioms ColdStartV13.VisitTerminalSamePhysicalFibrePosterior.actual
