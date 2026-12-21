import ColdStartV13.V0903ClockLowerPosition

/-! At lower precision p, (u_N−c u₀) is the genuine conditional
mean of the fixed old transverse mark M. Its square uses only the
p+2 conditional old-mark energy on the same single-spare upper law. -/
namespace ColdStartV13.V0903ClockLowerSkew
open Real MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning (Space)
open VisitNativeAncestralDensity (State vol)
open VisitNativeTraceRead (peek)
open VisitTerminalPaddedFrame (ncol act rho ldir)
open VisitTerminalOriginalPhaseVectors (momentum position)
open VisitTerminalProjectedLaw (cost)
open VisitTerminalCalibratedDirect (lo hi)
open VisitTerminalRankLift (gain)
open VisitTerminalFixedHClock (noiseSD)
open V0903QuantitativeLowerScore (kept vector)
open V0903ClockShearVector (spatial)
open ExponentialSquareMoment (HasMoment)
open RelativeDeBruijn (densityLaw)
open scoped ENNReal MeasureTheory Gradient
noncomputable section
variable {d m:ℕ}
local notation "X" => Space d
local notation "S" => State d (m+1)
local notation "O" => X×(X×X)
local notation "Z" => (S×X)×X
local notation "γ" => stdGaussian X

theorem projected {A B H:Type*}[MeasurableSpace A][MeasurableSpace B]
    [NormedAddCommGroup H][InnerProductSpace ℝ H][CompleteSpace H][MeasurableSpace H][BorelSpace H][SecondCountableTopology H]
    (P:Measure A)[IsProbabilityMeasure P](T:A→B)(mt:Measurable T)(F:A→H)(iF:MemLp F 2 P)
    (W:B→H)(mW:Measurable W)(e:P[F|MeasurableSpace.comap T inferInstance]=ᵐ[P] W ∘ T):
    (∫⁻z,ENNReal.ofReal (‖W z‖^2) ∂P.map T)=ENNReal.ofReal (cost P T F):=by
  change _=ENNReal.ofReal (∫z,‖P[F|MeasurableSpace.comap T inferInstance] z‖^2 ∂P)
  rw [lintegral_map (mW.norm.pow_const 2).ennreal_ofReal mt,
    ofReal_integral_eq_lintegral_ofReal ((OUProjection.memLp_condExp mt.comap_le iF).integrable_norm_pow' (p:=2))
      (ae_of_all _ (fun _=>sq_nonneg _))]
  exact lintegral_congr_ae (e.symm.mono (fun _ h=>congrArg (fun v:H=>ENNReal.ofReal (‖v‖^2)) h))

theorem energy (μ:Measure S)[IsProbabilityMeasure μ](hm:HasMoment μ)(f:S→ℝ)
    (lf:μ=densityLaw (vol d (m+1)) f)(df:ContDiff ℝ 2 f)(pf:∀z,0<f z)(h4:VisitPostChartFourthTransport.fourth μ f≠⊤)
    (η:Fin m→ℝ)(i:Fin m)(mass:∑j,(η j)^2≤1/128){p:ℝ}(hp:10≤p)(c:ℝ)
    (F:O→ℝ)(cf:ContDiff ℝ 2 F)(pF:∀z,0<F z)
    (J:X→ℝ)(dj:Differentiable ℝ J){L:NNReal}(lj:LipschitzWith L (gradient J))
    {K:ℝ}(hK:0≤K)(r:ℕ)(bd:∀w,‖fderiv ℝ (log ∘ F) w‖≤K*(1+‖w‖)^r):
    let n:=ncol η i
    let e:=act η
    let χ:=(rho η)⁻¹^2
    let T:=kept (d:=d) n e (gain p) (noiseSD χ 0 p)
    let P:=(μ.prod γ).prod γ
    let N:=(volume:Measure X).prod ((volume:Measure X).prod volume)
    let Y:=fun z:S=>z.1
    let D:=fun z:S=>fun j:Fin m=>peek j.castSucc z
    let Z₁:=peek (Fin.last m) (d:=d)
    let H:=hi Y D Z₁ η (p+2)
    let M:=fun z:S=>momentum f n z-c • position f J z
    P.map T=densityLaw N F →
    (∫⁻w,ENNReal.ofReal (‖vector F J c w‖^2) ∂P.map T)≤
      ENNReal.ofReal (cost (μ.prod γ) H (M ∘ Prod.fst)):=by
  intro n e χ T P N Y D Z₁ H M law
  let B:=lo Y D Z₁ η i 0 p
  let a:=(MeasurableEquiv.prodAssoc : (X×X)×X≃ᵐO)
  have eq:(T:_→_)=a ∘ B:=by
    funext z
    have h:=VisitTerminalFrozenSide.readout e (ldir η) n χ p 0 z.1 z.2
    have hl:=VisitTerminalOriginalReadSameLo.actual η i 0 p z
    have proj:VisitTerminalReadGeometry.path (ldir η) e χ p 0=(gain p • e,noiseSD χ 0 p):=by
      simp only [VisitTerminalReadGeometry.path,zero_smul,add_zero]
    rw [proj] at h
    exact h.trans (congrArg a hl)
  have ce:=V0903QuantitativeLowerScore.actual μ hm f lf df pf h4 η i mass (gain p) (noiseSD χ 0 p)
    c F cf pF J dj lj hK r bd law
  have mv:Measurable (vector F J c):=by
    unfold vector
    exact (InnerProductSpace.toDual ℝ X).symm.continuous.measurable.comp
      (((compL ℝ X O ℝ).flip (VisitTerminalSecondProjectionActual.Q («O»:=X) c)).continuous.measurable.comp
        (measurable_fderiv ℝ _))
  have pe:=projected P T T.continuous.measurable _ ce.1 _ mv ce.2
  have vf:=VisitTerminalOriginalPhaseVectors.actual μ hm f df pf h4 J lj
  have mi:MemLp M 2 μ:=((vf.1 n).2.sub (vf.2.2.2.2.const_smul c)).mono_exponent (by norm_num)
  have mm:Measurable M:=((vf.1 n).1.sub (vf.2.2.2.1.const_smul c)).measurable
  have coupon:=VisitTerminalNativeRows.actual μ Y measurable_fst η i mass D
    (Measurable.of_eval fun j:Fin m=>(peek j.castSucc).continuous.measurable)
    Z₁ Z₁.continuous.measurable M mm mi (h:=0) le_rfl (by norm_num) hp (by norm_num)
  have ee:MeasurableSpace.comap T inferInstance=MeasurableSpace.comap B inferInstance:=by
    rw [eq,←MeasurableSpace.comap_comp,a.measurableEmbedding.comap_eq]
  rw [pe]
  apply ENNReal.ofReal_le_ofReal
  change (∫w,‖P[(fun z:Z=>M z.1.1)|MeasurableSpace.comap T inferInstance] w‖^2 ∂P)≤_
  rw [ee];exact coupon
end
end ColdStartV13.V0903ClockLowerSkew
#assert_standard_axioms ColdStartV13.V0903ClockLowerSkew.projected
#assert_standard_axioms ColdStartV13.V0903ClockLowerSkew.energy
