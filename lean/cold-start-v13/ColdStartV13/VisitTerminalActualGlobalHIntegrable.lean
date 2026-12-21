import ColdStartV13.VisitTerminalGlobalHCarrier
import ColdStartV13.VisitTerminalGlobalObservedDensity
import ColdStartV13.VisitTerminalDerivativeJointPrecision
namespace ColdStartV13.VisitTerminalActualGlobalHIntegrable
open MeasureTheory ProbabilityTheory Set Real
open ColdStartV13.VisitTerminalRowLikelihood (var dvar score denom)
open ColdStartV13.VisitTerminalPairedRow (dens)
open ColdStartV13.VisitTerminalMarkedBayes (center)
open scoped ENNReal ProbabilityTheory MeasureTheory
noncomputable section
set_option maxHeartbeats 1400000
variable {Θ A E:Type*}[MeasurableSpace Θ][MeasurableSpace A][Nonempty A][StandardBorelSpace A]
 [NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]

/-- Global ordinary integrability before the signed #89 estimate: all
original Y,N strata and the exact h,O carrier may be integrated in either
order. The moments are taken on one true joint raw tape and not bounded
side by side. This is a qualitative Fubini theorem, not the advertised
precision-averaged quantitative inequality. -/
theorem actual (μ:Measure A)[IsProbabilityMeasure μ](S:A→Θ)(mS:Measurable S)
    (R:A→E×E)(mR:Measurable R)(r4:MemLp R 4 μ)
    {b χ p:ℝ}(hp:10≤p)(hb:0<b)(hχ:0≤χ)(hχ₁:χ≤128/127)
    (U Z F:A→ℝ)(mU:Measurable U)(mZ:Measurable Z)(mF:Measurable F)
    (iU:MemLp U 4 μ)(iZ:MemLp Z 4 μ)(iF:MemLp F 4 μ):
    let κ:=condDistrib id S μ
    let D:=fun h (q:Θ×E)=>dens (κ q.1) R b χ p h q.2*
      VisitTerminalPairVariation.price (κ q.1) R b χ p h q.2 U Z F
    Integrable (Function.uncurry D)
      ((volume.restrict (Ioc 0 (1/p))).prod ((μ.map S).prod (volume:Measure E))) :=by
  intro κ D
  let law:=μ.prod (stdGaussian E)
  let J:=fun G:A→ℝ=>G ∘ (Prod.fst:A×E→A)
  let v₀:=b^2/(2*p)
  let c₀:=2*b^2*χ/p
  let k:=ENNReal.ofReal ((Module.finrank ℝ E:ℝ)*c₀/(2*v₀))
  let wdw:Measure ℝ:=volume.restrict (Ioc 0 (1/p))
  let ν:Measure (Θ×E):=(μ.map S).prod (volume:Measure E)
  let :IsMarkovKernel κ:=inferInstanceAs (IsMarkovKernel (condDistrib id S μ))
  let :IsProbabilityMeasure (μ.map S):=(Measure.isProbabilityMeasure_map_iff mS.aemeasurable).2 inferInstance
  have wdw_f:IsFiniteMeasure wdw:=by dsimp [wdw];infer_instance
  obtain ⟨hv₀,hwindow⟩:=VisitTerminalGaussianHPrice.physical_window hp hb hχ hχ₁
  have hc₀:0≤c₀:=by dsimp [c₀];positivity
  obtain ⟨q,hq,hQ⟩:=VisitTerminalGaussianHPrice.physical μ R mR r4 b χ p v₀ c₀ hv₀ hc₀
  let B:=VisitTerminalHUniform.pay law (J U) (J Z) k q+
    2*VisitTerminalHUniform.pay law (J U) (J F) k q+eLpNorm (J U) 2 law*eLpNorm (J F) 2 law
  have fin (G:A→ℝ)(iG:MemLp G 4 μ):
      eLpNorm (J G) 4 law≠⊤ ∧ eLpNorm (J G) 2 law≠⊤:=
    ⟨(iG.comp_fst _).eLpNorm_lt_top.ne,((iG.comp_fst _).mono_exponent (by norm_num : (2:ℝ≥0∞)≤4)).eLpNorm_lt_top.ne⟩
  obtain ⟨hU₄,hU₂⟩:=fin U iU
  obtain ⟨hZ₄,hZ₂⟩:=fin Z iZ
  obtain ⟨hF₄,hF₂⟩:=fin F iF
  have bFin:B≠⊤:=by dsimp [B,k,VisitTerminalHUniform.pay];finiteness
  obtain ⟨mD,mV⟩:=VisitTerminalDerivativeJointPrecision.actual κ R mR (fun _=>b) measurable_const χ U Z F mU mZ mF
  let L:=fun x:ℝ×(Θ×E)=>((x.2.1,(x.1,p)),x.2.2)
  have mL:Measurable L:=by dsimp [L];fun_prop
  have Dm:Measurable (Function.uncurry D):=(mD.comp mL).mul (mV.comp mL)
  refine ⟨Dm.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm,lintegral_prod _ Dm.enorm.aemeasurable]
  have A:∀ᵐ t∂wdw,(∫⁻x,‖D t x‖ₑ ∂ν)≤B:=by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc 0 (1/p)) measurableSet_Ioc] with h hh
    have hp₀:0<p:=by linarith
    obtain ⟨hvar,hc⟩:=hwindow h ⟨hh.1.le,hh.2⟩
    have hv:0<var b χ p h:=hv₀.trans_le hvar
    obtain ⟨iQ,hQc⟩:=hQ h hvar hc
    let O:=fun z:A×E=>center b h (R z.1)+sqrt (var b χ p h) • z.2
    let H:=fun z:A×E=>(S z.1,O z)
    let DD:=fun z:Θ×E=>dens (κ z.1) R b χ p h z.2
    let V:=fun z:Θ×E=>VisitTerminalPairVariation.price (κ z.1) R b χ p h z.2 U Z F
    let Q:=fun z:A×E=>score b χ p h (R z.1) (O z)
    let M:VisitTerminalHUniform.Info (A×E):=⟨MeasurableSpace.comap H inferInstance⟩
    let c:=-(Module.finrank ℝ E:ℝ)*dvar b χ h/(2*var b χ p h)
    obtain ⟨mDD,hH⟩:=VisitTerminalGlobalObservedDensity.actual μ S mS R mR hv
    have mH:Measurable H:=by dsimp [H,O,VisitTerminalMarkedBayes.center];fun_prop
    have mVV:Measurable V:=mV.comp (mL.comp (measurable_const.prodMk measurable_id))
    have d0(z:Θ×E):0≤DD z:=mul_nonneg (by unfold ColdStartV13.HeatEquation.prefactor;positivity)
      (denom R mR hv z.2 (μ:=κ z.1)).le
    have He:(∫⁻x,‖D h x‖ₑ ∂ν)=eLpNorm (V ∘ H) 1 law:=by
      rw [eLpNorm_one_eq_lintegral_enorm (mVV.comp mH).aestronglyMeasurable]
      simp only [Function.comp_apply]
      have pH:law.map H=ν.withDensity (fun z=>ENNReal.ofReal (DD z)):=hH
      have pD:Measurable (fun z=>ENNReal.ofReal (DD z)):=mDD.ennreal_ofReal
      rw [←lintegral_map mVV.enorm mH,pH,lintegral_withDensity_eq_lintegral_mul ν pD mVV.enorm]
      exact lintegral_congr (fun z=>by
        change ‖DD z*V z‖ₑ=ENNReal.ofReal (DD z)*‖V z‖ₑ
        simp only [←ofReal_norm,norm_mul,Real.norm_of_nonneg (d0 z),ENNReal.ofReal_mul (d0 z)])
    have exactP:V ∘ H=ᵐ[law] VisitTerminalHUniform.price law M (J U) (J Z) (J F) Q c h:=
      VisitTerminalGlobalHCarrier.actual μ S mS R mR hv U Z F mU mZ mF
      (iU.mono_exponent (by norm_num)) (iZ.mono_exponent (by norm_num)) (iF.mono_exponent (by norm_num)) iQ
    rw [He,eLpNorm_congr_ae (p:=1) exactP]
    apply VisitTerminalHUniform.uniform law M (J U) (J Z) (J F) Q (c:=c) (t:=h) (k:=k) (q:=q) (e:=2)
    · rw [←ofReal_norm,Real.norm_eq_abs]
      apply ENNReal.ofReal_le_ofReal
      dsimp [c,k]
      rw [abs_div,abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos (mul_pos (by norm_num) hv)]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity) (by gcongr)
    · exact hQc
    · rw [←ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (by linarith [hh.1])]
      exact (ENNReal.ofReal_le_ofReal (show 1+h≤2 by
        linarith [hh.2,one_div_le_one_div_of_le (by norm_num:0<(1:ℝ)) (by linarith:1≤p)])).trans_eq (by norm_num)
  calc
    _ ≤ ∫⁻_:ℝ,B ∂wdw:=lintegral_mono_ae A
    _ < ⊤:=by rw [lintegral_const];finiteness
end
end ColdStartV13.VisitTerminalActualGlobalHIntegrable
#print axioms ColdStartV13.VisitTerminalActualGlobalHIntegrable.actual
