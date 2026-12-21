import ColdStartV13.V0903ClockRemainderCost

/-! Recover the full physical upper array square from its genuine
conditional vector. This is done at a fixed precision; no joint
measurable choice of the smooth likelihood at different p is required. -/
namespace ColdStartV13.V0903ClockProjectedEnergy
open MeasureTheory
open ColdStartV13.VisitTerminalProjectedLaw (cost)
noncomputable section
variable {Ω B X E:Type*}[MeasurableSpace Ω][m:MeasurableSpace B][MeasurableSpace X]
  [NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E][MeasurableSpace E][BorelSpace E]

theorem actual (μ:Measure Ω)[IsFiniteMeasure μ](ν:Measure X)(T:Ω→B)(hT:Measurable T)
    (pack:X≃ᵐB)(F:Ω→E)(iF:MemLp F 2 μ)(f:X→E)(hf:Measurable f)
    (law:μ.map T=ν.map pack)(ce:μ[F|m.comap T]=ᵐ[μ] f ∘ pack.symm ∘ T):
    ENNReal.ofReal (cost μ T F)=(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂ν):=by
  have h2:=OUProjection.memLp_condExp hT.comap_le iF
  have mN:Measurable (fun z:B=>ENNReal.ofReal (‖f (pack.symm z)‖^2)):=
    ((hf.comp pack.symm.measurable).norm.pow_const 2).ennreal_ofReal
  unfold cost
  rw [ofReal_integral_eq_lintegral_ofReal (h2.integrable_norm_pow' (p:=2)) (ae_of_all μ fun _=>sq_nonneg _)]
  calc
    _ = ∫⁻ω,ENNReal.ofReal (‖f (pack.symm (T ω))‖^2) ∂μ:=
      lintegral_congr_ae (ce.mono (fun _ h=>congrArg (fun z:E=>ENNReal.ofReal (‖z‖^2)) h))
    _ = ∫⁻z,ENNReal.ofReal (‖f (pack.symm z)‖^2) ∂μ.map T:=(lintegral_map mN hT).symm
    _ = _:=by rw [law,lintegral_map mN pack.measurable];simp

end
end ColdStartV13.V0903ClockProjectedEnergy
#assert_standard_axioms ColdStartV13.V0903ClockProjectedEnergy.actual
