import ColdStartV13.VisitTerminalPhysicalMassDerivativeCommon
namespace ColdStartV13.VisitTerminalOriginalMassDerivative
open Set Real Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalRowLikelihood (var num post)
open ColdStartV13.VisitTerminalPairedRow (dens weightedPair)
open ColdStartV13.VisitTerminalNativeConservativeMass (mass)
open ColdStartV13.VisitTerminalActualScalarTransport (normal)
open ColdStartV13.VisitTerminalRowMarkMoments (fibres four)
open scoped ENNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1300000
variable {Θ A I:Type*}[MeasurableSpace Θ][MeasurableSpace A][Nonempty A][StandardBorelSpace A][Fintype I]
local notation "E" => ColdStartV13.GaussianSobolev.V I
local notation "B" => ColdStartV13.VisitActualMatrixAdjoint.std (I:=I)

private theorem fibre4 {V:Type*}[NormedAddCommGroup V][MeasurableSpace V][BorelSpace V][SecondCountableTopology V]
    (μ:Measure A)[IsProbabilityMeasure μ](S:A→Θ)(mS:Measurable S)(F:A→V)(mF:Measurable F)(hF:MemLp F 4 μ):
    ∀ᵐθ∂μ.map S,MemLp F 4 (condDistrib id S μ θ):=
  (fibres μ S mS _ (mF.norm.pow_const 4) (hF.integrable_norm_pow (by norm_num: (4:ℕ)≠0))).mono
    (fun _ H=>four mF.aestronglyMeasurable H)

/-- Exact pairing of the two actual physical scalar h derivatives.
Input is only the genuine fixed-time Gaussian momentum score equality,
not its derivative and not a common version of conditional expectations
for uncountably many h. The reference side marginal and Haar are fixed. -/
theorem actual (μ:Measure A)[IsProbabilityMeasure μ](S:A→Θ)(mS:Measurable S)
    (R:A→E×E)(mR:Measurable R)(r4:MemLp R 4 μ)
    {β χ p:ℝ}(hp:10≤p)(hb:0<β)(hχ:0≤χ)(hχ₁:χ≤128/127)
    (U Z F:A→ℝ)(mU:Measurable U)(mZ:Measurable Z)(mF:Measurable F)
    (iU:MemLp U 4 μ)(iZ:MemLp Z 4 μ)(iF:MemLp F 4 μ)(q:E):
    let κ:=condDistrib id S μ
    let ν:=(μ.map S).prod (volume:Measure E)
    (∀h∈Icc 0 (1/p),∀ᵐ z∂ν,β*(post (κ z.1) R β χ p h z.2 Z+(1+h)*post (κ z.1) R β χ p h z.2 F)=
      inner ℝ q z.2+normal (κ z.1) R β χ p h q z.2) →
    ∀ᵐ z∂ν,∀h∈Ioo 0 (1/p),
      β⁻¹*deriv (fun t=>mass (κ z.1) R U β χ p t z.2*
        (inner ℝ q z.2+normal (κ z.1) R β χ p t q z.2)) h =
      dens (κ z.1) R β χ p h z.2*VisitTerminalPairVariation.price (κ z.1) R β χ p h z.2 U Z F:=by
  intro κ ν eq
  let P:=μ.map S
  let X:=fun h (z:Θ×E)=>mass (κ z.1) R U β χ p h z.2*(inner ℝ q z.2+normal (κ z.1) R β χ p h q z.2)
  let Y:=fun h (z:Θ×E)=>β*weightedPair (κ z.1) R β χ p h z.2 U Z F
  let :IsMarkovKernel κ:=inferInstanceAs (IsMarkovKernel (condDistrib id S μ))
  have hp₀:0<p:=by linarith
  obtain ⟨hv₀,hV⟩:=VisitTerminalGaussianHPrice.physical_window hp hb hχ hχ₁
  have hv(h:ℝ)(hh:h∈Icc 0 (1/p)):0<var β χ p h:=hv₀.trans_le (hV h hh).1
  obtain ⟨mX,mY⟩:=VisitTerminalPhysicalPairMeas.actual κ R mR β χ p q U Z F mU mZ mF
  have aeF:∀ᵐ θ∂P,MemLp R 4 (κ θ) ∧ MemLp U 4 (κ θ) ∧ MemLp Z 4 (κ θ) ∧ MemLp F 4 (κ θ):=by
    filter_upwards [fibre4 μ S mS R mR r4,fibre4 μ S mS U mU iU,
      fibre4 μ S mS Z mZ iZ,fibre4 μ S mS F mF iF] with θ r u z f
    exact ⟨r,u,z,f⟩
  have prodF:∀ᵐ z∂ν,MemLp R 4 (κ z.1) ∧ MemLp U 4 (κ z.1) ∧ MemLp Z 4 (κ z.1) ∧ MemLp F 4 (κ z.1):=
    (Measure.quasiMeasurePreserving_fst (μ:=P) (ν:=(volume:Measure E))).ae aeF
  have bound(z:Θ×E)(r:MemLp R 4 (κ z.1))(G:A→ℝ)(g:MemLp G 4 (κ z.1)):
      Integrable (fun a=>(1+‖R a‖)^2*|G a|) (κ z.1):=by
    have h0:=VisitTerminalIntegratedOriginal.square_price (κ z.1) R r
    exact memLp_one_iff_integrable.mp (h0.mul (by simpa only [Real.norm_eq_abs] using
      (g.mono_exponent (by norm_num : (2:ℝ≥0∞)≤4)).norm))
  have dY(z:Θ×E)(r:MemLp R 4 (κ z.1))(u:MemLp U 4 (κ z.1))(v:MemLp Z 4 (κ z.1))(f:MemLp F 4 (κ z.1))
      (h:ℝ)(hh:h∈Icc 0 (1/p)):
      HasDerivAt (fun t=>Y t z) (β*(dens (κ z.1) R β χ p h z.2*
        VisitTerminalPairVariation.price (κ z.1) R β χ p h z.2 U Z F)) h:=
    (VisitTerminalPairVariation.actual R mR (hv h hh) z.2 U Z F mU mZ mF
      ((VisitTerminalIntegratedOriginal.square_price (κ z.1) R r).integrable (by norm_num))
      (bound z r U u) (bound z r Z v) (bound z r F f)).const_mul β
  have cXY:∀ᵐ z∂ν,ContinuousOn (fun h=>X h z) (Icc 0 (1/p)) ∧
      ContinuousOn (fun h=>Y h z) (Icc 0 (1/p)):=by
    filter_upwards [prodF] with z hz
    obtain ⟨r,u,v,f⟩:=hz
    constructor
    · intro h hh
      exact (VisitTerminalActualScalarTransport.physical B (κ z.1) R mR U mU (bound z r U u)
        ((VisitTerminalIntegratedOriginal.square_price (κ z.1) R r).integrable (by norm_num)) (hv h hh) q z.2).continuousAt.continuousWithinAt
    · intro h hh
      exact (dY z r u v f h hh).continuousAt.continuousWithinAt
  have hEq:∀h∈Icc 0 (1/p),X h=ᵐ[ν] Y h:=fun h hh=>
    (eq h hh).mono (fun z hz=>VisitTerminalMassPhysicalNormalization.actual (κ z.1) R mR U Z F (hv h hh) q z.2 hz)
  have hD:=VisitTerminalHCommonDerivative.actual ν hp₀ X Y mX mY hEq cXY
  filter_upwards [hD,prodF] with z hz hm
  intro h hh
  obtain ⟨r,u,v,f⟩:=hm
  change β⁻¹*deriv (fun t=>X t z) h=_
  rw [hz.2 h hh,(dY z r u v f h ⟨hh.1.le,hh.2.le⟩).deriv,←mul_assoc,inv_mul_cancel₀ hb.ne',one_mul]
end
end ColdStartV13.VisitTerminalOriginalMassDerivative
#print axioms ColdStartV13.VisitTerminalOriginalMassDerivative.actual
