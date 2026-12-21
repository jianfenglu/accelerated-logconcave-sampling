import ColdStartV13.VisitTerminalActualCombinedCap
import ColdStartV13.VisitTerminalRoughLagAggregate
import ColdStartV13.VisitTerminalRoughLagCard

namespace ColdStartV13.VisitTerminalRoughNativeCapFromRows
open Set Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitTerminalPaddedFrame (act ldir)
open ColdStartV13.VisitTerminalOriginalPhaseVectors (momentum position)
open ColdStartV13.VisitPositionHessianRoot (hessianRoot)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.VisitPostChartFourthTransport (fourth)
open ColdStartV13.VisitTerminalCombinedRoughCap (rms)
open ColdStartV13.VisitTerminalCalibratedDirect (hi)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open scoped ENNReal ContDiff ProbabilityTheory Gradient MeasureTheory
noncomputable section
set_option maxHeartbeats 850000
variable {m d:ℕ}
local notation "X" => Space d
local notation "ObsBlock" => ((X×(Fin m→X))×X)

/-- Original finite-p coarse upper cap, paid from the literal root and
each visited local row on one original B_p. The unfinished chart wiring
is precisely the three same-observation CE identifications plus the
weighted row test for corrected pair. There is no extra per-side budget. -/
theorem actual (C:Data d) (μ:Measure (State d (m+1)))[IsProbabilityMeasure μ](hm:HasMoment μ)
    (f:State d (m+1)→ℝ)(hf:ContDiff ℝ 2 f)(hf₀:∀z,0<f z)(h4:fourth μ f≠⊤)
    (η:Fin m→ℝ)(i:Fin m)(hη:∑k,(η k)^2≤1/128)
    (J:X→ℝ)(hJ:ContDiff ℝ 4 J)(jPSD:∀x z,0≤fderiv ℝ (fderiv ℝ J) x z z)
    {K₀:NNReal}(hJK:LipschitzWith K₀ (gradient J))
    (hsqrt:∀y,‖hessianRoot J (hJ.of_le (by norm_num)) y‖≤sqrt C.a)
    {p I K:ℝ}(hp:p∈Icc 10 (endPoint C.L+4))(hI:0≤I)(hK:0≤K) :
    let ν:=μ.prod (stdGaussian X)
    let y:=fun z:State d (m+1)=>z.1
    let rows₀:=fun z:State d (m+1)=>fun k:Fin m=>peek k.castSucc z
    let S₁:=fun z:State d (m+1)=>peek (Fin.last m) z
    let O:=hi y rows₀ S₁ η p
    let U:=position f J
    let Z₀:=momentum f (ldir η)
    let F₀:=momentum f (act η-ldir η)
    let Hess:=hessianRoot J (hJ.of_le (by norm_num))
    let HZ:=VisitTerminalTrueCurvaturePrice.marked y Hess Z₀
    let upper:=ColdStartV13.VisitTerminalTrueCurvaturePrice.upper μ y rows₀ S₁
    let Ix:=Option (N C.p (C.H-1))
    ∀(W:Ix→Type*) [∀ i,NormedAddCommGroup (W i)]
      (u δ h z:ObsBlock→X)(M:ObsBlock→((i:Ix)→W i)),
    MemLp (u ∘ O) 2 ν → AEStronglyMeasurable (δ ∘ O) ν →
    AEStronglyMeasurable (h ∘ O) ν →
    (∀i,AEStronglyMeasurable (fun t=>M (O t) i) ν) →
    ν[(U ∘ Prod.fst)|MeasurableSpace.comap O inferInstance]=ᵐ[ν] (fun t=>u (O t)+δ (O t)) →
    ν[(F₀ ∘ Prod.fst)|MeasurableSpace.comap O inferInstance]=ᵐ[ν]
      (fun t=>h (O t)-((1/2:ℝ)*η i) • (u (O t)+δ (O t))) →
    ν[(Z₀ ∘ Prod.fst)|MeasurableSpace.comap O inferInstance]=ᵐ[ν] (z ∘ O) →
    rms ν (u ∘ O)≤I → rms ν (z ∘ O)≤3*p*K →
    (∀ᵐ t ∂ν,‖δ (O t)‖^2+‖h (O t)‖^2≤(C.q⁻¹)^23*(∑ i,‖M (O t) i‖^2)) →
    (∀ i,(∫⁻ t,ENNReal.ofReal (‖M (O t) i‖^2) ∂ν)≤ENNReal.ofReal (2+4*(C.q⁻¹)^110*K)) →
    upper U η p+upper F₀ η p+2*upper HZ η p+3*C.a*upper F₀ η p+
      (2:ℝ)^(-4*(C.L:ℝ))≤(2:ℝ)^(20*(C.L:ℝ))*(1+I+K) := by
  intro ν y rows₀ S₁ O U Z₀ F₀ Hess HZ upper Ix W _ u δ h z M iu mδ mh mM eU eF eZ bu bz geom paid
  have hb:=VisitTerminalRoughLagPolynomial.qInv_ge_two C
  have hc:(Fintype.card Ix:ℝ)≤(C.q⁻¹)^2 := (VisitTerminalRoughLagCard.actual C).2.1
  let B : (State d (m+1)×X)→Ix→ℝ := fun x j=>‖M (O x) j‖
  have eB (x:State d (m+1)×X) (j:Ix) : ‖B x j‖^2=‖M (O x) j‖^2 := by
    dsimp only [B]
    rw [Real.norm_of_nonneg (norm_nonneg _)]
  have mB(j:Ix):AEStronglyMeasurable (fun x=>B x j) ν := (mM j).norm
  have gB : ∀ᵐ t ∂ν,‖δ (O t)‖^2+‖h (O t)‖^2≤(C.q⁻¹)^23*(∑ i,‖B t i‖^2) := by
    simpa only [eB] using geom
  have bB (j:Ix) : (∫⁻ t,ENNReal.ofReal (‖B t j‖^2) ∂ν)≤ENNReal.ofReal (2+4*(C.q⁻¹)^110*K) := by
    simpa only [eB] using paid j
  obtain ⟨iδ,ih,bδh⟩:=VisitTerminalRoughLagAggregate.same_law (j:=23) ν (δ ∘ O) (h ∘ O)
    B hb hI hK hc mδ mh mB gB bB
  have hA:90≤C.A:=by have ha:=C.hA;omega
  exact VisitTerminalActualCombinedCap.actual (A:=C.A) (K:=C.k) (s:=C.s) (j:=137)
    μ hm f hf hf₀ h4 η i hη J hJ jPSD hJK C.pars.1.le C.pars.2.1 hsqrt
    rfl hA C.cut C.pars.2.2 (by decide) hp hI hK u δ h z iu iδ ih eU eF eZ bu bδh bz
end
end ColdStartV13.VisitTerminalRoughNativeCapFromRows
#print axioms ColdStartV13.VisitTerminalRoughNativeCapFromRows.actual

