import ColdStartV13.VisitTerminalPhysicalFixedSideReadLaw
namespace ColdStartV13.VisitTerminalLiveMarkedProjection
open Set Filter Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitScaledPrecisionGain ColdStartV13.VisitGeneralGainClock
open ColdStartV13.VisitRetainedOUProjection ColdStartV13.OUIntegratedMark
open ColdStartV13.OUGradientBudget (observedPair)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 850000
variable {Z A E M:Type*}[MeasurableSpace Z][MeasurableSpace A]
 [NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]
 [NormedAddCommGroup M][NormedSpace ℝ M][CompleteSpace M]
local notation "Γ" => stdGaussian E

/-- Original gain/clock specialization of the checked marked projection.
The lower precision tests can use the precisely same Bayes mark and the
#89 clock, because that clock gives exactly the true lower gain and noise. -/
theorem actual (ρ:Measure Z)[IsProbabilityMeasure ρ](Y:Z→A)(hY:Measurable Y)(C:Z→E)(hC:Measurable C)
    (f:Z→M)(hf:StronglyMeasurable f)(iF:Integrable f ρ)
    {χ h a v p:ℝ}(hχ:0≤χ)(hχ':χ≤128/127)(hh:0≤h)(hh':h≤1/10)
    (ha:10≤a)(hv:v∈Icc (a+2) (a+3))(hvp:h*(v+2)≤3/2)(hp:p∈Icc a (a+1))
    (u l:A×E→M)(hu:StronglyMeasurable u)(hl:StronglyMeasurable l):
    let μ:=ρ.prod Γ
    let g:=scaledGain χ h
    let H:=fun q (z:Z×E)=>(Y z.1,g q • C z.1+√(1-(g q)^2) • z.2)
    let ν:=(μ.map (H v)).prod Γ
    let R:=fun z:(A×E)×E=>(z.1.1,observedPair (time g v p) (z.1.2,z.2))
    μ[(fun z=>f z.1)|MeasurableSpace.comap (H v) inferInstance]=ᵐ[μ] (fun z=>u (H v z)) →
    μ[(fun z=>f z.1)|MeasurableSpace.comap (H p) inferInstance]=ᵐ[μ] (fun z=>l (H p z)) →
    ν[(fun z=>u z.1)|MeasurableSpace.comap R inferInstance]=ᵐ[ν] (fun z=>l (R z)):=by
  intro μ g H ν R huH hlH
  let w:=VisitTerminalLiveGainChart.live hχ hχ' hh hh' ha hv hvp
  have wv:v∈Icc a v:=⟨by linarith [hv.1],le_rfl⟩
  have hα:(g v)^2<1:=by linarith [(w.bounds wv).1]
  let t:=time g v p
  let r:=exp (-t)
  obtain ⟨ht,hg⟩:=attenuation w.toWindow hp
  have hr:0<r:=exp_pos _
  have hr':r^2≤1:=by
    have e:r≤1:=exp_le_one_iff.mpr (by linarith)
    simpa using pow_le_pow_left₀ hr.le e 2
  have hc:0≤clock t:=sub_nonneg.mpr (one_le_exp_iff.mpr (by linarith))
  have hsq:r^2*exp (2*t)=1:=by
    dsimp [r]
    rw [pow_two,←exp_add,←exp_add,show (-t+-t)+2*t=0 by ring,exp_zero]
  have hstd:√(1-r^2)=r*√(clock t):=by
    have e:1-r^2=(r*√(clock t))^2:=by
      rw [mul_pow,sq_sqrt hc,clock,mul_sub,mul_one,hsq]
    rw [e,sqrt_sq (mul_nonneg hr.le (sqrt_nonneg _))]
  have P:=VisitTerminalActualMarkedProjection.actual ρ Y hY C hC f hf iF hα hr' u l hu hl
  have hlG : (fun z:Z×E=>(Y z.1,(r*g v) • C z.1+√(1-(r*g v)^2) • z.2))=H p:=by
    funext z
    change exp (-time g v p)*g v=g p at hg
    simp only [H,r,t,hg]
  rw [hlG] at P
  have hR:(fun z:(A×E)×E=>(z.1.1,r • z.1.2+√(1-r^2) • z.2))=R:=by
    funext z
    rw [hstd]
    change (_,r • z.1.2+(r*√(clock t)) • z.2)=(_,r • (z.1.2+√(clock t) • z.2))
    rw [smul_add,smul_smul]
  rw [hR] at P
  exact P huH hlH
end
end ColdStartV13.VisitTerminalLiveMarkedProjection
#print axioms ColdStartV13.VisitTerminalLiveMarkedProjection.actual
namespace ColdStartV13.VisitTerminalPhysicalClockConditional
open Set Filter Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitGeneralGainClock ColdStartV13.VisitScaledPrecisionGain
open ColdStartV13.VisitRetainedOUProjection ColdStartV13.VisitTerminalPhysicalFixedSideReadLaw
open ColdStartV13.OUGradientBudget (observedPair)
open scoped ENNReal ProbabilityTheory
noncomputable section
set_option maxHeartbeats 1000000
variable {I K M:Type*}[Fintype I][MeasurableSpace K]
 [NormedAddCommGroup M][NormedSpace ℝ M][CompleteSpace M]
local notation "X" => ColdStartV13.GaussianSobolev.V I
local notation "Γ" => stdGaussian X

/-- Exact high kernel conditioned via the manuscript gain clock on the
true old bank. The conditioning measure is precisely the #89
Gibbs compProd with the independent further observation Gaussian. -/
theorem actual (ρ:Measure (X×K))[IsProbabilityMeasure ρ]
    (ν:Measure X)[IsProbabilityMeasure ν](τ:Kernel X K)[IsMarkovKernel τ](hρ:ρ=ν ⊗ₘ τ)
    (κ:Kernel X X)[IsMarkovKernel κ](C:X×K→X)(hC:Measurable C)(hκ:∀x,κ x=(τ x).map (fun k=>C (x,k)))
    (f:X×K→M)(hf:StronglyMeasurable f)(iF:MemLp f 2 ρ)
    {χ h a v p:ℝ}(hχ:0≤χ)(hχ':χ≤128/127)(hh:0≤h)(hh':h≤1/10)
    (ha:10≤a)(hv:v∈Icc (a+2) (a+3))(hvp:h*(v+2)≤3/2)(hp:p∈Icc a (a+1))
    (u l:X×X→M)(hu:StronglyMeasurable u)(hl:StronglyMeasurable l):
    let μ:=ρ.prod Γ
    let g:=scaledGain χ h
    let Hi:=readKernel κ (g v)
    let H:=fun q (z:(X×K)×X)=>(z.1.1,g q • C z.1+√(1-(g q)^2) • z.2)
    let Ω:=ν ⊗ₘ Hi.prod (Kernel.const X Γ)
    let R:=fun z:X×(X×X)=>(z.1,observedPair (time g v p) z.2)
    μ[(fun z=>f z.1)|MeasurableSpace.comap (H v) inferInstance]=ᵐ[μ] (fun z=>u (H v z)) →
    μ[(fun z=>f z.1)|MeasurableSpace.comap (H p) inferInstance]=ᵐ[μ] (fun z=>l (H p z)) →
    MemLp u 2 (ν ⊗ₘ Hi) ∧
    Ω[(fun z=>(u (z.1,z.2.1)))|MeasurableSpace.comap R inferInstance]=ᵐ[Ω] (fun z=>l (R z)):=by
  intro μ g Hi H Ω R huH hlH
  let P:Measure ((X×X)×X):=(μ.map (H v)).prod Γ
  let A:((X×X)×X)≃ᵐ(X×(X×X)):=MeasurableEquiv.prodAssoc
  let V:=fun z:((X×X)×X)=>(z.1.1,observedPair (time g v p) (z.1.2,z.2))
  let F₀:=fun z:((X×X)×X)=>z.1
  have mH:Measurable (H v):=by dsimp [H];fun_prop
  have mF₀:Measurable F₀:=measurable_fst
  have mR:Measurable R:=by dsimp [R,observedPair];fun_prop
  have mV:Measurable V:=mR.comp A.measurable
  have hH:μ.map (H v)=ν ⊗ₘ Hi:=VisitTerminalPhysicalFixedSideReadLaw.actual ρ ν τ hρ κ C hC hκ (g v)
  have hu₀:MemLp (fun z:(X×K)×X=>u (H v z)) 2 μ:=
    (MemLp.condExp (by norm_num:1≤(2:ℝ≥0∞)) (iF.comp_fst Γ)).ae_eq huH
  have hu₂:MemLp u 2 (ν ⊗ₘ Hi):=by
    rw [←hH]
    exact (memLp_map_measure_iff hu.aestronglyMeasurable mH.aemeasurable).mpr hu₀
  have hlow:=VisitTerminalLiveMarkedProjection.actual ρ Prod.fst measurable_fst C hC f hf
    (iF.integrable (by norm_num)) hχ hχ' hh hh' ha hv hvp hp u l hu hl huH hlH
  have hP:P.map A=Ω:=by
    have hprod:Hi ⊗ₖ Kernel.const (X×X) Γ=Hi.prod (Kernel.const X Γ):=by
      ext x S hS
      rw [Kernel.compProd_apply hS,Kernel.prod_apply,Measure.prod_apply hS]
      simp only [Kernel.const_apply]
    change (((μ.map (H v)).prod Γ).map A)=_
    rw [hH,←Measure.compProd_const,Measure.compProd_assoc',hprod]
  let keep:=fun z:X×(X×X)=>(z.1,z.2.1)
  have mK:Measurable keep:=measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hJoint:Ω.map (fun z=>(R z,keep z))=P.map (fun z=>(V z,F₀ z)):=by
    rw [←hP,Measure.map_map (mR.prodMk mK) A.measurable]
    rfl
  have hi:Integrable (fun z:((X×X)×X)=>u (F₀ z)) P:=by
    change Integrable (fun z:((X×X)×X)=>u z.1) ((μ.map (H v)).prod Γ)
    rw [hH]
    exact (hu₂.integrable (by norm_num)).comp_fst Γ
  exact ⟨hu₂,VisitTerminalSameMarkedObservation.same Ω P R keep V F₀ mR mK mV mF₀ hJoint u l hu hl hi hlow⟩
end
end ColdStartV13.VisitTerminalPhysicalClockConditional
#print axioms ColdStartV13.VisitTerminalPhysicalClockConditional.actual
