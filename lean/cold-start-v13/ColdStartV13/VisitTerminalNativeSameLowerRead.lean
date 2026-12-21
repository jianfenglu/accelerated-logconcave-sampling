import ColdStartV13.VisitTerminalNativeWindowFamily
namespace ColdStartV13.VisitTerminalNativeSameLowerRead
open Set Real MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGeneralSideFrame
open ColdStartV13.VisitRetainedOUProjection ColdStartV13.VisitRetainedKernelLaw
open ColdStartV13.VisitGeneralGainObservation
open ColdStartV13.VisitGeneralGainClock
open ColdStartV13.VisitTerminalPhysicalFixedSideReadLaw (readKernel readKernel_apply)
open scoped MeasureTheory ProbabilityTheory
noncomputable section
set_option maxHeartbeats 740000
variable {I K:Type*}[Fintype I][DecidableEq I]
 [NormedAddCommGroup K][InnerProductSpace ℝ K][FiniteDimensional ℝ K][MeasurableSpace K][BorelSpace K]
local notation "X" => V I

/-- A fixed-N frame based on the actual high reading projects by its own
OU time to the literal lower reading of the same source and Gaussian
row. This returns equality of measures, not just tested costs. -/
theorem actual (ρ:Measure (X×K))[IsProbabilityMeasure ρ](C:X×K→L[ℝ]X)
    (D:Frame I I)(g:ℝ→ℝ){a v p σ η:ℝ}(r:Regular D a v σ η)
    (hp:p∈Icc a (a+1))(hvg:D.gain v=g v)(hpg:D.gain p=g p)(hv:D.gain v≤1):
    let H:=fun q (z:(X×K)×X)=>(z.1.1,g q • C z.1+√(1-(g q)^2) • z.2)
    D.μ=(ρ.prod (stdGaussian X)).map (H v) →
    retainedLower D.μ (time D.gain v p)=(ρ.prod (stdGaussian X)).map (H p):=by
  intro H hD
  let ν:=ρ.fst
  let K₀:=ρ.condKernel
  let κ:=((Kernel.id (α:=X)).prod K₀).map C
  let _:IsProbabilityMeasure ν:=inferInstance
  let _:IsMarkovKernel K₀:=inferInstance
  let _:IsMarkovKernel κ:=Kernel.IsMarkovKernel.map _ C.continuous.measurable
  have cr(x:X):κ x=(K₀ x).map (fun k=>C (x,k)):=by
    change (((Kernel.id (α:=X)).prod K₀).map C) x=_
    rw [Kernel.map_apply _ C.continuous.measurable,Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod,
      Measure.map_map C.continuous.measurable measurable_prodMk_left]
    rfl
  have Hq(q:ℝ):(ρ.prod (stdGaussian X)).map (H q)=ν ⊗ₘ readKernel κ (g q):=
    VisitTerminalPhysicalFixedSideReadLaw.actual ρ ν K₀ (ρ.disintegrate K₀).symm κ C C.continuous.measurable cr (g q)
  have hHi(x:X):readKernel κ (g v) x=ColdStartV13.RetainedWarmLikelihood.retainedLaw (κ x) (D.gain v):=by
    rw [hvg]
    exact readKernel_apply κ (g v) x
  have hK:lowerMomentumKernel (readKernel κ (g v)) (time D.gain v p)=readKernel κ (D.gain p):=by
    ext1 x
    rw [lowerMomentumKernel_apply,hHi,readKernel_apply]
    exact observed (κ x) r.chart.toWindow hp hv
  rw [hD,Hq v,Hq p,←hpg,retained_lower_measure_disintegration,hK]
end
end ColdStartV13.VisitTerminalNativeSameLowerRead
#print axioms ColdStartV13.VisitTerminalNativeSameLowerRead.actual
