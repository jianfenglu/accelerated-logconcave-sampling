import ColdStartV13.VisitTerminalActualRetainedCovariance
namespace ColdStartV13.VisitTerminalPhysicalConditionalFibre
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalFixedSideKernel ColdStartV13.VisitFiniteGaussianProjection
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ProbabilityTheory
noncomputable section
set_option maxHeartbeats 780000

/-- Map the actual old raw conditional bank into the literal split coordinates.
The retained row is the original fixed `(Y,N)` value, not a newly sampled copy. -/
theorem split {A H K:Type*}[MeasurableSpace A][StandardBorelSpace A][Nonempty A]
    [MeasurableSpace H][StandardBorelSpace H][Nonempty H]
    [MeasurableSpace K][StandardBorelSpace K][Nonempty K]
    (μ:Measure A)[IsProbabilityMeasure μ](T:A≃ᵐ(H×K)):
    let S:=Prod.fst ∘ T
    let ρ:=μ.map T
    let κ:=condDistrib id S μ
    ∀ᵐ z∂μ.map S,(κ z).map T=(ρ.condKernel z).map (Prod.mk z) :=by
  intro S ρ κ
  let :IsProbabilityMeasure ρ:=(Measure.isProbabilityMeasure_map_iff T.measurable.aemeasurable).2 inferInstance
  have hS:Measurable S:=measurable_fst.comp T.measurable
  have hp:ρ.fst=μ.map S:=by rw [Measure.fst,Measure.map_map measurable_fst T.measurable]
  let k:Kernel H (H×K):=(Kernel.id (α:=H)).prod ρ.condKernel
  have kPoint(z:H):k z=(ρ.condKernel z).map (Prod.mk z):=by
    rw [Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod]
  have canon:condDistrib id Prod.fst ρ=ᵐ[ρ.fst] k:=by
    apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable measurable_fst measurable_id
    change ρ.map (fun z:H×K=>(z.1,z))=ρ.fst ⊗ₘ k
    ext U hU
    have hQ:Measurable (fun z:H×K=>(z.1,z)):=measurable_fst.prodMk measurable_id
    rw [Measure.map_apply hQ hU,←congrArg (fun M:Measure (H×K)=>M ((fun z:H×K=>(z.1,z)) ⁻¹' U)) (ρ.disintegrate ρ.condKernel)]
    rw [Measure.compProd_apply (hQ hU),Measure.compProd_apply hU]
    apply lintegral_congr
    intro z
    rw [kPoint,Measure.map_apply measurable_prodMk_left (measurable_prodMk_left hU)]
    rfl
  have back:=condDistrib_map (ν:=μ) (f:=T) (X:=Prod.fst) (Y:=id)
    measurable_fst.aemeasurable aemeasurable_id T.measurable.aemeasurable
  have fwd:=condDistrib_comp (μ:=μ) (X:=S) (Y:=id) hS.aemeasurable aemeasurable_id T.measurable
  have e:condDistrib id Prod.fst ρ=ᵐ[μ.map S] κ.map T:=by
    exact back.trans fwd
  rw [hp] at canon
  filter_upwards [canon,e] with z hz hz'
  rw [←Kernel.map_apply _ T.measurable,←hz',hz,kPoint]

/-- Canonical positive Haar fibre on the same physical split bank. In particular
all actual conditional versions can be tested against the same nuisance variable. -/
theorem actual {A H K:Type*}[MeasurableSpace A][StandardBorelSpace A][Nonempty A]
    [NormedAddCommGroup H][NormedSpace ℝ H][FiniteDimensional ℝ H][MeasurableSpace H][BorelSpace H]
    [NormedAddCommGroup K][InnerProductSpace ℝ K][FiniteDimensional ℝ K][MeasurableSpace K][BorelSpace K]
    (μ:Measure A)[IsProbabilityMeasure μ](T:A≃ᵐ(H×K))
    (m:Measure H)[SFinite m](p:H×K→ℝ){j:ℕ}(hT:TameRatio p j)
    (hμ:μ.map T=densityLaw (m.prod volume) p):
    let S:=Prod.fst ∘ T
    let κ:=condDistrib id S μ
    ∀ᵐ z∂μ.map S,(κ z).map T=
      (densityLaw volume (fun k=>p (z,k)/(∫u:K,p (z,u)))).map (Prod.mk z) :=by
  intro S κ
  let ρ:=μ.map T
  let :IsProbabilityMeasure ρ:=(Measure.isProbabilityMeasure_map_iff T.measurable.aemeasurable).2 inferInstance
  have hp:ρ.fst=μ.map S:=by rw [Measure.fst,Measure.map_map measurable_fst T.measurable]
  have f:=VisitTerminalFixedSideKernel.actual m p hT ρ hμ
  rw [hp] at f
  filter_upwards [split μ T,f] with z hz e
  rw [hz,e]
end
end ColdStartV13.VisitTerminalPhysicalConditionalFibre
#print axioms ColdStartV13.VisitTerminalPhysicalConditionalFibre.actual
