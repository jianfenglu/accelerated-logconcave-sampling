import ColdStartV13.VisitTerminalPositiveSideUpgrade
import ColdStartV13.VisitTerminalGlobalEndpointFTC
namespace ColdStartV13.VisitTerminalNativeSideDerivativeReorder
open Set Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory MeasureTheory
noncomputable section
set_option maxHeartbeats 770000
variable {A N Y O K:Type*}[MeasurableSpace A][MeasurableSpace N][MeasurableSpace Y]
 [MeasurableSpace O][MeasurableSpace K]

/-- The actual original derivative reference (Y,N)×Haar O disintegrates
with the native original N first and the actual retained-Y conditional.
No different side law is introduced in the signed integration. -/
theorem actual (τ:Measure A)(T:A→N×(Y×K))(mT:Measurable T)
    (P:Measure N)[SFinite P](ρ:Kernel N (Y×K))[IsMarkovKernel ρ]
    (hτ:τ.map T=P ⊗ₘ ρ)(m:Measure O)[SFinite m]:
    let S:=fun z:A=>((T z).2.1,(T z).1)
    let K₀:=ρ.map (Prod.fst:Y×K→Y)
    let Q:=fun z:N×(Y×O)=>((z.2.1,z.1),z.2.2)
    MeasurePreserving Q (P ⊗ₘ K₀.prod (Kernel.const N m)) ((τ.map S).prod m):=by
  intro S K₀ Q
  let A₀:((N×Y)×O)≃ᵐ(N×(Y×O)):=MeasurableEquiv.prodAssoc
  let J:=Prod.map (@Prod.swap N Y) (id:O→O)
  let K₁:=K₀.prod (Kernel.const N m)
  have mJ:Measurable J:=measurable_swap.prodMap measurable_id
  have hS:τ.map S=(P ⊗ₘ K₀).map Prod.swap:=by
    rw [show P ⊗ₘ K₀=(P ⊗ₘ ρ).map (Prod.map id (Prod.fst:Y×K→Y)) from
      Measure.compProd_map measurable_fst,Measure.map_map measurable_swap
        (measurable_id.prodMap measurable_fst),←hτ,
      Measure.map_map (measurable_swap.comp (measurable_id.prodMap measurable_fst)) mT]
    rfl
  have hProd:K₀ ⊗ₖ Kernel.const (N×Y) m=K₁:=by
    ext n s hs
    rw [Kernel.compProd_apply hs,Kernel.prod_apply,Measure.prod_apply hs]
    simp only [Kernel.const_apply]
  have hA:MeasurePreserving A₀ ((P ⊗ₘ K₀).prod m) (P ⊗ₘ K₁):=by
    refine ⟨A₀.measurable,?_⟩
    rw [←Measure.compProd_const,Measure.compProd_assoc',hProd]
  have hMap:MeasurePreserving J ((P ⊗ₘ K₀).prod m) ((τ.map S).prod m):=by
    refine ⟨mJ,?_⟩
    rw [hS,←Measure.map_prod_map (P ⊗ₘ K₀) m measurable_swap measurable_id,Measure.map_id]
  exact hMap.comp (MeasurePreserving.symm A₀ hA)
end
end ColdStartV13.VisitTerminalNativeSideDerivativeReorder
#print axioms ColdStartV13.VisitTerminalNativeSideDerivativeReorder.actual
