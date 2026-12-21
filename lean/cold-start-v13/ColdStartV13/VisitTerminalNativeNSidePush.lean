import ColdStartV13.VisitTerminalOriginalSideOrder
import ColdStartV13.VisitTerminalPhysicalFixedSideReadLaw
namespace ColdStartV13.VisitTerminalNativeNSidePush
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalOriginalSideOrder (order original_apply)
open scoped ProbabilityTheory MeasureTheory
noncomputable section
set_option maxHeartbeats 850000
variable {A X K:Type*}[MeasurableSpace A]
 [NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X]
 [NormedAddCommGroup K][InnerProductSpace ℝ K][FiniteDimensional ℝ K][MeasurableSpace K][BorelSpace K]
local notation "S" => X×X
local notation "γ" => stdGaussian X

/-- Give the original physical read, already identified for each state
by the exact original fixed-N row algebra. Its full law is the N-first
compProd high kernel, using exactly the same pre-observation Gaussian. -/
theorem actual (μ:Measure A)[IsProbabilityMeasure μ]
    (T:A→S×K)(mT:Measurable T)
    (π:Measure X)[IsProbabilityMeasure π](ρ:Kernel X (X×K))[IsMarkovKernel ρ]
    (hρ:μ.map ((order:((X×X)×K)→X×(X×K)) ∘ T)=π ⊗ₘ ρ)
    (R:A×X→S×X)(_mR:Measurable R)(H:(X×K)×X→S)(mH:Measurable H)
    (hR:∀z,(R z).1=(T z.1).1 ∧ H (((T z.1).1.1,(T z.1).2),z.2)=((R z).1.1,(R z).2)):
    let N:=fun z:A×X=>((R z).1.2,((R z).1.1,(R z).2))
    let high:=(ρ.prod (Kernel.const X γ)).map H
    (μ.prod γ).map N=π ⊗ₘ high:=by
  intro N high
  let Q:=((order:((X×X)×K)→X×(X×K)) ∘ T)
  let E₀:=fun z:A×X=>(Q z.1,z.2)
  let E₁:((X×(X×K))×X)≃ᵐ(X×((X×K)×X)):=MeasurableEquiv.prodAssoc
  let E₂:=Prod.map (id:X→X) H
  have mQ:Measurable Q:=order.continuous.measurable.comp mT
  have m₀:Measurable E₀:=mQ.prodMap measurable_id
  have m₂:Measurable E₂:=measurable_id.prodMap mH
  have hN:N=E₂ ∘ E₁ ∘ E₀:=by
    funext z
    obtain ⟨hs,ht⟩:=hR z
    change ((R z).1.2,((R z).1.1,(R z).2))=((Q z.1).1,H ((Q z.1).2,z.2))
    rw [show Q z.1=((T z.1).1.2,((T z.1).1.1,(T z.1).2)) from original_apply _]
    exact Prod.ext (congrArg Prod.snd hs) ht.symm
  have h0:(μ.prod γ).map E₀=(π ⊗ₘ ρ).prod γ:=by
    change (μ.prod γ).map (Prod.map Q id)=_
    rw [←Measure.map_prod_map μ γ mQ measurable_id,Measure.map_id,hρ]
  have hP:(ρ ⊗ₖ Kernel.const (X×(X×K)) γ)=ρ.prod (Kernel.const X γ):=by
    ext θ U hU
    rw [Kernel.compProd_apply hU,Kernel.prod_apply,Measure.prod_apply hU]
    simp only [Kernel.const_apply]
  have h1:((π ⊗ₘ ρ).prod γ).map E₁=π ⊗ₘ ρ.prod (Kernel.const X γ):=by
    rw [←Measure.compProd_const,Measure.compProd_assoc',hP]
  rw [hN,←Measure.map_map m₂ (E₁.measurable.comp m₀),←Measure.map_map E₁.measurable m₀,h0,h1,
    Measure.compProd_map mH]
end
end ColdStartV13.VisitTerminalNativeNSidePush
#print axioms ColdStartV13.VisitTerminalNativeNSidePush.actual
