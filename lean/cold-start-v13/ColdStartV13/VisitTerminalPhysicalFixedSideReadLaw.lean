import ColdStartV13.VisitTerminalNativeWindowLikelihood
import ColdStartV13.VisitTerminalActualMarkedProjection
namespace ColdStartV13.VisitTerminalPhysicalFixedSideReadLaw
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.RetainedWarmLikelihood
open scoped ENNReal ProbabilityTheory
noncomputable section
set_option maxHeartbeats 750000
variable {X K:Type*}[NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X]
 [MeasurableSpace X][BorelSpace X][MeasurableSpace K]
local notation "Γ" => stdGaussian X

def gaussianRead (s:ℝ) (q:X×X):X:=s • q.1+√(1-s^2) • q.2

theorem gaussianRead_meas (s:ℝ):Measurable (gaussianRead (X:=X) s):=by unfold gaussianRead;fun_prop

def readKernel (κ:Kernel X X)(s:ℝ):Kernel X X:=
  (κ.prod (Kernel.const X Γ)).map (gaussianRead s)

instance read_markov (κ:Kernel X X)[IsMarkovKernel κ](s:ℝ):IsMarkovKernel (readKernel κ s):=by
  exact Kernel.IsMarkovKernel.map _ (gaussianRead_meas s)

theorem readKernel_apply (κ:Kernel X X)[IsMarkovKernel κ] (s:ℝ)(x:X):
    readKernel κ s x=retainedLaw (κ x) s:=by
  unfold readKernel retainedLaw
  rw [Kernel.map_apply _ (gaussianRead_meas s),Kernel.prod_apply,Kernel.const_apply]
  rfl

/-- Exact law, retaining Y. First take the actual fixed-N old fibre, then
read the original row, then add its observation Gaussian. This equals
the #89 high kernel constructed from the same old ν and κ. -/
theorem actual (ρ:Measure (X×K))(ν:Measure X)[IsProbabilityMeasure ν]
    (τ:Kernel X K)[IsMarkovKernel τ](hρ:ρ=ν ⊗ₘ τ)
    (κ:Kernel X X)[IsMarkovKernel κ](C:X×K→X)(hC:Measurable C)
    (hκ:∀x,κ x=(τ x).map (fun k=>C (x,k)))(s:ℝ):
    let H:=fun z:(X×K)×X=>(z.1.1,s • C z.1+√(1-s^2) • z.2)
    ((ρ.prod Γ).map H)=ν ⊗ₘ readKernel κ s:=by
  intro H
  have mH:Measurable H:=by dsimp [H];fun_prop
  ext S hS
  rw [Measure.map_apply mH hS,Measure.prod_apply (mH hS),hρ,Measure.lintegral_compProd
    (measurable_measure_prodMk_left (ν:=Γ) (mH hS)),Measure.compProd_apply hS]
  apply lintegral_congr
  intro x
  have hCx:Measurable (fun k:K=>C (x,k)):=hC.comp measurable_prodMk_left
  have q:Measurable (fun z:K×X=>s • C (x,z.1)+√(1-s^2) • z.2):=by fun_prop
  have P:((τ x).map (fun k=>C (x,k))).prod Γ=
    ((τ x).prod Γ).map (Prod.map (fun k=>C (x,k)) id):=by
    simpa only [Measure.map_id] using Measure.map_prod_map (τ x) Γ hCx measurable_id
  rw [readKernel_apply,retainedLaw,hκ x,P]
  change _=((((τ x).prod Γ).map (Prod.map (fun k:K=>C (x,k)) (id:X→X))).map (gaussianRead s)) (Prod.mk x ⁻¹' S)
  rw [Measure.map_map (gaussianRead_meas s) (hCx.prodMap measurable_id)]
  have E:gaussianRead s ∘ Prod.map (fun k=>C (x,k)) id=(fun z:K×X=>s • C (x,z.1)+√(1-s^2) • z.2):=rfl
  rw [E,Measure.map_apply q (measurable_prodMk_left hS),Measure.prod_apply (q (measurable_prodMk_left hS))]
  rfl
end
end ColdStartV13.VisitTerminalPhysicalFixedSideReadLaw
#print axioms ColdStartV13.VisitTerminalPhysicalFixedSideReadLaw.actual
