import ColdStartV13.VisitTerminalNativeSideDerivativeReorder
namespace ColdStartV13.VisitTerminalNativeOuterSignedFubini
open Set Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory MeasureTheory
noncomputable section
set_option maxHeartbeats 650000
variable {A N Y O K:Type*}[MeasurableSpace A][MeasurableSpace N][MeasurableSpace Y]
 [MeasurableSpace O][MeasurableSpace K]

/-- Exact outer signed integration on the original side, with any
fixed-N conditional integration already performed. No global integral
of absolute mixed payoff over all Y,N,O is needed. -/
theorem actual (τ:Measure A)(T:A→N×(Y×K))(mT:Measurable T)
    (P:Measure N)[SFinite P](ρ:Kernel N (Y×K))[IsMarkovKernel ρ]
    (hτ:τ.map T=P ⊗ₘ ρ)(m:Measure O)[SFinite m]
    (F:(Y×N)×O→ℝ)(direct signed:N→ℝ)(hDirect:Integrable direct P):
    let S:=fun z:A=>((T z).2.1,(T z).1)
    let K₀:=ρ.map (Prod.fst:Y×K→Y)
    let _Q:=fun z:N×(Y×O)=>((z.2.1,z.1),z.2.2)
    Integrable F ((τ.map S).prod m) →
    (∀ᵐ n∂P,(∫z:Y×O,F ((z.1,n),z.2) ∂(K₀ n).prod m)=direct n+signed n) →
    Integrable signed P ∧ (∫z,F z ∂(τ.map S).prod m)=(∫n,direct n ∂P)+(∫n,signed n ∂P):=by
  intro S K₀ Q hF hE
  let K₁:=K₀.prod (Kernel.const N m)
  have hMap:MeasurePreserving Q (P ⊗ₘ K₁) ((τ.map S).prod m):=
    VisitTerminalNativeSideDerivativeReorder.actual τ T mT P ρ hτ m
  have hF':Integrable (F ∘ Q) (P ⊗ₘ K₁):=
    (hMap.integrable_comp hF.aestronglyMeasurable).2 hF
  have kE(n:N):K₁ n=(K₀ n).prod m:=by
    rw [show K₁=K₀.prod (Kernel.const N m) from rfl,Kernel.prod_apply,Kernel.const_apply]
  have hEs:(fun n=>∫z,F (Q (n,z)) ∂K₁ n)=ᵐ[P] (fun n=>direct n+signed n):=
    hE.mono (fun n hn=>by
      change (∫z:Y×O,F (Q (n,z)) ∂K₁ n)=direct n+signed n
      rw [kE]
      exact hn)
  have iSum:Integrable (fun n=>direct n+signed n) P:=hF'.integral_compProd.congr hEs
  have iS:Integrable signed P:=by
    have e:((fun n=>direct n+signed n)-direct)=signed:=funext (fun n=>add_sub_cancel_left _ _)
    rw [←e]
    exact iSum.sub hDirect
  refine ⟨iS,?_⟩
  calc
    _ = ∫z,F (Q z) ∂(P ⊗ₘ K₁):=by
      have mF:AEStronglyMeasurable F ((P ⊗ₘ K₁).map Q):=by
        rw [hMap.map_eq]
        exact hF.aestronglyMeasurable
      rw [←hMap.map_eq]
      exact integral_map hMap.measurable.aemeasurable mF
    _ = ∫n,(∫z,F (Q (n,z)) ∂K₁ n) ∂P:=Measure.integral_compProd hF'
    _ = ∫n,direct n+signed n ∂P:=integral_congr_ae hEs
    _ = _:=integral_add hDirect iS
end
end ColdStartV13.VisitTerminalNativeOuterSignedFubini
#print axioms ColdStartV13.VisitTerminalNativeOuterSignedFubini.actual
