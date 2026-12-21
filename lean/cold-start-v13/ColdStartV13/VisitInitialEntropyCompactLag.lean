import ColdStartV13.VisitInitialEntropyLagPrice
import ColdStartV13.VisitStackNativeInitialLagMark
import ColdStartV13.VisitImpulseCompactLagRead
import ColdStartV13.VisitImpulseKeepLaw
import ColdStartV13.VisitCoefficientInitialNativeLag

namespace ColdStartV13.VisitInitialEntropyCompactLag
open Set Finset MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitImpulseKeepLaw ColdStartV13.VisitImpulseCompactLagRead
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientInitialNativeLag ColdStartV13.VisitCoefficientInitialNativePrice
open ColdStartV13.VisitCoefficientInitialEndpoint ColdStartV13.VisitCoefficientInitialBareMotion
open ColdStartV13.VisitCoefficientInitialBareRows ColdStartV13.VisitCoefficientInitialPiolaLift
open ColdStartV13.VisitCoefficientInitialPiola ColdStartV13.VisitFreshPhysicalSplit
open ColdStartV13.VisitCoefficientMaterialAdjoint ColdStartV13.VisitCoefficientLieDivergence
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitTerminalCharts
open ColdStartV13.VisitInitialEntropyLagPrice
open ColdStartV13.VisitFreshOutputEnergy ColdStartV13.VisitInitialLagMarkedEnergy
open ColdStartV13.VisitFreshChartControls ColdStartV13.VisitFreshInitialLogPrices
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitRetainedArrayBayes
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {d k : ℕ}
local notation "X" => Space d
local notation "Z" => ArraySpace k d

def compactProduct (C : Data d) (t : ℝ) (μ : Measure X) (x : X) (β α : ℝ)
    (e : Fin k→ℝ) (j : Fin k) (θ : X→X≃ᵐX) (b : Z) : ℝ≥0∞ :=
  let z₀ := readBlock j b
  let zβ := z μ β (normalizedRead β e b)
  let ψ := fun w : X×X=>θ w.1 w.2
  let A := fun i : Fin d=>
    let v := split (basisDir (true,i))
    ((fderiv ℝ (logChart C t θ) (x,z₀)).comp (liftMap ψ (x,z₀))) v+
      α * inner ℝ zβ ((liftMap ψ (x,z₀) v).2-v.2)
  ENNReal.ofReal |∑ i : Fin d,A i*(mark C.frame t x z₀ .delta) i|

/-- The marked product depends only on the genuine root row and
the exact retained read, preserved by the physically supported keep.
No projection bound is imposed. -/
theorem factor (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X) (ζ : Reduction C.p C.H)
    (s : ℝ) {p : ℝ} (hp : 10≤p)
    (I : Fin k ↪ Fin (Total C.p C.H+1)) (j : Fin k)
    (hj : I j=(0:Fin (Total C.p C.H)).castSucc)
    (hI : ∀ a,a∉univ.map I→full (gain p) (retained C.p C.H ζ s) a=0)
    (θ : X→X≃ᵐX) (hθ : Matches C t θ) (y : ArraySpace (Total C.p C.H+1) d) :
    let β := gain p
    let e := full β (retained C.p C.H ζ s)
    let α := e ((0:Fin (Total C.p C.H)).castSucc)
    let L := fun i : Fin d=>residual μ β e (bareScore C t x (true,i)) (scoreN C t x (true,i)) y
    let D := fun i : Fin d=>residual μ β e (bareDelta C t x i) (fun _=>0) y
    ENNReal.ofReal |∑ i : Fin d,L i*D i|=
      compactProduct C t μ x β α (e ∘ I) j θ (keep I y) := by
  intro β e α L D
  let r := (0:Fin (Total C.p C.H)).castSucc
  let z₀ := readBlock r y
  have hread : normalizedRead β e y=normalizedRead β (e ∘ I) (keep I y) := by
    change β⁻¹ • (lift e).adjoint y=β⁻¹ • (lift (e ∘ I)).adjoint (keep I y)
    rw [VisitImpulseKeepLaw.read_keep I e hI,comp_apply]
  have hroot : readBlock j (keep I y)=z₀ := by
    ext i
    change (keep I y) (j,i)=y (r,i)
    rw [keep_apply,hj]
  let ψ := fun w : X×X=>θ w.1 w.2
  let v := fun i : Fin d=>split (basisDir (true,i))
  have hL (i : Fin d) : L i=
      ((fderiv ℝ (logChart C t θ) (x,z₀)).comp (liftMap ψ (x,z₀))) (v i)+
      α * inner ℝ (z μ β (normalizedRead β e y)) ((liftMap ψ (x,z₀) (v i)).2-(v i).2) := by
    have h := VisitStackNativeInitialLagMark.row C ht μ x ζ (s:=s) hp y (true,i) θ hθ
    dsimp only at h
    rw [show L i=residual μ β e (bareScore C t x (true,i)) (scoreN C t x (true,i)) y from rfl,h]
    change _+inner ℝ (lift e (z μ β (normalizedRead β e y)))
      (VisitCoefficientFreshRefresh.port r ((liftMap ψ (x,z₀) (v i)).2-(v i).2))=_
    simp only [pair_port,α,r,z₀,ψ,v]
  have hr : r=0 := Fin.ext rfl
  have hD (i : Fin d) : D i=(mark C.frame t x z₀ .delta) i := by
    simp [D,bareDelta,elem,zslot,z₀,hr,VisitCoefficientMaterialAdjoint.residual,rowAdjoint,ClockWeightedDivergence.divergence]
  simp only [compactProduct,hroot,hL,hD,hread,ψ,v]

theorem continuous_product (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X) {β : ℝ} (hβ : β^2<1) (α : ℝ)
    (e : Fin k→ℝ) (j : Fin k) (θ : X→X≃ᵐX) (hθ : Matches C t θ) :
    Continuous (compactProduct C t μ x β α e j θ) := by
  have hA : 90≤C.A := by have := C.hA;omega
  have hv : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  let ψ := fun y : X×X=>θ y.1 y.2
  obtain ⟨hψ,hc⟩ := initial_control hA C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode (2*t) hv θ hθ
  obtain ⟨θ',ht',_,_,hj,_⟩ := actual_initial_prices hA C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode (2*t) hv
  have he : θ'=θ := by
    funext a
    apply MeasurableEquiv.ext
    funext v
    exact (ht' a v).trans (hθ a v).symm
  subst θ'
  have hs : 2*t/2=t := by ring
  simp only [hs] at hj
  change ContDiff ℝ 2 (logChart C t θ) at hj
  let ins := fun b : Z=>(x,readBlock j b)
  have hI : Continuous ins := continuous_const.prodMk (readBlock j).continuous
  have hMap : Continuous (fun b=>liftMap ψ (ins b)) :=
    (liftMap_diff ψ (hψ.of_le (by norm_num)) (fun z=>(hc z).1.ne')).continuous.comp hI
  have hJ : Continuous (fun b=>fderiv ℝ (logChart C t θ) (ins b)) :=
    (hj.continuous_fderiv (by norm_num)).comp hI
  have hz : Continuous (fun b=>z μ β (normalizedRead β e b)) :=
    (z_C1 μ hβ).continuous.comp (normalizedRead β e).continuous
  have hδ : Continuous (fun b=>mark C.frame t x (readBlock j b) .delta) :=
    (VisitCoefficientInitialBareMotion.reg C ht x .delta 1).continuous.comp (readBlock j).continuous
  unfold compactProduct
  apply ENNReal.continuous_ofReal.comp
  apply Continuous.abs
  apply continuous_finsetSum
  intro i _
  let a := split (basisDir (true,i))
  have hL : Continuous (fun b=>(liftMap ψ (ins b)) a) := hMap.clm_apply continuous_const
  have hm : Continuous (fun b=>((liftMap ψ (ins b)) a).2-a.2) := hL.snd.sub continuous_const
  exact ((hJ.clm_apply hL).add ((hz.inner hm).const_mul α)).mul
    (((EuclideanSpace.proj i : X→L[ℝ]ℝ).continuous).comp hδ)

theorem test (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (x : X) (ζ : Reduction C.p C.H)
    (s : ℝ) {p : ℝ} (hp : 10≤p)
    (I : Fin k ↪ Fin (Total C.p C.H+1)) (j : Fin k)
    (hj : I j=(0:Fin (Total C.p C.H)).castSucc)
    (hI : ∀ a,a∉univ.map I→full (gain p) (retained C.p C.H ζ s) a=0)
    (θ : X→X≃ᵐX) (hθ : Matches C t θ) :
    let μ := Λ.condKernel x
    let β := gain p
    let e := full β (retained C.p C.H ζ s)
    let α := e ((0:Fin (Total C.p C.H)).castSucc)
    let ρ := (sourceRetainedJoint μ (VisitCoefficientSourceBochner.axis β e) β).fst
    let T := compactProduct C t μ x β α (e ∘ I) j θ
    absProduct C t Λ ζ s x p=∫⁻ b,T b ∂ρ.map (keep I) := by
  intro μ β e α ρ T
  have hT : Continuous T := continuous_product C ht μ x (VisitCoefficientActiveBudget.physical_gain hp).2.2 α (e ∘ I) j θ hθ
  rw [lintegral_map hT.measurable (keep I).continuous.measurable]
  apply lintegral_congr
  intro y
  exact factor C ht μ x ζ s hp I j hj hI θ hθ y

#print axioms factor
#print axioms continuous_product
#print axioms test
end
end ColdStartV13.VisitInitialEntropyCompactLag
