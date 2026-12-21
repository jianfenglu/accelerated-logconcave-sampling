import ColdStartV13.GainAxisKernelHessian
import ColdStartV13.ImplicitRowKernelBlocks
import ColdStartV13.ImplicitRowKernelAnisotropic
import ColdStartV13.ImplicitRowNormalizedBlocks

namespace ColdStartV13.GainAxisAnisotropicKernel
open Filter Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowFiniteRecurrence ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowFinitePrimitive
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowPathOrderTerms
open ColdStartV13.ImplicitRowKernelExact ColdStartV13.ImplicitRowKernelBlocks
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.ImplicitRowNormalizedBlocks ColdStartV13.ImplicitRowLinearSplit
open ColdStartV13.ImplicitRowAffinePush ColdStartV13.ImplicitRowAffineStars
open ColdStartV13.ImplicitRowKernelAnisotropic ColdStartV13.GainAxisIntegratedHessian

open scoped ContDiff Topology

noncomputable section

variable {B ι : Type} [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι]

omit [DecidableEq B] [DecidableEq ι] in
private theorem gram_read_contraction (η : B→ℝ) (hη : energy η≤1)
    (T : V ι→L[ℝ]V ι) (w : B×ι→ℝ) :
    gramEnergy T (fun k=>scalarRead η (WithLp.toLp 2 w) k)≤
      blockReference (gramEnergy T) w := by
  have h := pushed_block_budget (J:=PUnit.{1}) (fun _ _=> (1:ℝ)) (L:=1)
    (fun _=>η) (fun _=>hη) (fun _=>T) (gramEnergy T) (fun i v=>by simp) PUnit.unit w
  simpa using h

omit [DecidableEq B] [DecidableEq ι] in
private theorem continuous_scalar_test (η : ℝ→B→ℝ) (hη : ∀ b,Continuous (fun t=>η t b))
    (w : B×ι→ℝ) : Continuous (fun t=>scalarRead (η t) (WithLp.toLp 2 w)) := by
  let z : V (B×ι) := WithLp.toLp 2 w
  have he : (fun t=>scalarRead (η t) z)=fun t=>∑ b,η t b • projectBlock b z := by
    funext t
    simp only [scalarRead,_root_.sum_apply,smul_apply]
  rw [he]
  exact continuous_finsetSum _ fun b _=>(hη b).smul continuous_const

set_option maxHeartbeats 1800000 in
/-- Kernel of the exact scalar gain axis, but with the real integrated
spatial Hessian geometry in every input block. The primitive posterior
and its Gram form can be supplied without any measurable square-root
selection: continuity is assumed only for the quadratic itself. -/
theorem axis_anisotropic_lifted_kernel (out : B) (r s : ℝ)
    (P : C(UnitInterval,V ι)→L[ℝ]C(UnitInterval,V ι))
    (hP : ∀ v i,P v (projIcc (0:ℝ) 1 zero_le_one i)=∫ t,axisKernel r s i t • extend v t ∂pathMeasure)
    (Lft : C(UnitInterval,V (B×ι))→L[ℝ]C(UnitInterval,V (B×ι)))
    (hLft : ∀ v i,Lft v (projIcc (0:ℝ) 1 zero_le_one i)=∫ t,axisKernel r s i t • extend v t ∂pathMeasure)
    (f : ℝ→V ι→V ι) (Y d Q : V (B×ι)→C(UnitInterval,V ι))
    (hY : ContDiff ℝ ω Y) (hd : ContDiff ℝ ω d) (hQ : ContDiff ℝ ω Q)
    (hf : ∀ t,ContDiff ℝ ω (f t))
    (hEq : ∀ y,Y y-d y=P (Q y))
    (hFQ : ∀ y t,extend (Q y) t=f t (extend (Y y) t))
    (η : ℝ→B→ℝ) (z : ℝ→V ι) (hη : ∀ t,energy (η t)≤1)
    (hηc : ∀ k,Continuous (fun t=>η t k))
    (hAff : ∀ y t,extend (d y) t=affineRead (η t) (z t) y)
    (x : V (B×ι)) {a : ℝ} (ha : 0≤a) (hα : a*(r*s)^2≤1/8)
    (hFjet : ∀ k,Continuous (fun t=>jet (f t) (extend (Y x) t) k))
    (H : ℝ→(ι→ℝ)→ℝ) (hG : ∀ t,∃ T : V ι→L[ℝ]V ι,∀ w,gramEnergy T w=H t w)
    (hC : ∀ w : ℝ→V ι,Continuous w → Continuous (fun t=>H t (fun i=>w t i)))
    (hForce : ∀ j k,0<k →
      allSplits (coeffTensor (jet (f j) (extend (Y x) j) k)) (a*(2:ℝ)^k) ∧
      allTests (coeffTensor (jet (f j) (extend (Y x) j) k)) (fun _ w=>Real.sqrt (H j w)) (a*(2:ℝ)^k))
    {k : ℕ} (hk : 0<k) :
    (a*(r*s)^2)*(8:ℝ)^k ∈ budgetSet (rowTensor
      (fun y t=>includeBlock out (extend (Y y) t))
      (fun y t=>includeBlock out (extend (d y) t)) x k)
      (fun _ w=>Real.sqrt (blockReference (fun v=>∫ t,H t v ∂pathMeasure) w)) := by
  let K := axisKernel r s
  have hK (i : ℝ) : Integrable (K i) pathMeasure :=
    axisKernel_integrable_restrict r s i
  let Vmap : C(UnitInterval,V ι)→L[ℝ]C(UnitInterval,V (B×ι)) :=
    mapPath (includeBlock (ι:=ι) out)
  let Yn := Vmap ∘ Y
  let dn := Vmap ∘ d
  let Qn := Vmap ∘ Q
  let fn := fun t=>liftForce out (f t)
  have hYn : ContDiff ℝ ω Yn := Vmap.contDiff.comp hY
  have hdn : ContDiff ℝ ω dn := Vmap.contDiff.comp hd
  have hQn : ContDiff ℝ ω Qn := Vmap.contDiff.comp hQ
  have hfn (t : ℝ) : ContDiff ℝ ω (fn t) := liftForce_contDiff out (f t) (hf t)
  have hQe (y : V (B×ι)) (t : ℝ) : extendFamily Qn y t=fn t (extendFamily Yn y t) := by
    change includeBlock out (extend (Q y) t) =
      includeBlock out (f t (projectBlock out (includeBlock out (extend (Y y) t))))
    rw [project_includeBlock,hFQ]
  have hYeq (y : V (B×ι)) : Yn y-dn y=Lft (Qn y) := by
    ext1 t
    let i := (t:ℝ)
    have he : (projIcc (0:ℝ) 1 zero_le_one i : UnitInterval)=t := by simp [i]
    have hD := congrArg (fun v : C(UnitInterval,V ι)=>v t) (hEq y)
    change Y y t-d y t=P (Q y) t at hD
    have hPr := hP (Q y) i
    rw [he] at hPr
    have hLr := hLft (Qn y) i
    rw [he] at hLr
    change includeBlock out (Y y t)-includeBlock out (d y t) = Lft (Qn y) t
    rw [← map_sub,hD,hPr,hLr]
    have hI : Integrable (fun u=>K i u • extend (Q y) u) pathMeasure :=
      (hK i).smul_bdd ‖Q y‖ (extend (Q y)).continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall (extend_bound (Q y)))
    rw [← (includeBlock out).integral_comp_comm hI]
    simp only [map_smul,Qn,Vmap,Function.comp_apply,mapPath_extend,K]
  have hAff' (t : ℝ) : (fun y=>extendFamily dn y t)=includeBlock out ∘ affineRead (η t) (z t) := by
    funext y
    change includeBlock out (extend (d y) t)=_
    rw [hAff]
    rfl
  let D := fun t (w : B×ι→ℝ)=>H t (w ∘ blockEmbedding out)
  let H' := fun w : B×ι→ℝ=>blockReference (fun v=>∫ t,H t v ∂pathMeasure) w
  have hN (t : ℝ) (w : ι→ℝ) : 0≤H t w := by
    obtain ⟨T,hT⟩ := hG t
    rw [← hT]
    exact energy_nonneg _
  have h1 : Integrable (fun _ : ℝ=>(1:ℝ)) pathMeasure :=
    integrableOn_const (hs:=by simp [Real.volume_Icc])
  have hContinuous (w : ι→ℝ) : Continuous (fun t=>H t w) :=
    hC (fun _=>WithLp.toLp 2 w) continuous_const
  have hI (w : ι→ℝ) : Integrable (fun t=>H t w) pathMeasure := by
    simpa only [one_mul] using pathMeasure_mul_integrable (fun _=>1) (fun t=>H t w) h1 (hContinuous w)
  have hRef (w : B×ι→ℝ) : (∫ t,blockReference (H t) w ∂pathMeasure)=H' w := by
    change (∫ t,∑ i : B,H t (w ∘ blockEmbedding i) ∂pathMeasure)=
      ∑ i : B,∫ t,H t (w ∘ blockEmbedding i) ∂pathMeasure
    exact integral_finsetSum _ (fun i _=>hI (w ∘ blockEmbedding i))
  have hRefI (w : B×ι→ℝ) : Integrable (fun t=>blockReference (H t) w) pathMeasure :=
    integrable_finsetSum _ fun i _=>hI (w ∘ blockEmbedding i)
  have hRefN (w : B×ι→ℝ) : 0≤H' w := blockReference_nonneg _ (fun _=>integral_nonneg fun t=>hN t _) _
  have hPushEq {n : ℕ} (γ : Composition n) (b : Fin γ.length)
    (e : Fin (γ.blocks.get b) ≃ PUnit.{1}) (v : B×ι→ℝ) (t : ℝ) :
    D t (affinePush e (childCoeff γ.blocks (fun j=>dJet (extendFamily dn) x t (γ.blocks.get j)) b) v)=
      H t (fun i=>scalarRead (η t) (WithLp.toLp 2 v) i) := by
    unfold dJet D
    simp_rw [hAff' t]
    rw [affine_child_push_project]
  have hPushC (v : B×ι→ℝ) :
      Continuous (fun t=>H t (fun i=>scalarRead (η t) (WithLp.toLp 2 v) i)) :=
    hC _ (continuous_scalar_test η hηc v)
  have hPushI (v : B×ι→ℝ) :
      Integrable (fun t=>H t (fun i=>scalarRead (η t) (WithLp.toLp 2 v) i)) pathMeasure := by
    simpa only [one_mul] using pathMeasure_mul_integrable (fun _=>1) _ h1 (hPushC v)
  have hPushLe (t : ℝ) (v : B×ι→ℝ) :
      H t (fun i=>scalarRead (η t) (WithLp.toLp 2 v) i)≤blockReference (H t) v := by
    obtain ⟨T,hT⟩ := hG t
    have hh := gram_read_contraction (η t) (hη t) T v
    unfold blockReference at hh ⊢
    simpa only [hT] using hh
  have hRootLe (t : ℝ) (v : B×ι→ℝ) : D t v≤blockReference (H t) v := by
    change H t (fun i=>v (out,i))≤∑ b : B,H t (fun i=>v (b,i))
    exact Finset.single_le_sum (fun b _=>hN t (fun i=>v (b,i))) (Finset.mem_univ out)
  have hFn (j : ℝ) (n : ℕ) (hn : 0<n) :
      allSplits (coeffTensor (fJet fn (extendFamily Yn) x j n)) (a*(2:ℝ)^n) ∧
      allTests (coeffTensor (fJet fn (extendFamily Yn) x j n))
        (fun _ w=>Real.sqrt (D j w)) (a*(2:ℝ)^n) := by
    have he : projectBlock out (extendFamily Yn x j)=extend (Y x) j := project_includeBlock out _
    obtain ⟨hs,ht⟩ := hForce j n hn
    change allSplits (coeffTensor (jet (liftForce out (f j)) (extendFamily Yn x j) n)) _ ∧ _
    exact liftForce_controls out (f j) (hf j) (extendFamily Yn x j) n (by positivity)
      (fun _ w=>Real.sqrt (H j w)) (by rw [he]; exact hs) (by rw [he]; exact ht)
  apply actual_kernel_semidefinite_rows K hK Lft hLft fn Yn dn Qn hYn hdn hQn hfn hYeq hQe
    x ha (sq_nonneg _) hα
    (axisKernel_mass_restrict r s)
    (fun n=>liftForce_jet_continuous out f hf (extend (Y x)) n (hFjet n))
    D H' (fun t w=>hN _ _) hRefN hFn _ _ _ _ _ _ _ _ hk
  · intro t
    unfold dJet
    rw [hAff' t]
    exact lifted_affineRead_first_budget out (η t) (z t) (hη t) x
  · intro t n hn
    unfold dJet
    rw [hAff' t,lifted_affineRead_eq]
    exact affine_jet_higher_zero _ _ x n hn
  · intro w
    exact (hContinuous (w ∘ blockEmbedding out)).aemeasurable
  · intro i w
    exact (axisKernel_integrated_quadratic r s i (hI _) (hRefI w) (fun t=>hN t _) (fun t=>hRootLe t w)).1
  · intro i w
    simpa only [hRef] using
      (axisKernel_integrated_quadratic r s i (hI _) (hRefI w) (fun t=>hN t _) (fun t=>hRootLe t w)).2
  · intro n γ b e w
    simp_rw [hPushEq γ b e w]
    exact (hPushC w).aemeasurable
  · intro n γ b e i w
    simp_rw [hPushEq γ b e w]
    exact (axisKernel_integrated_quadratic r s i (hPushI w) (hRefI w) (fun t=>hN t _) (fun t=>hPushLe t w)).1
  · intro n γ b e i w
    simp_rw [hPushEq γ b e w]
    simpa only [hRef] using
      (axisKernel_integrated_quadratic r s i (hPushI w) (hRefI w) (fun t=>hN t _) (fun t=>hPushLe t w)).2

end
end ColdStartV13.GainAxisAnisotropicKernel

#print axioms ColdStartV13.GainAxisAnisotropicKernel.axis_anisotropic_lifted_kernel
