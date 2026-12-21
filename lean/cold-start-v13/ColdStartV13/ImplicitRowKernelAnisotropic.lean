import ColdStartV13.ImplicitRowKernelExact
import ColdStartV13.ImplicitRowIntegralAnisotropic
import ColdStartV13.ImplicitRowPhysicalBlocks

/-! The anisotropic source recurrence for an actually represented
continuum row. The Bochner jet is derived from the analytic path, not
assumed as a termwise differentiation premise. -/
namespace ColdStartV13.ImplicitRowKernelAnisotropic

open Filter Set MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowFiniteRecurrence ColdStartV13.ImplicitRowFinitePrimitive
open ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowVolterra
open ColdStartV13.ImplicitRowPathOrderTerms ColdStartV13.ImplicitRowPathExact
open ColdStartV13.ImplicitRowKernelExact ColdStartV13.ImplicitRowIntegralAnisotropic
open ColdStartV13.ImplicitRowIntegralTensor ColdStartV13.ImplicitRowAffineStars
open scoped ContDiff Topology

noncomputable section
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem budget_ridge_limit {J S : Type*} [Fintype S]
    (T : J→Tensor S ι) (H : (ι→ℝ)→ℝ) (c : ℝ)
    (hr : ∀ t : ℝ, 0<t → c ∈ budgetSet T (fun _ w=>Real.sqrt (H w+t^2*energy w))) :
    c ∈ budgetSet T (fun _ w=>Real.sqrt (H w)) := by
  have h₁ := hr 1 one_pos
  refine ⟨h₁.1, fun j => ⟨(h₁.2 j).1,?_⟩⟩
  intro u w
  have hContinuous : Continuous (fun t : ℝ => c*Real.sqrt (H w+t^2*energy w)) := by fun_prop
  have hlim : Tendsto (fun t : ℝ => c*Real.sqrt (H w+t^2*energy w))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (c*Real.sqrt (H w))) := by
    have h := (hContinuous.continuousAt (x:=0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    change Tendsto _ (nhdsWithin 0 (Ioi 0)) (𝓝 (c*Real.sqrt (H w+0^2*energy w))) at h
    simpa using h
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hr t (show 0<t from ht)).2 j |>.2 u w

set_option maxHeartbeats 850000 in
theorem actual_kernel_anisotropic_rows (K : ℝ→ℝ→ℝ) (hK : ∀ i,Integrable (K i) pathMeasure)
    (B : C(UnitInterval,V ι)→L[ℝ]C(UnitInterval,V ι))
    (hB : ∀ v i,B v (projIcc (0:ℝ) 1 zero_le_one i)=∫ t,K i t • extend v t ∂pathMeasure)
    (f : ℝ→V ι→V ι) (Y d Q : V ι→C(UnitInterval,V ι))
    (hY : ContDiff ℝ ω Y) (hd : ContDiff ℝ ω d) (hQ : ContDiff ℝ ω Q)
    (hf : ∀ t,ContDiff ℝ ω (f t))
    (hEq : ∀ y,Y y-d y=B (Q y))
    (hFQ : ∀ y t,extendFamily Q y t=f t (extendFamily Y y t))
    (x : V ι) {a L : ℝ} (ha : 0≤a) (hL : 0≤L) (hα : a*L≤1/8)
    (hMass : ∀ i,(∫ t,|K i t| ∂pathMeasure)≤L)
    (hFjet : ∀ k,Continuous (fun t=>jet (f t) (extendFamily Y x t) k))
    (G : ℝ→(ι→ℝ)→ℝ) (H : (ι→ℝ)→ℝ)
    (hGn : ∀ j w,0≤G j w) (hH : ∀ w,0≤H w)
    {m : ℝ} (hm : 0<m) (hCoerc : ∀ w,m*Real.sqrt (energy w) ≤ Real.sqrt (H w))
    (hForce : ∀ j k,0<k →
      allSplits (coeffTensor (fJet f (extendFamily Y) x j k)) (a*(2:ℝ)^k) ∧
      allTests (coeffTensor (fJet f (extendFamily Y) x j k))
        (fun _ w=>Real.sqrt (G j w)) (a*(2:ℝ)^k))
    (hAffine : ∀ j,allSplits (coeffTensor (dJet (extendFamily d) x j 1)) 1)
    (hdZero : ∀ j k,1<k → dJet (extendFamily d) x j k=0)
    (hGm : ∀ w,AEMeasurable (fun j=>G j w) pathMeasure)
    (hGI : ∀ i w,Integrable (fun j=>|K i j| * G j w) pathMeasure)
    (hRoot : ∀ i w,(∫ j,|K i j| * G j w ∂pathMeasure)≤L*H w)
    (hPm : ∀ {k : ℕ} (γ : Composition k) (s : Fin γ.length)
      (e : Fin (γ.blocks.get s) ≃ PUnit.{1}) (w : ι→ℝ),
      AEMeasurable (fun j=>G j (affinePush e
        (childCoeff γ.blocks (fun p=>dJet (extendFamily d) x j (γ.blocks.get p)) s) w)) pathMeasure)
    (hPI : ∀ {k : ℕ} (γ : Composition k) (s : Fin γ.length)
      (e : Fin (γ.blocks.get s) ≃ PUnit.{1}) (i : ℝ) (w : ι→ℝ),
      Integrable (fun j=>|K i j| * G j (affinePush e
        (childCoeff γ.blocks (fun p=>dJet (extendFamily d) x j (γ.blocks.get p)) s) w)) pathMeasure)
    (hPushed : ∀ {k : ℕ} (γ : Composition k) (s : Fin γ.length)
      (e : Fin (γ.blocks.get s) ≃ PUnit.{1}) (i : ℝ) (w : ι→ℝ),
      (∫ j,|K i j| * G j (affinePush e
        (childCoeff γ.blocks (fun p=>dJet (extendFamily d) x j (γ.blocks.get p)) s) w) ∂pathMeasure)≤L*H w)
    {k : ℕ} (hk : 0<k) :
    (a*L)*(8:ℝ)^k ∈ budgetSet (rowTensor (extendFamily Y) (extendFamily d) x k)
      (fun _ w=>Real.sqrt (H w)) := by
  exact actual_integral_anisotropic_rows (μ:=pathMeasure) K f (extendFamily Y) (extendFamily d)
    (extendFamily_contDiff Y hY) (extendFamily_contDiff d hd) x ha hL hα
    (fun i=>(hK i).abs) hMass G H hGn hH hm hCoerc hForce hAffine hdZero hGm hGI hRoot
    hPm hPI hPushed (pathRow_uniform_hs Y d hY hd x)
    (fun i _ γ w => pathMeasure_mul_integrable _ _ (hK i)
      (orderedTensor_extend_continuous f Y hY x hFjet γ w))
    (fun i n => actual_kernel_ordered_row K hK B hB f Y d Q hY hQ hf hFQ hEq x hFjet n i) hk


set_option maxHeartbeats 850000 in
theorem actual_kernel_semidefinite_rows (K : ℝ→ℝ→ℝ) (hK : ∀ i,Integrable (K i) pathMeasure)
    (B : C(UnitInterval,V ι)→L[ℝ]C(UnitInterval,V ι))
    (hB : ∀ v i,B v (projIcc (0:ℝ) 1 zero_le_one i)=∫ t,K i t • extend v t ∂pathMeasure)
    (f : ℝ→V ι→V ι) (Y d Q : V ι→C(UnitInterval,V ι))
    (hY : ContDiff ℝ ω Y) (hd : ContDiff ℝ ω d) (hQ : ContDiff ℝ ω Q)
    (hf : ∀ t,ContDiff ℝ ω (f t))
    (hEq : ∀ y,Y y-d y=B (Q y))
    (hFQ : ∀ y t,extendFamily Q y t=f t (extendFamily Y y t))
    (x : V ι) {a L : ℝ} (ha : 0≤a) (hL : 0≤L) (hα : a*L≤1/8)
    (hMass : ∀ i,(∫ t,|K i t| ∂pathMeasure)≤L)
    (hFjet : ∀ k,Continuous (fun t=>jet (f t) (extendFamily Y x t) k))
    (G : ℝ→(ι→ℝ)→ℝ) (H : (ι→ℝ)→ℝ)
    (hGn : ∀ j w,0≤G j w) (hH : ∀ w,0≤H w)
    (hForce : ∀ j k,0<k →
      allSplits (coeffTensor (fJet f (extendFamily Y) x j k)) (a*(2:ℝ)^k) ∧
      allTests (coeffTensor (fJet f (extendFamily Y) x j k))
        (fun _ w=>Real.sqrt (G j w)) (a*(2:ℝ)^k))
    (hAffine : ∀ j,allSplits (coeffTensor (dJet (extendFamily d) x j 1)) 1)
    (hdZero : ∀ j k,1<k → dJet (extendFamily d) x j k=0)
    (hGm : ∀ w,AEMeasurable (fun j=>G j w) pathMeasure)
    (hGI : ∀ i w,Integrable (fun j=>|K i j| * G j w) pathMeasure)
    (hRoot : ∀ i w,(∫ j,|K i j| * G j w ∂pathMeasure)≤L*H w)
    (hPm : ∀ {k : ℕ} (γ : Composition k) (s : Fin γ.length)
      (e : Fin (γ.blocks.get s) ≃ PUnit.{1}) (w : ι→ℝ),
      AEMeasurable (fun j=>G j (affinePush e
        (childCoeff γ.blocks (fun p=>dJet (extendFamily d) x j (γ.blocks.get p)) s) w)) pathMeasure)
    (hPI : ∀ {k : ℕ} (γ : Composition k) (s : Fin γ.length)
      (e : Fin (γ.blocks.get s) ≃ PUnit.{1}) (i : ℝ) (w : ι→ℝ),
      Integrable (fun j=>|K i j| * G j (affinePush e
        (childCoeff γ.blocks (fun p=>dJet (extendFamily d) x j (γ.blocks.get p)) s) w)) pathMeasure)
    (hPushed : ∀ {k : ℕ} (γ : Composition k) (s : Fin γ.length)
      (e : Fin (γ.blocks.get s) ≃ PUnit.{1}) (i : ℝ) (w : ι→ℝ),
      (∫ j,|K i j| * G j (affinePush e
        (childCoeff γ.blocks (fun p=>dJet (extendFamily d) x j (γ.blocks.get p)) s) w) ∂pathMeasure)≤L*H w)
    {k : ℕ} (hk : 0<k) :
    (a*L)*(8:ℝ)^k ∈ budgetSet (rowTensor (extendFamily Y) (extendFamily d) x k)
      (fun _ w=>Real.sqrt (H w)) := by
  apply budget_ridge_limit
  intro t ht
  let Ht := fun w => H w+t^2*energy w
  have hr (w : ι→ℝ) : H w≤Ht w := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (energy_nonneg _))
  have hC (w : ι→ℝ) : t*Real.sqrt (energy w)≤Real.sqrt (Ht w) := by
    have he : Real.sqrt (t^2*energy w)=t*Real.sqrt (energy w) := by
      rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht.le]
    rw [← he]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (hH w))
  exact actual_kernel_anisotropic_rows K hK B hB f Y d Q hY hd hQ hf hEq hFQ x ha hL hα
    hMass hFjet G Ht hGn (fun w => (hH w).trans (hr w)) ht hC hForce hAffine hdZero hGm hGI
    (fun i w => (hRoot i w).trans (mul_le_mul_of_nonneg_left (hr w) hL)) hPm hPI
    (fun γ s e i w => (hPushed γ s e i w).trans (mul_le_mul_of_nonneg_left (hr w) hL)) hk


open ColdStartV13.ImplicitRowPhysicalBlocks ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.ImplicitRowTensorPadding ColdStartV13.ImplicitRowBlockLift

set_option maxHeartbeats 250000 in
theorem actual_finite_semidefinite_physical_rows
    {B : Type u} {J M : Type*} [Fintype B] [DecidableEq B] [Fintype J] [Fintype M]
    (out : B) (A : J→J→ℝ) (f : J→V ι→V ι) (Y : V (B×ι)→J→V ι)
    (η : J→B→ℝ) (z : J→V ι) (hY : ContDiff ℝ ω Y) (hf : ∀ j,ContDiff ℝ ω (f j))
    (heq : ∀ x i,Y x i-affineRead (η i) (z i) x=∑ j,A i j • f j (Y x j))
    (x : V (B×ι)) {a L h b : ℝ} (ha : 0≤a) (hL : 0≤L) (hsmall : a*L≤1/8)
    (hh : 0<h) (hb : 0<b) (r : J→ℝ) (hradii : ∀ j,h≤r j)
    (hrow : ∀ i,∑ j,|A i j|≤L) (hη : ∀ j,energy (η j)≤b^2)
    (U : J→V ι→L[ℝ] V M) (H : (ι→ℝ)→ℝ) (hH : ∀ w,0≤H w)
    (hGram : ∀ i w,∑ j, |A i j| * gramEnergy (U j) w ≤ L*H w)
    (hForce : ∀ j n,0<n →
      allSplits (coeffTensor (jet (f j) (Y x j) n)) (a*(2:ℝ)^n*r j/(r j)^n) ∧
      allTests (coeffTensor (jet (f j) (Y x j) n)) (fun _ w=>Real.sqrt (gramEnergy (U j) w))
        (a*(2:ℝ)^n*r j/(r j)^n))
    {n : ℕ} (hn : 0<n) :
    (a*L)*(8*b)^n*h/h^n ∈ budgetSet
      (fun i=>padTensor (rowEmbedding out n)
        (mixedCoeff (jet (fun w=>Y w i-affineRead (η i) (z i) w) x n)))
      (fun _ w=>Real.sqrt (blockReference H w)) := by
  apply budget_ridge_limit
  intro t ht
  let Ht := fun w => H w+t^2*energy w
  have hr (w : ι→ℝ) : H w≤Ht w := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (energy_nonneg _))
  have he (w : B×ι→ℝ) : blockReference Ht w=blockReference H w+t^2*energy w := by
    simp only [blockReference,Ht, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    congr 1
    simp only [energy,Fintype.sum_prod_type]
  have hC (w : B×ι→ℝ) : t*Real.sqrt (energy w)≤Real.sqrt (blockReference Ht w) := by
    have hright : Real.sqrt (t^2*energy w)=t*Real.sqrt (energy w) := by
      rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht.le]
    rw [he, ← hright]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (blockReference_nonneg H hH w))
  have hD := finite_physical_block_rows out A f Y η z hY hf heq x ha hL hsmall hh hb r hradii
    hrow hη U Ht (fun w => (hH w).trans (hr w))
    (fun i w => (hGram i w).trans (mul_le_mul_of_nonneg_left (hr w) hL))
    ht hC hForce hn
  simpa only [he] using hD

end
end ColdStartV13.ImplicitRowKernelAnisotropic

#print axioms ColdStartV13.ImplicitRowKernelAnisotropic.actual_kernel_anisotropic_rows

#print axioms ColdStartV13.ImplicitRowKernelAnisotropic.actual_kernel_semidefinite_rows

#print axioms ColdStartV13.ImplicitRowKernelAnisotropic.actual_finite_semidefinite_physical_rows
