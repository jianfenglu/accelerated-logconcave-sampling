import ColdStartV13.ImplicitRowKernelEuclidean
import ColdStartV13.ImplicitRowNormalizedBlocks

/-!
# Actual continuum signed-kernel row with heterogeneous inputs

A row outputs only a spatial vector but its affine input reads
every physical block, including the center and Gaussian slots.
Only its output is padded; the real mixed input tensor is kept.
-/

namespace ColdStartV13.ImplicitRowKernelBlocks

open Finset Set MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowFiniteRecurrence ColdStartV13.ImplicitRowLeastBudget
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowPathOrderTerms
open ColdStartV13.ImplicitRowKernelExact ColdStartV13.ImplicitRowKernelEuclidean
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.ImplicitRowNormalizedBlocks ColdStartV13.ImplicitRowLinearSplit
open scoped ContDiff Topology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def mapPath (L : E→L[ℝ]F) : C(UnitInterval,E)→L[ℝ]C(UnitInterval,F) :=
  LinearMap.mkContinuous
    { toFun := fun p=>⟨fun t=>L (p t),L.continuous.comp p.continuous⟩
      map_add' := fun p q=>by ext1 t; exact L.map_add (p t) (q t)
      map_smul' := fun c p=>by ext1 t; exact L.map_smul c (p t) }
    ‖L‖ (fun p=>by
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro t
      exact (L.le_opNorm (p t)).trans
        (mul_le_mul_of_nonneg_left (p.norm_coe_le_norm t) (norm_nonneg _)))

theorem mapPath_eval (L : E→L[ℝ]F) (p : C(UnitInterval,E)) (t : UnitInterval) :
    mapPath L p t = L (p t) := rfl

theorem mapPath_extend (L : E→L[ℝ]F) (p : C(UnitInterval,E)) (t : ℝ) :
    extend (mapPath L p) t = L (extend p t) := rfl

universe u
variable {B ι : Type u} [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι]

omit [DecidableEq B] [DecidableEq ι] in
theorem block_test_energy_le (b : B) (w : B×ι→ℝ) :
    energy (w ∘ blockEmbedding b)≤energy w := by
  unfold energy
  rw [Fintype.sum_prod_type]
  exact single_le_sum (fun j _=>sum_nonneg (fun i _=>sq_nonneg (w (j,i)))) (mem_univ b)

/-- Exact force cap after arbitrary common spatial block
embedding, with unchanged Euclidean tested allowance. -/
theorem liftForce_euclidean_controls (b : B) (f : V ι→V ι) (hf : ContDiff ℝ ω f)
    (x : V (B×ι)) (n : ℕ) {c : ℝ} (hc : 0≤c)
    (hs : allSplits (coeffTensor (jet f (projectBlock b x) n)) c)
    (ht : allTests (coeffTensor (jet f (projectBlock b x) n))
      (fun _ w=>Real.sqrt (energy w)) c) :
    allSplits (coeffTensor (jet (liftForce b f) x n)) c ∧
      allTests (coeffTensor (jet (liftForce b f) x n))
        (fun _ w=>Real.sqrt (energy w)) c := by
  have h := liftForce_controls b f hf x n hc _ hs ht
  exact ⟨h.1,fun s w=>(h.2 s w).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (block_test_energy_le b w)) hc)⟩

omit [DecidableEq ι] in
/-- The actual lifted coefficient varies continuously whenever
the physical coefficient does; the inclusion/projection are
fixed bounded linear maps on the entire Fréchet tensor space. -/
theorem liftForce_jet_continuous {Ω : Type*} [TopologicalSpace Ω]
    (b : B) (f : Ω→V ι→V ι) (hf : ∀ t,ContDiff ℝ ω (f t))
    (v : Ω→V ι) (n : ℕ) (hC : Continuous (fun t=>jet (f t) (v t) n)) :
    Continuous (fun t=>jet (liftForce b (f t)) (includeBlock b (v t)) n) := by
  let P : (V ι [×n]→L[ℝ]V ι)→L[ℝ](V (B×ι) [×n]→L[ℝ]V ι) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin n=>projectBlock (ι:=ι) b)
  let L : (V (B×ι) [×n]→L[ℝ]V ι)→L[ℝ](V (B×ι) [×n]→L[ℝ]V (B×ι)) :=
    ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin n=>V (B×ι)) (V ι) (V (B×ι)) (includeBlock (ι:=ι) b)
  have he (t : Ω) : jet (liftForce b (f t)) (includeBlock b (v t)) n =
      L (P (jet (f t) (v t) n)) := by
    ext1 w
    unfold liftForce
    rw [jet_clm_both (I:=ι) (K:=ι) (M:=B×ι) (N:=B×ι) _ _ _ (hf t),project_includeBlock]
    rfl
  simp_rw [he]
  exact L.continuous.comp (P.continuous.comp hC)

set_option maxHeartbeats 1050000 in
/-- Continuum row lift from actual normalized spatial forces
and scalar-block affine inputs. The integrated kernel acts on
each spatial coordinate, and no input slot is lost. -/
theorem actual_kernel_normalized_block_rows (out : B) (K : ℝ→ℝ→ℝ)
    (hK : ∀ i,Integrable (K i) pathMeasure)
    (P : C(UnitInterval,V ι)→L[ℝ]C(UnitInterval,V ι))
    (hP : ∀ v i,P v (projIcc (0:ℝ) 1 zero_le_one i)=∫ t,K i t • extend v t ∂pathMeasure)
    (Lft : C(UnitInterval,V (B×ι))→L[ℝ]C(UnitInterval,V (B×ι)))
    (hLft : ∀ v i,Lft v (projIcc (0:ℝ) 1 zero_le_one i)=∫ t,K i t • extend v t ∂pathMeasure)
    (f : ℝ→V ι→V ι) (Y d Q : V (B×ι)→C(UnitInterval,V ι))
    (hY : ContDiff ℝ ω Y) (hd : ContDiff ℝ ω d) (hQ : ContDiff ℝ ω Q)
    (hf : ∀ t,ContDiff ℝ ω (f t))
    (hEq : ∀ y,Y y-d y=P (Q y))
    (hFQ : ∀ y t,extend (Q y) t=f t (extend (Y y) t))
    (η : ℝ→B→ℝ) (z : ℝ→V ι) (hη : ∀ t,energy (η t)≤1)
    (hAff : ∀ y t,extend (d y) t=affineRead (η t) (z t) y)
    (x : V (B×ι)) {a L : ℝ} (ha : 0≤a) (hL : 0≤L) (hα : a*L≤1/8)
    (hMass : ∀ i,(∫ t,|K i t| ∂pathMeasure)≤L)
    (hFjet : ∀ k,Continuous (fun t=>jet (f t) (extend (Y x) t) k))
    (hForce : ∀ j k,0<k →
      allSplits (coeffTensor (jet (f j) (extend (Y x) j) k)) (a*(2:ℝ)^k) ∧
      allTests (coeffTensor (jet (f j) (extend (Y x) j) k)) (fun _ w=>Real.sqrt (energy w)) (a*(2:ℝ)^k))
    {k : ℕ} (hk : 0<k) :
    (a*L)*(8:ℝ)^k ∈ budgetSet (rowTensor
      (fun y t=>includeBlock out (extend (Y y) t))
      (fun y t=>includeBlock out (extend (d y) t)) x k)
      (fun _ w=>Real.sqrt (energy w)) := by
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
    have he : (projIcc (0:ℝ) 1 zero_le_one i : UnitInterval)=t := by
      simp [i]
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
    simp only [map_smul,Qn,Vmap,Function.comp_apply,mapPath_extend]
  let D := fun t : ℝ=>(includeBlock out).comp (scalarRead (ι:=ι) (η t))
  let z' := fun t : ℝ=>includeBlock out (z t)
  have hD (t : ℝ) : ‖D t‖≤1 := lifted_scalarRead_norm_le out (η t) (hη t)
  have hA (y : V (B×ι)) (t : ℝ) : extendFamily dn y t=D t y+z' t := by
    change includeBlock out (extend (d y) t)=_
    rw [hAff]
    exact congrFun (lifted_affineRead_eq out (η t) (z t)) y
  have hFn (j : ℝ) (n : ℕ) (hn : 0<n) :
      allSplits (coeffTensor (jet (fn j) (extendFamily Yn x j) n)) (a*(2:ℝ)^n) ∧
      allTests (coeffTensor (jet (fn j) (extendFamily Yn x j) n))
        (fun _ w=>Real.sqrt (energy w)) (a*(2:ℝ)^n) := by
    have he : projectBlock out (extendFamily Yn x j)=extend (Y x) j :=
      project_includeBlock out _
    have hs := hForce j n hn
    apply liftForce_euclidean_controls out (f j) (hf j) _ n (by positivity)
    · rw [he]; exact hs.1
    · rw [he]; exact hs.2
  exact actual_kernel_euclidean_rows K hK Lft hLft fn Yn dn Qn hYn hdn hQn hfn hYeq hQe
    D z' hD hA x ha hL hα hMass
    (fun n=>liftForce_jet_continuous out f hf (extend (Y x)) n (hFjet n)) hFn hk

end
end ColdStartV13.ImplicitRowKernelBlocks
