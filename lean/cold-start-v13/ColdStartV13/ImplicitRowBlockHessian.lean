import ColdStartV13.ImplicitRowBlockLift
import ColdStartV13.ImplicitRowLinearSplit
import ColdStartV13.ImplicitRowAffinePush

/-!
# Scalar block reads preserve the actual tested row Hessian budget

The local force quadratics are represented by their ordinary Gram
operators. Every normalized affine block read has coefficient vector
with Euclidean norm at most one. Its squared test is bounded by the
sum of the local spatial Hessian energies on the input blocks; summing
the actual row weights then uses precisely the source comparison.
-/

namespace ColdStartV13.ImplicitRowBlockHessian

open Finset ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowLinearSplit
open ColdStartV13.ImplicitRowAffinePush
open ColdStartV13.ImplicitRowAffineStars ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowContractions
open scoped ContDiff

noncomputable section
universe u

variable {B ι : Type u} {J M : Type*}
    [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι] [Fintype J] [Fintype M]

/-- Actual scalar block read, as a linear map of the original input. -/
def scalarRead (a : B→ℝ) : V (B×ι)→L[ℝ] V ι :=
  ∑ q,a q • projectBlock q

omit [DecidableEq B] [DecidableEq ι] in
@[simp] theorem scalarRead_apply (a : B→ℝ) (w : V (B×ι)) (i : ι) :
    scalarRead a w i = ∑ q,a q*w (q,i) := by
  let π := PiLp.proj (𝕜:=ℝ) 2 (fun _ : ι=>ℝ) i
  change π ((∑ q,a q • projectBlock q) w) = _
  simp only [_root_.sum_apply,map_sum,smul_apply,map_smul,PiLp.proj_apply,
    smul_eq_mul,projectBlock_apply,π]

/-- The spatial Hessian quadratic, from its Gram factor. -/
def gramEnergy (U : V ι→L[ℝ] V M) (w : ι→ℝ) : ℝ :=
  energy (fun k=>U (WithLp.toLp 2 w) k)

/-- Input reference quadratic is the sum over disjoint spatial blocks. -/
def blockReference (H : (ι→ℝ)→ℝ) (w : B×ι→ℝ) : ℝ :=
  ∑ q,H (fun i=>w (q,i))

omit [DecidableEq B] [Fintype ι] [DecidableEq ι] in
theorem blockReference_nonneg (H : (ι→ℝ)→ℝ) (hH : ∀ w,0≤H w) (w : B×ι→ℝ) :
    0≤blockReference H w := sum_nonneg fun _ _=>hH _

omit [DecidableEq B] [DecidableEq ι] in
/-- A root/output test uses the selected input block's local
quadratic. The full block reference dominates it. -/
theorem root_block_budget (b : B) (A : J→J→ℝ) {L : ℝ} (hL : 0≤L)
    (U : J→V ι→L[ℝ] V M) (H : (ι→ℝ)→ℝ) (hH : ∀ w,0≤H w)
    (hRow : ∀ i w, ∑ j, |A i j| * gramEnergy (U j) w ≤ L*H w) (i : J) (w : B×ι→ℝ) :
    ∑ j, |A i j| * gramEnergy (U j) (w∘blockEmbedding b) ≤ L*blockReference H w := by
  have hD : H (w∘blockEmbedding b)≤blockReference H w :=
    single_le_sum (fun q _=>hH (fun i=>w (q,i))) (mem_univ b)
  exact (hRow i _).trans (mul_le_mul_of_nonneg_left hD hL)

omit [DecidableEq B] [DecidableEq ι] in
/-- Exact weighted squared Hessian estimate for the actual affine
read Dd_j/b, allowing a different coefficient vector on every row. -/
theorem pushed_block_budget (A : J→J→ℝ) {L : ℝ}
    (a : J→B→ℝ) (ha : ∀ j,energy (a j)≤1)
    (U : J→V ι→L[ℝ] V M) (H : (ι→ℝ)→ℝ)
    (hRow : ∀ i w, ∑ j, |A i j| * gramEnergy (U j) w ≤ L*H w) (i : J) (w : B×ι→ℝ) :
    ∑ j, |A i j| * gramEnergy (U j) (fun k=>scalarRead (a j) (WithLp.toLp 2 w) k) ≤
      L*blockReference H w := by
  let T := fun (j : J) (q : B×M) => U j (projectBlock q.1 (WithLp.toLp 2 w)) q.2
  have he (j : J) : gramEnergy (U j) (fun k=>scalarRead (a j) (WithLp.toLp 2 w) k) =
      energy (fun k=>∑ q,a j q*T j (q,k)) := by
    let Z : V (B×ι) := WithLp.toLp 2 w
    have h1 : WithLp.toLp 2 (fun k=>scalarRead (a j) Z k) = scalarRead (a j) Z := rfl
    unfold gramEnergy
    rw [h1]
    apply congrArg energy
    funext k
    let π := PiLp.proj (𝕜:=ℝ) 2 (fun _ : M=>ℝ) k
    change π (U j ((∑ q,a j q • projectBlock q) Z)) = _
    simp only [_root_.sum_apply,smul_apply,map_sum,map_smul,PiLp.proj_apply,
      smul_eq_mul,π,T,Z]
  have hT (j : J) : energy (T j) = ∑ q,gramEnergy (U j) (fun k=>w (q,k)) := by
    simp only [energy,T,Fintype.sum_prod_type,gramEnergy]
    rfl
  have hs : (∑ j, |A i j| * energy (T j))≤L*blockReference H w := by
    simp only [hT,blockReference]
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_le_sum (fun q _=>hRow i _)
  simp_rw [he]
  exact affine_block_squared_row a T (fun _=>abs_nonneg _) ha hs

omit [DecidableEq ι] in
/-- Zero inclusion is isometric at the spatial Euclidean norm. -/
theorem includeBlock_norm (b : B) (x : V ι) : ‖includeBlock b x‖=‖x‖ := by
  rw [← sqrt_energy_eq_norm,← sqrt_energy_eq_norm]
  congr 1
  unfold energy
  rw [Fintype.sum_prod_type,sum_eq_single b]
  · simp
  · intro q _ hq
    simp only [includeBlock_apply,hq,ite_false,zero_pow (by norm_num : 2≠0),sum_const_zero]
  · simp

omit [DecidableEq ι] in
/-- The normalized scalar read and subsequent block embedding has
operator norm at most one, with no dimension factor. -/
theorem lifted_scalarRead_norm_le (b : B) (a : B→ℝ) (ha : energy a≤1) :
    ‖(includeBlock (ι:=ι) b).comp (scalarRead (ι:=ι) a)‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  rw [ContinuousLinearMap.comp_apply,includeBlock_norm,one_mul,← sqrt_energy_eq_norm,← sqrt_energy_eq_norm]
  exact Real.sqrt_le_sqrt (by simpa only [scalarRead_apply] using
    scalar_block_gram_contraction (J:=B) (K:=ι) ha (fun i=>w i))

/-- Physical normalized affine row with arbitrary spatial offset. -/
def affineRead (a : B→ℝ) (z : V ι) (w : V (B×ι)) : V ι :=
  scalarRead a w+z

/-- The exact test pushed by an actual lifted affine jet, restricted
back to its spatial output block, is the original physical scalar
block read applied to that test vector. -/
theorem affine_child_push_project (b : B) (a : B→ℝ) (z : V ι) (w x : V (B×ι))
    (l : List ℕ) (p : Fin l.length) (e : Fin (l.get p)≃PUnit.{1}) :
    (affinePush e (childCoeff l
      (fun j=>jet (includeBlock b ∘ affineRead a z) x (l.get j)) p)
      (fun k=>w k))∘blockEmbedding b = fun i=>scalarRead a w i := by
  have hA : (includeBlock b ∘ affineRead a z) =
      fun v=>(includeBlock b).comp (scalarRead a) v+includeBlock b z := by
    funext v
    simp [affineRead]
  unfold childCoeff
  rw [hA,affinePush_actual_jet]
  funext i
  simp

/-- The actual pushed-squared-Hessian comparison required by the
finite ambient-row theorem follows from the primitive spatial row
comparison and the normalized scalar coefficient bound. -/
theorem actual_affine_child_budget (b : B) (A : J→J→ℝ)
    (a : J→B→ℝ) (ha : ∀ j,energy (a j)≤1)
    (z : J→V ι) (x : V (B×ι))
    (U : J→V ι→L[ℝ] V M) (H : (ι→ℝ)→ℝ) {L : ℝ}
    (hRow : ∀ i w, ∑ j, |A i j| * gramEnergy (U j) w ≤ L*H w)
    (l : List ℕ) (p : Fin l.length) (e : Fin (l.get p)≃PUnit.{1}) (i : J) (w : B×ι→ℝ) :
    ∑ j, |A i j| * gramEnergy (U j)
      ((affinePush e (childCoeff l
        (fun k=>jet (includeBlock b ∘ affineRead (a j) (z j)) x (l.get k)) p) w)∘blockEmbedding b)
    ≤ L*blockReference H w := by
  exact (show (∑ j, |A i j| * gramEnergy (U j)
      ((affinePush e (childCoeff l
        (fun k=>jet (includeBlock b ∘ affineRead (a j) (z j)) x (l.get k)) p) w)∘blockEmbedding b))
      = ∑ j, |A i j| * gramEnergy (U j) (fun k=>scalarRead (a j) (WithLp.toLp 2 w) k) from by
        apply sum_congr rfl
        intro j _
        rw [← affine_child_push_project b (a j) (z j) (WithLp.toLp 2 w) x l p e]).trans_le (pushed_block_budget A a ha U H hRow i w)

end
end ColdStartV13.ImplicitRowBlockHessian
