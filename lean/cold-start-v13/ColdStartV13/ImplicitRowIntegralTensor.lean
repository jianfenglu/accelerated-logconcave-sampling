import ColdStartV13.ImplicitRowIntegralTest
import ColdStartV13.ImplicitRowTestedSlots
import ColdStartV13.ImplicitRowLinearSplit
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Integral preservation of exact tensor split and tested budgets
-/

namespace ColdStartV13.ImplicitRowIntegralTensor

open Finset MeasureTheory Filter ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowLinearSplit ColdStartV13.ImplicitRowIntegralTest
open private ColdStartV13.ImplicitRowTensorSlots.toSplitFor
  ColdStartV13.ImplicitRowTensorSlots.splitBound_instanceEq from ColdStartV13.ImplicitRowTensorSlots
open private ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm from ColdStartV13.ImplicitRowTestedSlots

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {Ω S ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype S] [Fintype ι]

/-- The actual integral tensor, in finite Euclidean coordinates. -/
def integratedTensor (μ : Measure Ω) (A : Ω→ℝ) (T : Ω→Tensor S ι) : Tensor S ι :=
  fun z=>(∫ x,A x • (WithLp.toLp 2 (T x) : V (S→ι)) ∂μ) z

theorem integratedTensor_eval (A : Ω→ℝ) (T : Ω→Tensor S ι)
    (hi : ∀ z,Integrable (fun x=>A x*T x z) μ) (z : S→ι) :
    integratedTensor μ A T z=∫ x,A x*T x z ∂μ := by
  unfold integratedTensor
  rw [eval_integral_piLp]
  · rfl
  · exact fun u=>hi u

/-- The linear contraction on one physical slot, retaining the
precise Euclidean coordinates of all remaining slots. -/
def testCLM (s : S) (w : ι→ℝ) :
    V (S→ι) →L[ℝ] (V ({j : S // j≠s}→ι)) :=
  ((PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi (fun z=>∑ k,w k • PiLp.proj (𝕜:=ℝ) 2
      (fun _ : (S→ι)=>ℝ) (fun j=>if hj:j=s then k else z ⟨j,hj⟩)))

theorem testCLM_eval (s : S) (w : ι→ℝ) (t : V (S→ι)) (z : {j : S // j≠s}→ι) :
    testCLM s w t z=testAt (fun u=>t u) s w z := by
  change (∑ k,w k • PiLp.proj (𝕜:=ℝ) 2 (fun _ : (S→ι)=>ℝ)
    (fun j=>if hj:j=s then k else z ⟨j,hj⟩)) t = _
  simp only [_root_.sum_apply,smul_apply,smul_eq_mul,PiLp.proj_apply,testAt]

/-- Slot testing commutes exactly with Bochner integration, including
a signed row kernel. -/
theorem testAt_integratedTensor (A : Ω→ℝ) (T : Ω→Tensor S ι)
    (hi : ∀ z,Integrable (fun x=>A x*T x z) μ) (s : S) (w : ι→ℝ) :
    testAt (integratedTensor μ A T) s w =
      (fun z=> (∫ x,A x • testCLM s w (WithLp.toLp 2 (T x)) ∂μ) z) := by
  have hI : Integrable (fun x=>A x • (WithLp.toLp 2 (T x) : V (S→ι))) μ :=
    Integrable.of_eval_piLp (fun z=>hi z)
  funext z
  let L := testCLM s w
  have hE := L.integral_comp_comm hI
  simp only [map_smul] at hE
  change testAt (fun u=>(∫ x,A x • (WithLp.toLp 2 (T x) : V (S→ι)) ∂μ) u) s w z =
    (∫ x,A x • L (WithLp.toLp 2 (T x)) ∂μ) z
  rw [hE]
  exact (testCLM_eval ..).symm

/-- Weighted row test transfer for actual integrated coordinate
tensors. Neither the norm bound on the row integral nor commutation
of testing with it is assumed. -/
theorem integratedTensor_allTests (A : Ω→ℝ) (T : Ω→Tensor S ι)
    (hi : ∀ z,Integrable (fun x=>A x*T x z) μ)
    (Q : Ω→S→(ι→ℝ)→ℝ) (H : S→(ι→ℝ)→ℝ)
    {L c : ℝ} (hL : 0≤L) (hc : 0≤c) (hH : ∀ s w,0≤H s w)
    (hA : Integrable (fun x=>|A x|) μ) (hW : (∫ x,|A x| ∂μ)≤L)
    (hQ : ∀ s w,∀ᵐ x ∂μ,0≤Q x s w) (hQm : ∀ s w,AEMeasurable (fun x=>Q x s w) μ)
    (hAQ : ∀ s w,Integrable (fun x=>|A x| * Q x s w) μ)
    (hR : ∀ s w,(∫ x,|A x| * Q x s w ∂μ)≤L*H s w)
    (hT : ∀ s w,∀ᵐ x ∂μ,hsNorm (testAt (T x) s w)≤c*Real.sqrt (Q x s w)) :
    allTests (integratedTensor μ A T) (fun s w=>Real.sqrt (H s w)) (c*L) := by
  intro s w
  let L0 := testCLM s w
  let f := fun x=>L0 (WithLp.toLp 2 (T x))
  have hI : Integrable (fun x=>A x • (WithLp.toLp 2 (T x) : V (S→ι))) μ :=
    Integrable.of_eval_piLp (fun z=>hi z)
  have hF : Integrable (fun x=>A x•f x) μ := by
    have hh := L0.integrable_comp hI
    simpa only [Function.comp_apply,map_smul,f] using hh
  have hNorm (x : Ω) : ‖f x‖ = hsNorm (testAt (T x) s w) := by
    rw [← sqrt_energy_eq_norm,hsNorm,ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm]
    apply congrArg Real.sqrt
    apply congrArg energy
    funext z
    exact testCLM_eval s w (WithLp.toLp 2 (T x)) z
  have hb := integral_row_test_bound A (fun x=>Q x s w) f hL (hH s w) hc
    (hQ s w) (hQm s w) hA (hAQ s w) hF hW (hR s w)
    (by simpa only [hNorm] using hT s w)
  rw [testAt_integratedTensor A T hi s w,hsNorm,ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm,
    sqrt_energy_eq_norm]
  exact hb

/-- Bilinear read through the exact split matrix, as a continuous
linear map of its coefficient tensor. -/
def splitRead (p : S→Prop) (x : (Subtype p→ι)→ℝ) (y : ({j // ¬p j}→ι)→ℝ) :
    V (S→ι)→L[ℝ] ℝ :=
  ∑ u, ∑ v,(x u*y v) • PiLp.proj (𝕜:=ℝ) 2 (fun _ : S→ι=>ℝ)
    (fun j=>if hj:p j then u ⟨j,hj⟩ else v ⟨j,hj⟩)

theorem splitRead_eval (p : S→Prop) (x : (Subtype p→ι)→ℝ) (y : ({j // ¬p j}→ι)→ℝ)
    (t : V (S→ι)) :
    splitRead p x y t = ∑ u,x u*action (flatten (fun z=>t z) p) y u := by
  unfold splitRead action flatten
  simp only [_root_.sum_apply,smul_apply,smul_eq_mul,PiLp.proj_apply]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  exact sum_congr rfl (fun v _=>by ring)

/-- Every ordinary Hilbert split bound of the actual signed
integrated tensor follows from the same pointwise ordinary cap and
absolute row mass. -/
theorem integratedTensor_allSplits (A : Ω→ℝ) (T : Ω→Tensor S ι)
    (hi : ∀ z,Integrable (fun x=>A x*T x z) μ) {L c : ℝ} (hc : 0≤c)
    (hA : Integrable (fun x=>|A x|) μ) (hW : (∫ x,|A x| ∂μ)≤L)
    (hT : ∀ᵐ x ∂μ,allSplits (T x) c) :
    allSplits (integratedTensor μ A T) (c*L) := by
  classical
  intro p hp hn
  apply ColdStartV13.ImplicitRowTensorSlots.toSplitFor
  intro x y
  let P := splitRead p x y
  let t := fun (s : Ω)=> (WithLp.toLp 2 (T s) : V (S→ι))
  let u := fun s=>A s • t s
  let C := c*Real.sqrt (energy x)*Real.sqrt (energy y)
  have hC : 0≤C := by dsimp [C]; positivity
  have hI : Integrable u μ := Integrable.of_eval_piLp (fun z=>hi z)
  have hpIn : Integrable (fun s=>P (u s)) μ := P.integrable_comp hI
  have he : (∑ i,x i*action (flatten (integratedTensor μ A T) p) y i) = P (∫ s,u s ∂μ) := by
    symm
    dsimp [P]
    rw [splitRead_eval]
    rfl
  have he2 : P (∫ s,u s ∂μ) = ∫ s,P (u s) ∂μ := (P.integral_comp_comm hI).symm
  rw [he,he2]
  have hu : ∀ᵐ s ∂μ,|P (u s)|≤|A s| *C := by
    filter_upwards [hT] with s hs
    have hB : splitBound (flatten (T s) p) c :=
      (ColdStartV13.ImplicitRowTensorSlots.splitBound_instanceEq
        (Fintype.ofFinite _) inferInstance (Fintype.ofFinite _) inferInstance _ _).mp (hs p hp hn)
    have hB' : |P (t s)|≤C := by
      unfold P
      rw [splitRead_eval]
      exact hB x y
    change |P (A s • t s)|≤_
    rw [map_smul,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left hB' (abs_nonneg _)
  calc
    _ ≤ ∫ s,|P (u s)| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s=>P (u s))
    _ ≤ ∫ s,|A s| *C ∂μ := integral_mono_ae hpIn.abs (hA.mul_const C) hu
    _ = (∫ s,|A s| ∂μ)*C := integral_mul_const _ _
    _ ≤ L*C := mul_le_mul_of_nonneg_right hW hC
    _ = _ := by dsimp [C]; ring

end
end ColdStartV13.ImplicitRowIntegralTensor
