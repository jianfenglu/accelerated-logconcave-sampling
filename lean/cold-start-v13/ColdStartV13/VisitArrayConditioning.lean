import ColdStartV13.VisitRankOneGaussian
import ColdStartV13.VisitGaussianDirection
import ColdStartV13.VisitGaussianSupply
import ColdStartV13.VisitProjectionCache

/-!
# Conditioning law of the executed physical array

The generic Gaussian splitting is instantiated by the actual finite
coefficient array and its transpose. The pointwise identification with
the list implementation ensures that the same law generates the
labeled root/cache data used by the charged driver.
-/

namespace ColdStartV13.VisitArrayConditioning

open VisitArithmetic VisitVectorArithmetic VisitController VisitGrid VisitProjectionCache
open VisitProjectionWeights VisitOuterArithmetic VisitGaussianDirection VisitGaussianSupply
open VisitRankOneGaussian MeasureTheory ProbabilityTheory Finset WithLp
open scoped RealInnerProductSpace

noncomputable section

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev ArraySpace (m d : ℕ) := EuclideanSpace ℝ (Fin m × Fin d)

def liftLinear {m d : ℕ} (e : Fin m → ℝ) : Space d →ₗ[ℝ] ArraySpace m d where
  toFun p := toLp 2 (fun jd : Fin m × Fin d => e jd.1*p jd.2)
  map_add' x y := by
    ext i
    change e i.1 * (x i.2+y i.2) = e i.1*x i.2+e i.1*y i.2
    ring
  map_smul' c x := by
    ext i
    change e i.1 * (c*x i.2) = c*(e i.1*x i.2)
    ring

def lift {m d : ℕ} (e : Fin m → ℝ) : Space d →L[ℝ] ArraySpace m d :=
  (liftLinear e).toContinuousLinearMap

theorem lift_apply {m d : ℕ} (e : Fin m → ℝ) (p : Space d) (j : Fin m × Fin d) :
    lift e p j = e j.1*p j.2 := rfl

theorem adjoint_apply_coord {m d : ℕ} (e : Fin m → ℝ) (z : ArraySpace m d) (i : Fin d) :
    (lift e).adjoint z i = ∑ j, e j*z (j,i) := by
  have h := (lift e).adjoint_inner_right (EuclideanSpace.single i 1) z
  rw [EuclideanSpace.inner_single_left] at h
  simp only [map_one, one_mul] at h
  rw [h, PiLp.inner_apply, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  have hs (i' : Fin d) : (EuclideanSpace.single i (1:ℝ)) i' = if i'=i then 1 else 0 :=
    PiLp.single_apply 2 ℝ i 1 i'
  simp only [lift_apply, hs, RCLike.inner_apply, conj_trivial, mul_ite, mul_zero, mul_one]
  simp [mul_comm]

theorem lift_isometry {m d : ℕ} (e : Fin m → ℝ) (he : ∑ j, e j^2 = 1) :
    (lift (d:=d) e).adjoint.comp (lift e) = ContinuousLinearMap.id ℝ (Space d) := by
  ext p i
  rw [ContinuousLinearMap.comp_apply, adjoint_apply_coord]
  simp only [lift_apply, ContinuousLinearMap.id_apply]
  calc
    _ = (∑ j, e j^2)*p i := by
      rw [sum_mul]
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [he, one_mul]

def rowList {m d : ℕ} (z : ArraySpace m d) : List (Vec d) :=
  List.ofFn fun i : Fin m => fun j => z (i,j)

private theorem zip_ofFn {α β : Type*} {m : ℕ} (a : Fin m → α) (b : Fin m → β) :
    (List.ofFn a).zip (List.ofFn b) = List.ofFn (fun i => (a i,b i)) := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.ofFn_succ,ih]

private theorem accumCoord_sum {d : ℕ} (i : Fin d) (xs : List (ℝ × Result d)) (v : ℝ) :
    (accumCoord i xs v).value = v+(xs.map fun x => x.1*x.2.value i).sum := by
  induction xs generalizing v with
  | nil => simp [accumCoord,Exec.pure]
  | cons a as ih => simp [accumCoord,Exec.thenDo,opMul,opAdd,ih,add_assoc]

theorem listProjection_eq {m d : ℕ} (e : Fin m → ℝ) (z : ArraySpace m d) :
    accumulate (weightedVectors (List.ofFn e) (rowList z)) =
      fun i => (lift e).adjoint z i := by
  funext i
  rw [← accumulateRun_exact, accumulateRun, vectorize_exact]
  change (accumCoord i (weightedVectors (List.ofFn e) (rowList z)) 0).value = _
  rw [accumCoord_sum, zero_add, adjoint_apply_coord]
  simp [weightedVectors,rowList,zip_ofFn,List.map_ofFn,List.sum_ofFn,Function.comp_def]

theorem conditionalArray_eq {m d : ℕ} (e : Fin m → ℝ) (z : ArraySpace m d) (P : Vec d) :
    conditionalArray P (List.ofFn e) (rowList z) =
      rowList (replaceProjection (lift e) (toLp 2 P) z) := by
  rw [conditionalArray, listProjection_eq]
  simp only [rowList, zip_ofFn, List.map_ofFn, Function.comp_def, replaceProjection]
  congr 1

def actualWeights (p H : ℕ) (g₁ g₂ : ℝ) : List ℝ :=
  projectionDirection (sampleLength (1/16) g₁ g₂) ((physicalWeights p H).map Prod.snd)

def actualCount (p H : ℕ) : ℕ := (physicalWeights p H).length+2

theorem actualWeights_length (p H : ℕ) (g₁ g₂ : ℝ) :
    (actualWeights p H g₁ g₂).length = actualCount p H := by
  simp [actualWeights,actualCount,projectionDirection]

def actualDirection (p H : ℕ) (g₁ g₂ : ℝ) : Fin (actualCount p H) → ℝ :=
  fun i => (actualWeights p H g₁ g₂).get (i.cast (actualWeights_length p H g₁ g₂).symm)

theorem actualDirection_ofFn (p H : ℕ) (g₁ g₂ : ℝ) :
    List.ofFn (actualDirection p H g₁ g₂) = actualWeights p H g₁ g₂ := by
  apply List.ext_getElem
  · simp [actualWeights_length]
  · intro i hi h'i
    simp [actualDirection]

theorem actualDirection_unit_sum {p : ℕ} (hp : 1 ≤ p) (H : ℕ) (g₁ g₂ : ℝ) :
    ∑ i, actualDirection p H g₁ g₂ i ^ 2 = 1 := by
  have h := actualDirection_unit hp H g₁ g₂
  change squares id (actualWeights p H g₁ g₂) = 1 at h
  rw [← actualDirection_ofFn] at h
  simpa [squares,List.map_ofFn,List.sum_ofFn,Function.comp_def] using h

def indexedArray {d : ℕ} (p t m : ℕ) (ω : Realization d) : ArraySpace m d :=
  toLp 2 (fun jd : Fin m × Fin d => ((source ω).step p t).base jd.1.val jd.2)

theorem indexedArray_standard {d : ℕ} (p t m : ℕ) :
    HasLaw (indexedArray (d:=d) p t m) (stdGaussian (ArraySpace m d)) (baseMeasure d) := by
  have hr := physical_base_array_standard (d:=d) (p:=p) t m
  have ht : Measurable (toLp 2 : (Fin m × Fin d → ℝ) → ArraySpace m d) := by fun_prop
  refine ⟨ht.comp_aemeasurable hr.aemeasurable, ?_⟩
  change (baseMeasure d).map (toLp 2 ∘ (fun (ω : Realization d) (ij : Fin m × Fin d) =>
    ((source ω).step p t).base ij.1.val ij.2)) = _
  rw [← AEMeasurable.map_map_of_aemeasurable ht.aemeasurable hr.aemeasurable,hr.map_eq,map_pi_eq_stdGaussian]

def conditionedPhysicalArray {d : ℕ} (p H t : ℕ) (g₁ g₂ : ℝ) (P : Vec d)
    (ω : Realization d) : ArraySpace (actualCount p H) d :=
  replaceProjection (lift (actualDirection p H g₁ g₂)) (toLp 2 P) (indexedArray p t (actualCount p H) ω)

theorem preparedCache_exact_conditionedArray {p d : ℕ} (hp : 1 ≤ p) (H t : ℕ) (g₁ g₂ : ℝ) (P : Vec d)
    (ω : Realization d) :
    (prepareCacheRun (p:=p) H P (sampleLength (1/16) g₁ g₂)
      (rowList (indexedArray p t (actualCount p H) ω))).value =
      cacheFromProjected (physicalWeights p H) (rowList (conditionedPhysicalArray p H t g₁ g₂ P ω)) := by
  rw [prepareCacheRun_exact hp]
  change cacheFromProjected _ (conditionalArray P (actualWeights p H g₁ g₂) _) = _
  rw [← actualDirection_ofFn p H g₁ g₂, conditionalArray_eq]
  rfl

theorem conditionedPhysicalArray_law {p d : ℕ} (H t : ℕ) (g₁ g₂ : ℝ) (P : Vec d) :
    let J := lift (d:=d) (actualDirection p H g₁ g₂)
    HasLaw (conditionedPhysicalArray p H t g₁ g₂ P)
      (((stdGaussian (ArraySpace (actualCount p H) d)).map (remainder J)).map
        (fun r => r+J (toLp 2 P))) (baseMeasure d) := by
  dsimp only
  let J := lift (d:=d) (actualDirection p H g₁ g₂)
  let p0 : Space d := toLp 2 P
  have h := indexedArray_standard (d:=d) p t (actualCount p H)
  have hf : Measurable (replaceProjection J p0) := by unfold replaceProjection; fun_prop
  refine ⟨hf.comp_aemeasurable h.aemeasurable, ?_⟩
  change (baseMeasure d).map (replaceProjection J p0 ∘ indexedArray p t (actualCount p H)) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hf.aemeasurable h.aemeasurable,h.map_eq,replacement_law]

/-- Exact standard-Gaussian joint projection/residual split for the same
array that the algorithm's root/cache preparation consumes. -/
theorem actualProjection_joint {p d : ℕ} (hp : 1 ≤ p) (H : ℕ) (g₁ g₂ : ℝ) :
    let J := lift (d:=d) (actualDirection p H g₁ g₂)
    (stdGaussian (ArraySpace (actualCount p H) d)).map (fun z => (J.adjoint z,z)) =
      ((stdGaussian (Space d)).prod ((stdGaussian (ArraySpace (actualCount p H) d)).map (remainder J))).map
        (fun (pr : Space d × ArraySpace (actualCount p H) d) => (pr.1,pr.2+J pr.1)) :=
  projection_joint_splits _ (lift_isometry _ (actualDirection_unit_sum hp H g₁ g₂))

end
end ColdStartV13.VisitArrayConditioning
