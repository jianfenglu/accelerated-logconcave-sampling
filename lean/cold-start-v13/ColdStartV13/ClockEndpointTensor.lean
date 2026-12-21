import ColdStartV13.ClockMatrixEndpoint
import ColdStartV13.ImplicitRowTestedSlots

/-! Extract both matrix-endpoint split estimates from the actual
single-slot test on the source coefficient tensor. -/
namespace ColdStartV13.ClockEndpointTensor
open Finset ColdStartV13.CumulantMajorant ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ClockMatrixEndpoint
open private ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm from ColdStartV13.ImplicitRowTestedSlots
noncomputable section
variable {I : Type*} [Fintype I]
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def testMatrix {S : Type*} [Fintype S] [DecidableEq S] (T : (S→I)→ℝ) (k : S) :
    ({a // a≠k}→I)→I→ℝ :=
  fun d j => T (fun a => if h : a=k then j else d ⟨a,h⟩)

theorem testMatrix_endpoint {S : Type*} [Fintype S] [DecidableEq S] (T : (S→I)→ℝ) (k : S)
    {c : ℝ} (hc : 0≤c)
    (hT : allTests T (fun _ w=>Real.sqrt (energy w)) c) :
    splitBound (testMatrix T k) c := by
  apply splitBound_of_energyBound hc
  intro w
  have he : action (testMatrix T k) w = testAt T k w := by
    funext d
    unfold action testMatrix testAt
    apply sum_congr rfl
    intro j _
    rw [mul_comm]
    congr 2
    funext l
    by_cases hl : l=k <;> simp [hl]
  have h := hT k w
  unfold hsNorm at h
  rw [ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm,← he] at h
  have h' := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (energy_nonneg _),mul_pow,Real.sq_sqrt (energy_nonneg _)] at h'
  exact h'

/-- The left endpoint is the force/output coordinate, and the
right endpoint is the distinguished last differentiation slot.
All preceding differentiation slots are carried unchanged. -/
def endpointTensor {n : ℕ} (T : ((PUnit.{1}⊕Fin (n+1))→I)→ℝ) :
    (Fin n→I)→I→I→ℝ :=
  fun d i j => T (Sum.elim (fun _=>i) (Fin.snoc d j))

private def sansOut (n : ℕ) : Fin (n+1) ≃ {k : PUnit.{1}⊕Fin (n+1) // k≠.inl PUnit.unit} where
  toFun j := ⟨.inr j,Sum.inr_ne_inl⟩
  invFun k := match k with
    | ⟨.inr j,_⟩ => j
    | ⟨.inl ⟨⟩,h⟩ => False.elim (h rfl)
  left_inv _ := rfl
  right_inv j := by
    rcases j with ⟨⟨a|l⟩,h⟩
    · exact False.elim (h rfl)
    · rfl

private def sansLast (n : ℕ) : PUnit.{1}⊕Fin n ≃ {k : PUnit.{1}⊕Fin (n+1) // k≠.inr (Fin.last n)} :=
  (Equiv.sumCongr (Equiv.refl _) (finSuccAboveEquiv (Fin.last n))).trans
    { toFun := Sum.elim (fun i => ⟨.inl i,Sum.inl_ne_inr⟩) (fun j => ⟨.inr j.1,fun h=>j.2 (Sum.inr_injective h)⟩)
      invFun := fun k => match k with
        | ⟨.inl j,_⟩ => .inl j
        | ⟨.inr j,h⟩ => .inr ⟨j,fun e=>h (congrArg Sum.inr e)⟩
      left_inv := fun k => by cases k <;> rfl
      right_inv := fun k => by obtain ⟨⟨j|j⟩,h⟩ := k <;> rfl }

private def outputFreeEquiv (n : ℕ) : ((Fin n→I)×I) ≃ ({k : PUnit.{1}⊕Fin (n+1) // k≠.inl PUnit.unit}→I) :=
  ((Equiv.prodComm _ _).trans (Fin.insertNthEquiv (fun _ => I) (Fin.last n))).trans
    (Equiv.piCongrLeft' (fun _=>I) (sansOut n))

private def inputFreeEquiv (n : ℕ) : ((Fin n→I)×I) ≃ ({k : PUnit.{1}⊕Fin (n+1) // k≠.inr (Fin.last n)}→I) :=
  ((Equiv.prodComm _ _).trans ((Equiv.prodCongr (Equiv.punitArrowEquiv I).symm (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _).symm)).trans (Equiv.piCongrLeft' (fun _=>I) (sansLast n))

/-- Exact two-endpoint flattening from a source all-tests bound.
No untested Hilbert–Schmidt norm of the full matrix appears. -/
theorem both_endpoints_of_allTests {n : ℕ} (T : ((PUnit.{1}⊕Fin (n+1))→I)→ℝ)
    {c : ℝ} (hc : 0≤c) (hT : allTests T (fun _ w=>Real.sqrt (energy w)) c) :
    Both (endpointTensor T) c := by
  have hI := splitBound_reindex (testMatrix_endpoint T (.inr (Fin.last n)) hc hT) (inputFreeEquiv n)
    (Equiv.refl I)
  have hO := splitBound_reindex (testMatrix_endpoint T (.inl PUnit.unit) hc hT) (outputFreeEquiv n)
    (Equiv.refl I)
  constructor
  · convert hI using 1
    funext p k
    unfold testMatrix inputRows endpointTensor
    apply congrArg T
    funext t
    cases t with
    | inl q =>
      cases q
      simp [inputFreeEquiv,sansLast]
      rfl
    | inr q =>
      induction q using Fin.lastCases with
      | last => simp
      | cast j =>
        have hne : j.castSucc≠Fin.last n := Fin.castSucc_ne_last j
        simp [inputFreeEquiv,sansLast, hne,finSuccAboveEquiv_symm_apply_last]
        rfl
  · convert hO using 1
    funext p k
    unfold testMatrix outputRows endpointTensor
    apply congrArg T
    funext t
    cases t with
    | inl q => cases q; simp
    | inr j => simp [outputFreeEquiv,sansOut]

end
end ColdStartV13.ClockEndpointTensor
#print axioms ColdStartV13.ClockEndpointTensor.both_endpoints_of_allTests
