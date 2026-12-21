import ColdStartV13.VisitMatrixTraceBudget
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Borel high-spectrum projector without measurable eigenvector choices. -/
namespace ColdStartV13.VisitSpectralEvent

open Finset MeasureTheory Real Filter Set InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitSpectralContinuity ColdStartV13.VisitMatrixKlein
open ColdStartV13.VisitRootDerivative ColdStartV13.VisitGramGeometry
open ColdStartV13.VisitRidgeContinuity ColdStartV13.VisitRegularizedKlein
open ColdStartV13.VisitMatrixCoordinates ColdStartV13.VisitMatrixPosterior
open scoped RealInnerProductSpace Topology NNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "EndOf" E:max => (E →L[ℝ] E)

def highBit (b x : ℝ) : ℝ := if b<x then 1 else 0

def spectralThreshold (b : ℝ) (A : EndOf E) : EndOf E :=
  spectralMap (highBit b) (symmetricPart A) (symmetricPart_symmetric A)

def spectralRamp (b : ℝ) (n : ℕ) (x : ℝ) : ℝ := min 1 (max 0 (((n:ℝ)+1)*(x-b)))

theorem ramp_lipschitz (b : ℝ) (n : ℕ) :
    LipschitzWith ((n:ℝ≥0)+1) (spectralRamp b n) := by
  have h0 : LipschitzWith ((n:ℝ≥0)+1) (fun x : ℝ => ((n:ℝ)+1)*(x-b)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq,←mul_sub,sub_sub_sub_cancel_right,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)]
    rfl
  exact (h0.const_max 0).const_min 1

theorem ramp_eventually (b x : ℝ) : ∀ᶠ n in atTop, spectralRamp b n x = highBit b x := by
  by_cases hx : b<x
  · obtain ⟨n,hn⟩ := exists_nat_gt (1/(x-b))
    refine eventually_atTop.2 ⟨n,fun k hk => ?_⟩
    have h := (div_lt_iff₀ (sub_pos.mpr hx)).mp hn
    have hk' : (n:ℝ) ≤ k := by exact_mod_cast hk
    have hK := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ k+1 by linarith) (sub_nonneg.mpr hx.le)
    have hZ : 1 ≤ ((k:ℝ)+1)*(x-b) := h.le.trans hK
    unfold spectralRamp highBit
    simp only [hx,ite_true,max_eq_right (zero_le_one.trans hZ),min_eq_left hZ]
  · refine Eventually.of_forall fun n => ?_
    unfold spectralRamp highBit
    have hK : 0 ≤ (n:ℝ)+1 := by positivity
    have hN := mul_nonpos_of_nonneg_of_nonpos hK (sub_nonpos.mpr (not_lt.mp hx))
    simp only [hx,ite_false,max_eq_left hN,min_eq_right zero_le_one]

theorem op_spectral_map_bound (φ : ℝ → ℝ) (L : ℝ≥0)
    (hL : LipschitzWith L φ) (A B : EndOf E) (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    ‖spectralMap φ A hA-spectralMap φ B hB‖ ≤
      (L:ℝ)*√(Module.finrank ℝ E:ℝ)*‖A-B‖ := by
  let u := hB.eigenvectorBasis rfl
  have hS := spectral_map_hs_bound A B hA hB φ (k:=(L:ℝ)) (fun i j => by
    simpa only [Real.dist_eq] using hL.dist_le_mul (hA.eigenvalues rfl i) (hB.eigenvalues rfl j))
  have h := hS.trans (mul_le_mul_of_nonneg_left (hs_le_dim_op u (A-B)) (sq_nonneg _))
  refine (op_le_hs u _).trans ((sqrt_le_sqrt h).trans_eq ?_)
  rw [sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs,abs_of_nonneg L.coe_nonneg,
    Fintype.card_fin,sqrt_mul (Nat.cast_nonneg _),sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  ring

theorem spectralFull_continuous (φ : ℝ → ℝ) (L : ℝ≥0) (hL : LipschitzWith L φ) :
    Continuous (fun A : EndOf E => spectralMap φ (symmetricPart A) (symmetricPart_symmetric A)) := by
  let S := (symmetricPart (E:=E))
  let C : ℝ≥0 := L*(√(Module.finrank ℝ E:ℝ)).toNNReal*‖S‖₊
  apply (show LipschitzWith C (fun A : EndOf E =>
    spectralMap φ (symmetricPart A) (symmetricPart_symmetric A)) from ?_).continuous
  refine LipschitzWith.of_dist_le_mul fun A B => ?_
  rw [dist_eq_norm,dist_eq_norm]
  have H := op_spectral_map_bound φ L hL (S A) (S B)
    (symmetricPart_symmetric A) (symmetricPart_symmetric B)
  have hS : ‖S A-S B‖ ≤ ‖S‖*‖A-B‖ := by rw [←map_sub]; exact S.le_opNorm _
  exact H.trans ((mul_le_mul_of_nonneg_left hS (by positivity)).trans_eq (by
    change (L:ℝ)*√(Module.finrank ℝ E:ℝ)*(‖S‖*‖A-B‖) = (C:ℝ)*‖A-B‖
    simp only [C,NNReal.coe_mul,Real.coe_toNNReal _ (sqrt_nonneg _),coe_nnnorm,mul_assoc]))

section Measurable
variable [MeasurableSpace (EndOf E)] [BorelSpace (EndOf E)]

theorem spectralThreshold_measurable (b : ℝ) : Measurable (spectralThreshold (E:=E) b) := by
  let F := fun n : ℕ => fun A : EndOf E =>
    spectralMap (spectralRamp b n) (symmetricPart A) (symmetricPart_symmetric A)
  apply measurable_of_tendsto_metrizable (f := F)
    (fun n => (spectralFull_continuous _ _ (ramp_lipschitz b n)).measurable)
  apply tendsto_pi_nhds.2
  intro A
  let U := (symmetricPart_symmetric A).eigenvectorBasis rfl
  let a := (symmetricPart_symmetric A).eigenvalues rfl
  have hF : ∀ᶠ n in atTop, ∀ i : Fin (Module.finrank ℝ E),
      spectralRamp b n (a i) = highBit b (a i) :=
    eventually_all.mpr (fun i => ramp_eventually b (a i))
  have hEq : (fun n => F n A) =ᶠ[atTop] fun _ => spectralThreshold b A := by
    filter_upwards [hF] with n hn
    change spectralDiagonal U (fun i => spectralRamp b n (a i)) =
      spectralDiagonal U (fun i => highBit b (a i))
    rw [funext hn]
  exact tendsto_const_nhds.congr' hEq.symm

omit [MeasurableSpace (EndOf E)] [BorelSpace (EndOf E)] in
theorem spectralThreshold_on_symmetric (b : ℝ) (A : EndOf E) (hA : A.IsSymmetric) :
    spectralThreshold b A = spectralMap (highBit b) A hA := by
  have hMove (B : EndOf E) (hB : B.IsSymmetric) (h : B=A) :
      spectralMap (highBit b) B hB = spectralMap (highBit b) A hA := by subst B; rfl
  exact hMove _ _ (symmetricPart_eq A hA)

theorem threshold_event_measurable (b : ℝ) :
    MeasurableSet {A : EndOf E | 0 < tr (spectralThreshold b A)} :=
  measurableSet_lt measurable_const (trace_continuous.measurable.comp (spectralThreshold_measurable b))

end Measurable

theorem highBit_bounds (b x : ℝ) : 0 ≤ highBit b x ∧ highBit b x ≤ 1 := by
  unfold highBit
  split <;> norm_num

theorem threshold_form (b : ℝ) (A : EndOf E) (v : E) :
    0 ≤ ⟪v,spectralThreshold b A v⟫ ∧ ⟪v,spectralThreshold b A v⟫ ≤ ‖v‖^2 := by
  let R := spectralThreshold b A
  let e := (symmetricPart_symmetric A).eigenvectorBasis rfl
  let a := (symmetricPart_symmetric A).eigenvalues rfl
  let c := fun i => highBit b (a i)
  have hSelf : R.adjoint = R := diagonal_adjoint e c
  have hE (i : Fin (Module.finrank ℝ E)) : R (e i)=c i • e i := diagonal_eigen _ _ i
  have hf : ⟪v,R v⟫ = ∑ i, c i*⟪e i,v⟫^2 := by
    rw [← e.sum_inner_mul_inner v (R v)]
    apply sum_congr rfl
    intro i _
    rw [←R.adjoint_inner_left,hSelf,hE,real_inner_smul_left,real_inner_comm v (e i)]
    ring
  change 0 ≤ ⟪v,R v⟫ ∧ ⟪v,R v⟫ ≤ ‖v‖^2
  rw [hf]
  refine ⟨sum_nonneg (fun i _ => mul_nonneg (highBit_bounds b (a i)).1 (sq_nonneg _)),?_⟩
  rw [←e.sum_sq_inner_right]
  exact sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) (highBit_bounds b (a i)).2

theorem threshold_adjoint (b : ℝ) (A : EndOf E) :
    (spectralThreshold b A).adjoint = spectralThreshold b A :=
  diagonal_adjoint _ _

theorem threshold_square (b : ℝ) (A : EndOf E) :
    (spectralThreshold b A)*(spectralThreshold b A) = spectralThreshold b A := by
  let e := (symmetricPart_symmetric A).eigenvectorBasis rfl
  let P := spectralThreshold b A
  let a := (symmetricPart_symmetric A).eigenvalues rfl
  let c := fun i => highBit b (a i)
  have hB (i : Fin (Module.finrank ℝ E)) : P (e i)=c i • e i := diagonal_eigen _ _ i
  have hE (i : Fin (Module.finrank ℝ E)) : (P*P) (e i) = P (e i) := by
    change P (P (e i)) = P (e i)
    rw [hB,map_smul,hB,smul_smul]
    have hh : c i*c i=c i := by unfold c highBit; split <;> norm_num
    rw [hh]
  ext v
  change (P*P) v = P v
  rw [←e.sum_repr v]
  simp only [map_sum,map_smul,hE]

theorem symmetric_threshold_payoff (b : ℝ) (A : EndOf E) (hA : A.IsSymmetric) :
    b*tr (spectralThreshold b A) ≤ tr (A*spectralThreshold b A) := by
  rw [spectralThreshold_on_symmetric b A hA,trace_on_orthonormal (hA.eigenvectorBasis rfl),
    trace_on_orthonormal (hA.eigenvectorBasis rfl),mul_sum]
  apply sum_le_sum fun i _ => ?_
  let e := hA.eigenvectorBasis rfl i
  let a := hA.eigenvalues rfl i
  let P := spectralMap (highBit b) A hA
  have hp : P e = highBit b a • e := diagonal_eigen _ _ i
  have he : A e = a • e := hA.apply_eigenvectorBasis rfl i
  have hU : ‖e‖=1 := (hA.eigenvectorBasis rfl).orthonormal.norm_eq_one _
  change b*⟪e,P e⟫ ≤ ⟪e,A (P e)⟫
  rw [hp,map_smul,he,smul_smul,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hU,one_pow,mul_one,mul_one]
  unfold highBit
  split_ifs with h
  · simpa using h.le
  · simp

theorem spectralThreshold_trace (b : ℝ) (A : EndOf E) :
    tr (spectralThreshold b A) = ∑ i : Fin (Module.finrank ℝ E),
      highBit b ((symmetricPart_symmetric A).eigenvalues rfl i) := by
  let e := (symmetricPart_symmetric A).eigenvectorBasis rfl
  rw [trace_on_orthonormal e]
  apply sum_congr rfl
  intro i _
  let a := (symmetricPart_symmetric A).eigenvalues rfl
  have hE : spectralThreshold b A (e i) = highBit b (a i) • e i := diagonal_eigen _ _ i
  rw [hE,real_inner_smul_right,real_inner_self_eq_norm_sq,e.orthonormal.norm_eq_one,one_pow,mul_one]

theorem spectralThreshold_trace_ge_one (b : ℝ) (A : EndOf E)
    (h : ∃ i : Fin (Module.finrank ℝ E), b < (symmetricPart_symmetric A).eigenvalues rfl i) :
    1 ≤ tr (spectralThreshold b A) := by
  obtain ⟨i,hi⟩ := h
  rw [spectralThreshold_trace]
  have hB : highBit b ((symmetricPart_symmetric A).eigenvalues rfl i) = 1 := by
    simp only [highBit,hi,ite_true]
  rw [←hB]
  exact single_le_sum (fun j _ => (highBit_bounds b ((symmetricPart_symmetric A).eigenvalues rfl j)).1)
    (mem_univ i)

theorem spectralThreshold_event_iff (b : ℝ) (A : EndOf E) :
    0 < tr (spectralThreshold b A) ↔
      ∃ i : Fin (Module.finrank ℝ E), b < (symmetricPart_symmetric A).eigenvalues rfl i := by
  constructor
  · contrapose!
    intro hh
    rw [spectralThreshold_trace]
    have hs (i : Fin (Module.finrank ℝ E)) :
        highBit b ((symmetricPart_symmetric A).eigenvalues rfl i) = 0 := by
      simp only [highBit,not_lt.mpr (hh i),ite_false]
    simp [hs]
  · intro hh
    exact zero_lt_one.trans_le (spectralThreshold_trace_ge_one b A hh)

theorem threshold_hs_bound {I : Type*} [Fintype I]
    (e : OrthonormalBasis I ℝ E) (b : ℝ) (A : EndOf E) :
    hsSq e (spectralThreshold b A) ≤ (Module.finrank ℝ E:ℝ) := by
  let u := (symmetricPart_symmetric A).eigenvectorBasis rfl
  let a := (symmetricPart_symmetric A).eigenvalues rfl
  have he (i : Fin (Module.finrank ℝ E)) :
      spectralThreshold b A (u i) = highBit b (a i) • u i := diagonal_eigen _ _ i
  rw [hs_invariant e u]
  unfold hsSq
  simp only [he,norm_smul,Real.norm_of_nonneg (highBit_bounds b _).1,u.orthonormal.norm_eq_one,mul_one]
  calc
    _ ≤ ∑ _ : Fin (Module.finrank ℝ E), (1:ℝ) := by
      apply sum_le_sum fun i _ => ?_
      simpa only [one_pow] using
        pow_le_pow_left₀ (highBit_bounds b (a i)).1 (highBit_bounds b (a i)).2 2
    _ = _ := by simp

section Coordinates
variable {I : Type*} [Fintype I]
local notation "Vec" I:max => (EuclideanSpace ℝ I)
local notation "Mat" I:max => (EuclideanSpace ℝ (I×I))

def thresholdCoordinates (b : ℝ) (A : (Vec I) →L[ℝ] (Vec I)) : Mat I :=
  toCoordinates (spectralThreshold b A)

theorem thresholdCoordinates_psd (b : ℝ) (A : (Vec I) →L[ℝ] (Vec I)) :
    isPSDContraction (thresholdCoordinates b A) := by
  unfold thresholdCoordinates isPSDContraction
  rw [toOperator_toCoordinates]
  refine ⟨?_,threshold_form b A⟩
  intro x y
  have hP := (spectralThreshold b A).adjoint_inner_left y x
  rw [threshold_adjoint] at hP
  exact hP

theorem thresholdCoordinates_norm (b : ℝ) (A : (Vec I) →L[ℝ] (Vec I)) :
    ‖thresholdCoordinates b A‖ ≤ √(Fintype.card I:ℝ) := by
  unfold thresholdCoordinates
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (sqrt_nonneg _)
  rw [coordinates_norm_sq,Real.sq_sqrt (Nat.cast_nonneg _)]
  simpa only [finrank_euclideanSpace] using threshold_hs_bound (EuclideanSpace.basisFun I ℝ) b A

end Coordinates

theorem norm_large_iff_rank_positive (b : ℝ) (hb : 0 ≤ b) (A : EndOf E)
    (hA : A.IsSymmetric) (hLow : ∀ x, -b*‖x‖^2 ≤ ⟪x,A x⟫) :
    b < ‖A‖ ↔ 0 < tr (spectralThreshold b A) := by
  rw [spectralThreshold_event_iff]
  have hMove (B : EndOf E) (hB : B.IsSymmetric) (h : B=A) :
      (∃ i : Fin (Module.finrank ℝ E), b < hB.eigenvalues rfl i) ↔
       ∃ i : Fin (Module.finrank ℝ E), b < hA.eigenvalues rfl i := by subst B; rfl
  rw [hMove _ _ (symmetricPart_eq A hA)]
  let u := hA.eigenvectorBasis rfl
  let a := hA.eigenvalues rfl
  have he (i : Fin (Module.finrank ℝ E)) : A (u i) = a i • u i := hA.apply_eigenvectorBasis rfl i
  have hAlo := eigen_lower_of_form A hA (-b) hLow
  constructor
  · contrapose!
    intro hHi
    refine A.opNorm_le_bound hb (fun x => ?_)
    have hbnd (i : Fin (Module.finrank ℝ E)) : |a i| ≤ b := abs_le.mpr ⟨hAlo i,hHi i⟩
    have hCoeff (i : Fin (Module.finrank ℝ E)) : ⟪u i,A x⟫ = a i*⟪u i,x⟫ := by
      rw [←A.adjoint_inner_left,hA.clm_adjoint_eq,he,real_inner_smul_left]
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [←u.sum_sq_inner_right (A x),mul_pow,←u.sum_sq_inner_right x,mul_sum]
    apply sum_le_sum fun i _ => ?_
    rw [hCoeff,mul_pow]
    have hh : (a i)^2 ≤ b^2 := by
      simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) (hbnd i) 2)
    exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
  · rintro ⟨i,hi⟩
    have h := A.le_opNorm (u i)
    rw [he,norm_smul,Real.norm_eq_abs,u.orthonormal.norm_eq_one,mul_one,mul_one] at h
    exact hi.trans_le ((le_abs_self _).trans h)

end
end ColdStartV13.VisitSpectralEvent
