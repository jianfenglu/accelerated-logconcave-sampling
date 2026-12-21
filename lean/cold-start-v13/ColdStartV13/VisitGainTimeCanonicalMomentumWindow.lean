import ColdStartV13.VisitGainTimeCanonicalWindowLogJets
import ColdStartV13.VisitCanonicalPhaseJets
import ColdStartV13.VisitInitialRawMarkDerivative
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Compact-precision polynomial jets for the original normalized
momentum score. These are spatial jets on the original position/spare
pair; the normalization is precisely the physical precisionGain. -/
namespace ColdStartV13.VisitGainTimeCanonicalMomentumWindow
open Set MeasureTheory ProbabilityTheory WithLp ContinuousLinearMap InnerProductSpace
open scoped ContDiff
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitActualCanonicalPhaseLikelihood (canonical noise)
open ColdStartV13.VisitInitialRawMarkDerivative (vec)
open ColdStartV13.VisitActualPhaseMomentumL2 (score)
open ColdStartV13.VisitAmbientGainPDE (mid)
open ColdStartV13.VisitSparePhysical (precisionGain)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "J" => Joint X

theorem actual (P : Measure (X×X)) [IsProbabilityMeasure P] {b ξ a v : ℝ}
    (hb : 0<b) (hξ : 0<ξ) (ha : 10≤a) (n : ℕ) :
    ∃ C≥1,∀ p∈Icc a v,
      let F := vec (canonical P b ξ p) p
      ContDiff ℝ (n:WithTop ℕ∞) F ∧
        ∀ j≤n,∀ y : X×X,‖iteratedFDeriv ℝ j F y‖≤C*(1+‖y‖)^(3*(n+1)+1) := by
  obtain ⟨A,hA,hBound⟩ := VisitGainTimeCanonicalWindowLogJets.actual P hb hξ ha (n+1)
  let T : (X×X)→L[ℝ]J := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.toContinuousLinearMap
  let I : X→L[ℝ]J := T.comp (inr ℝ X X)
  let U : (J→L[ℝ]ℝ)→L[ℝ]X :=
    (toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp ((compL ℝ X J ℝ).flip I)
  let M : ℝ := max 1 ‖T‖
  let K : ℕ := 3*(n+1)+1
  let B : ℝ := max 1 (2*‖U‖*A*M^(K+n))
  have hM : 1≤M := le_max_left _ _
  have hM₀ : 0≤M := zero_le_one.trans hM
  have hT : ‖T‖≤M := le_max_right _ _
  refine ⟨B,le_max_left _ _,?_⟩
  intro p hp F
  let β := precisionGain p
  let L := fun y : J=>Real.log (canonical P b ξ p y)
  let D : (J→L[ℝ]ℝ)→L[ℝ]X := β⁻¹ • U
  have hp₁ : 10≤p := ha.trans hp.1
  have hβ : 0<β ∧ 10/11≤β^2 ∧ β^2≤1 := precisionGain_bounds hp₁
  have hβhalf : (1:ℝ)/2≤β := by
    apply (sq_le_sq₀ (by norm_num : (0:ℝ)≤1/2) hβ.1.le).mp
    linarith only [hβ.2.1]
  have hβinv : β⁻¹≤2 := (inv_le_iff_one_le_mul₀ hβ.1).2 (by linarith only [hβhalf])
  have hη := VisitGainTimeWhiteOperatorWindow.noise_pos hξ hp₁
  have hL : ContDiff ℝ ((n+1:ℕ):WithTop ℕ∞) L :=
    VisitCanonicalPhaseJets.log_smooth P hb hη (n+1)
  have hL₁ : Differentiable ℝ L := hL.differentiable (by simp)
  have hG : ContDiff ℝ (n:WithTop ℕ∞) (fderiv ℝ L) := hL.fderiv_right (by norm_cast)
  have hEq : F=(D ∘ fderiv ℝ L) ∘ T := by
    funext y
    let E : X→J := fun w=>T (y.1,w)
    have hE : HasFDerivAt E I y.2 := T.hasFDerivAt.comp y.2
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) y.1 y.2)
    have hComp := ((hL₁ (E y.2)).hasFDerivAt.comp y.2 hE).fderiv
    change fderiv ℝ (fun w=>mid (canonical P b ξ p) (y.1,w)) y.2 =
      (fderiv ℝ L (T y)).comp I at hComp
    change (toDual ℝ X).symm (β⁻¹ • fderiv ℝ
      (fun w=>mid (canonical P b ξ p) (y.1,w)) y.2)=D (fderiv ℝ L (T y))
    rw [hComp]
    exact (toDual ℝ X).symm.map_smul β⁻¹ _
  have hD : ‖D‖≤2*‖U‖ := by
    apply D.opNorm_le_bound (by positivity)
    intro l
    change ‖(β⁻¹ : ℝ) • U l‖≤(2*‖U‖)*‖l‖
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hβ.1.le)]
    calc
      _ ≤ 2*(‖U‖*‖l‖) :=
        mul_le_mul hβinv (U.le_opNorm l) (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  rw [hEq]
  refine ⟨(D.contDiff.comp hG).comp T.contDiff,?_⟩
  intro j hj y
  have hj' : (j:WithTop ℕ∞)≤(n:WithTop ℕ∞) := by exact_mod_cast hj
  rw [T.iteratedFDeriv_comp_right (D.contDiff.comp hG) y hj']
  refine ((iteratedFDeriv ℝ j (D ∘ fderiv ℝ L) (T y)).norm_compContinuousLinearMap_le _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hOuter := D.norm_iteratedFDeriv_comp_left (x:=T y) hG.contDiffAt hj'
  rw [norm_iteratedFDeriv_fderiv] at hOuter
  have hMain : ‖iteratedFDeriv ℝ j (D ∘ fderiv ℝ L) (T y)‖≤
      (2*‖U‖)*(A*(1+‖T y‖)^K) :=
    hOuter.trans (mul_le_mul hD (hBound p hp (j+1) (by omega) (by omega) (T y))
      (norm_nonneg _) (by positivity))
  have hEval : 1+‖T y‖≤M*(1+‖y‖) := by
    have h := (T.le_opNorm y).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
    nlinarith only [h,hM]
  have hPow := pow_le_pow_left₀ (by positivity : 0≤1+‖T y‖) hEval K
  have hTp : ‖T‖^j≤M^n :=
    (pow_le_pow_left₀ (norm_nonneg _) hT j).trans (pow_le_pow_right₀ hM hj)
  refine (mul_le_mul hMain hTp (pow_nonneg (norm_nonneg _) _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hPow (zero_le_one.trans hA)) (by positivity))
      (pow_nonneg hM₀ n)).trans ?_
  rw [mul_pow]
  calc
    _ = (2*‖U‖*A*M^(K+n))*(1+‖y‖)^K := by rw [pow_add]; ring
    _ ≤ B*(1+‖y‖)^K := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

#print axioms actual
end
end ColdStartV13.VisitGainTimeCanonicalMomentumWindow

