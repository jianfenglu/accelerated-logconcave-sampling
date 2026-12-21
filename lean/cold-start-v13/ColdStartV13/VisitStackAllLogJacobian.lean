import ColdStartV13.VisitStackBoundedRealized
import ColdStartV13.VisitStackJacobianEnvelope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace ColdStartV13.VisitStackAllLogJacobian

open Set Filter ContinuousLinearMap
open ColdStartV13.VisitStackFiniteJetEnvelope ColdStartV13.VisitStackJacobianEnvelope
open scoped ContDiff Topology NNReal BigOperators
noncomputable section

variable {S X : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [FiniteDimensional ℝ S] [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "Op" => S→L[ℝ]S

theorem analytic_det : ContDiff ℝ ω (fun U : Op=>U.det) := by
  classical
  let b := Module.finBasis ℝ S
  have hMat (i j : Fin (Module.finrank ℝ S)) :
      ContDiff ℝ ω (fun U : Op=>LinearMap.toMatrix b b U.toLinearMap i j) := by
    simp only [LinearMap.toMatrix_apply]
    let L := (b.coord i).toContinuousLinearMap
    exact L.contDiff.comp (ContinuousLinearMap.apply ℝ S (b j)).contDiff
  simp only [ContinuousLinearMap.det,← LinearMap.det_toMatrix b,Matrix.det_apply]
  apply ContDiff.sum
  intro σ _
  exact (contDiff_prod (fun j _=>hMat (σ j) j)).const_smul _

def detOpen : Set Op := {A|A.det≠0}

theorem detOpen_open : IsOpen (detOpen (S:=S)) :=
  isClosed_singleton.isOpen_compl.preimage analytic_det.continuous

def opLog (A : Op) : ℝ := Real.log A.det

theorem opLogOn : ContDiffOn ℝ ω (opLog (S:=S)) detOpen :=
  analytic_det.contDiffOn.log (fun _ h=>h)

set_option maxHeartbeats 700000 in
/-- For the original full-array Jacobian no fresh envelope hypothesis
is introduced: a determinant lower bound follows from its exact
inverse, and its arbitrarily high derivatives stay in this compact
subset of the invertible operator domain. -/
theorem operator_log_comp (A : X→Op) (hA : ContDiff ℝ ω A)
    {n : ℕ} (hB : Bounded A n) {M l : ℝ} (hl : 0<l)
    (hM : ∀ x,‖A x‖≤M) (hL : ∀ x,l≤|(A x).det|) :
    ContDiff ℝ ω (opLog ∘ A) ∧ Bounded (opLog ∘ A) n := by
  let K := Metric.closedBall (0:Op) M ∩ {U : Op|l≤|U.det|}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const analytic_det.continuous.abs)
  have hKOpen : K ⊆ detOpen := by
    intro U hU
    change U.det≠0
    intro h
    have h0 : l≤|U.det| := hU.2
    simp [h,not_le.mpr hl] at h0
  have hIn (x : X) : A x∈K := ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using hM x,hL x⟩
  have hOpen (x : X) : A x∈detOpen := hKOpen (hIn x)
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x=>
    ((analytic_det.contDiffAt.log (hOpen x)).comp x hA.contDiffAt)),?_⟩
  obtain ⟨B,hB₀,hBn⟩ := hB
  have hBounds (j : ℕ) : ∃ C≥0, ∀ U∈K,‖iteratedFDeriv ℝ j opLog U‖≤C := by
    have hJ : ContinuousOn (fun U : Op=>‖iteratedFDeriv ℝ j opLog U‖) K := by
      apply ContinuousOn.norm
      intro U hU
      have hAt : ContDiffAt ℝ ω opLog U := analytic_det.contDiffAt.log (hKOpen hU)
      exact (hAt.continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
    obtain ⟨C,hC⟩ := (hK.image_of_continuousOn hJ).bddAbove
    exact ⟨max 0 C,le_max_left _ _,fun U hU=>(hC ⟨U,hU,rfl⟩).trans (le_max_right _ _)⟩
  choose C hC hMax using hBounds
  let D := 1+∑ j∈Finset.range (n+1),C j
  have hD : 1≤D := by dsimp [D]; linarith [Finset.sum_nonneg (fun j _=>hC j) (s:=Finset.range (n+1))]
  have hOne (j : ℕ) (hj : j≤n) : C j≤D := by
    have hz : j∈Finset.range (n+1) := Finset.mem_range.mpr (by omega)
    exact (Finset.single_le_sum (fun i _=>hC i) hz).trans (by dsimp [D];linarith)
  refine ⟨(n.factorial:ℝ)*D*B^n,?_,?_⟩
  · have hn : 1≤(n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hn hD) (one_le_pow₀ hB₀)
  intro k hk hkn x
  have hg (j : ℕ) (hjk : j≤k) : ‖iteratedFDeriv ℝ j opLog (A x)‖≤D :=
    (hMax j _ (hIn x)).trans (hOne j (hjk.trans hkn))
  have hA' (j : ℕ) (hj : 1≤j) (hjk : j≤k) : ‖iteratedFDeriv ℝ j A x‖≤B^j :=
    (hBn j hj (hjk.trans hkn) x).trans (by simpa only [pow_one] using pow_le_pow_right₀ hB₀ hj)
  have hR : Set.range A ⊆ detOpen := by rintro _ ⟨y,rfl⟩;exact hOpen y
  have hG (j : ℕ) (hjk : j≤k) : ‖iteratedFDerivWithin ℝ j opLog detOpen (A x)‖≤D := by
    rw [(iteratedFDerivWithin_of_isOpen j detOpen_open) (hOpen x)]
    exact hg j hjk
  have hh := norm_iteratedFDeriv_comp_le' hR detOpen_open.uniqueDiffOn opLogOn hA
    (by simp : (k:ℕ∞ω)≤ω) x hG hA'
  exact hh.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hkn) (by linarith))
    (pow_le_pow_right₀ hB₀ hkn) (by positivity) (by positivity))

theorem native_log_jacobian (e : S≃S) (hF : ContDiff ℝ ω e) (hI : ContDiff ℝ ω e.symm)
    {Kf Ki : NNReal} (hLf : LipschitzWith Kf e) (hLi : LipschitzWith Ki e.symm)
    {n : ℕ} (hBi : Bounded e.symm (n+1)) :
    let L := fun y=>Real.log |(fderiv ℝ e.symm y).det|
    ContDiff ℝ ω L ∧ Bounded L n := by
  intro L
  let A := fderiv ℝ e.symm
  have hA : ContDiff ℝ ω A := hI.fderiv_right (m:=ω) (by simp)
  obtain ⟨_,l,h,B,hl,_,_,hDet,_⟩ := inverse_absdet_bounds e
    (hF.of_le (by simp)) (hI.of_le (by simp)) hLf hLi
  have hM (y : S) : ‖A y‖ ≤ (Ki:ℝ) :=
    ((hI.differentiable (by simp) y).hasFDerivAt.le_of_lipschitz hLi)
  have hB := operator_log_comp A hA (VisitStackFiniteJetEnvelope.fderiv hBi) hl hM (fun y=>(hDet y).1)
  change ContDiff ℝ ω L ∧ Bounded L n
  have eL : L=opLog ∘ A := by
    funext y
    change Real.log |(A y).det|=Real.log (A y).det
    exact Real.log_abs _
  rw [eL]
  exact hB

#print axioms native_log_jacobian
end
end ColdStartV13.VisitStackAllLogJacobian
