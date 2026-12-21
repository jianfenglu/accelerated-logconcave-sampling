import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FunProp

/-! Local signed-parameter chart for the exact fixed point, not its iterates.
The feedback can take values in a continuous-path Banach space. -/

open Filter Function
open scoped Topology ContDiff

namespace ColdStartV13.AngularLocalIFT

variable {X E : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable section

/-- A parameterized contraction picks exactly the local implicit branch, so
second parameter regularity does not require a separately assumed continuity
or differentiability of the selected physical path. -/
theorem local_exact_branch_contDiffAt {F : X × E → E} {z₀ : X} {Y : X → E}
    {n : ℕ∞ω} (hn : n ≠ 0)
    {k : X → NNReal}
    (hcon : ∀ᶠ z in 𝓝 z₀, ContractingWith (k z) (fun y => F (z,y)))
    (hy : ∀ᶠ z in 𝓝 z₀, F (z,Y z) = Y z)
    (hF : ContDiffAt ℝ n F (z₀,Y z₀)) :
    ContDiffAt ℝ n Y z₀ := by
  let p : X × E := (z₀,Y z₀)
  let D := fderiv ℝ F p
  let B := D.comp (ContinuousLinearMap.inr ℝ X E)
  have hDF : HasFDerivAt F D p := (hF.differentiableAt hn).hasFDerivAt
  have hDB : HasFDerivAt (fun y => F (z₀,y)) B (Y z₀) := by
    have hJ : HasFDerivAt (fun y : E => (z₀,y)) (ContinuousLinearMap.inr ℝ X E) (Y z₀) := by
      exact (hasFDerivAt_const z₀ (Y z₀)).prodMk (hasFDerivAt_id (Y z₀))
    exact hDF.comp (Y z₀) hJ
  have hb : ‖B‖ < 1 := (hDB.le_of_lipschitz hcon.self_of_nhds.2).trans_lt hcon.self_of_nhds.1
  let R : X × E → E := fun q => q.2 - F q
  have hR : ContDiffAt ℝ n R p := contDiffAt_snd.sub hF
  have hR' : HasFDerivAt R (ContinuousLinearMap.snd ℝ X E - D) p :=
    hasFDerivAt_snd.sub hDF
  have hpart : (fderiv ℝ R p).comp (ContinuousLinearMap.inr ℝ X E) = 1 - B := by
    rw [hR'.fderiv]
    ext y
    simp [B]
  have hinv : ((fderiv ℝ R p).comp (ContinuousLinearMap.inr ℝ X E)).IsInvertible := by
    rw [hpart]
    exact ⟨ContinuousLinearEquiv.ofUnit (isUnit_one_sub_of_norm_lt_one hb).unit,
      (isUnit_one_sub_of_norm_lt_one hb).unit_spec⟩
  let φ := hR.implicitFunction hn hinv
  have hbase : R p = 0 := sub_eq_zero.mpr hy.self_of_nhds.symm
  have hφ : ContDiffAt ℝ n φ z₀ := hR.contDiffAt_implicitFunction hn hinv
  have heq : φ =ᶠ[𝓝 z₀] Y := by
    filter_upwards [hR.eventually_apply_implicitFunction hn hinv,hcon,hy] with z hz hc hl
    change φ z - F (z,φ z) = R p at hz
    rw [hbase] at hz
    exact hc.fixedPoint_unique' (sub_eq_zero.mp hz).symm hl
  exact hφ.congr_of_eventuallyEq heq.symm

/-- The globally chosen fixed point is a convenient special case. -/
theorem exact_fixedPoint_contDiffAt {F : X × E → E} {z₀ : X}
    {n : ℕ∞ω} (hn : n ≠ 0)
    {k : X → NNReal}
    (hcon : ∀ z, ContractingWith (k z) (fun y => F (z,y)))
    (hF : ContDiffAt ℝ n F
      (z₀, ContractingWith.fixedPoint _ (hcon z₀))) :
    ContDiffAt ℝ n (fun z => ContractingWith.fixedPoint _ (hcon z)) z₀ :=
  local_exact_branch_contDiffAt hn (Eventually.of_forall hcon)
    (Eventually.of_forall fun z => (hcon z).fixedPoint_isFixedPt.eq) hF

end

end ColdStartV13.AngularLocalIFT
