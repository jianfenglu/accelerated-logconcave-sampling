import ColdStartV13.V13AngularPrefixIntegration
namespace ColdStartV13.V13AngularPrefixJets
open Set Filter Finset MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ImplicitRowVolterra ColdStartV13.V13GainCOrderedPhysical
open ColdStartV13.V13GainPhysicalC ColdStartV13.V13GainBoundedInverse
open ColdStartV13.VisitGrid ColdStartV13.VisitShift
open private ColdStartV13.V13GainCOrderedPhysical.ordered_dg_meas from ColdStartV13.V13GainCOrderedPhysical
open private ColdStartV13.V13GainCOrderedPhysical.ordered_slope_scalar from ColdStartV13.V13GainCOrderedPhysical
open private ColdStartV13.V13GainCOrderedPhysical.includeBlock_norm_le from ColdStartV13.V13GainCOrderedPhysical
open scoped ContDiff Topology

noncomputable section
variable {ι : Type} [Fintype ι]
local notation "Dg" => V ι →L[ℝ] Joint (ι:=ι)
local notation "Bop" => Joint (ι:=ι) →L[ℝ] V ι
local notation "Jop" => Joint (ι:=ι) →L[ℝ] Joint (ι:=ι)

private local instance : NormedAddCommGroup Jop := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ Jop := ContinuousLinearMap.toNormedSpace

private theorem iteratedDeriv_linear (K : C(UnitInterval,Bop)→L[ℝ]Jop)
    (B : ℝ→C(UnitInterval,Bop)) (n : ℕ) (z : ℝ)
    (hB : ContDiffAt ℝ (n:ℕ∞ω) B z) :
    iteratedDeriv n (K ∘ B) z=K (iteratedDeriv n B z) := by
  rw [iteratedDeriv_eq_iteratedFDeriv,K.iteratedFDeriv_comp_left hB le_rfl]
  rfl

private theorem iteratedDeriv_shift_smul (G : ℝ→Jop) (n : ℕ) (z : ℝ)
    (hG : ContDiffAt ℝ (n+1:ℕ) G z) :
    iteratedDeriv (n+1) (fun w=>(w-z) • G w) z = (n+1:ℝ) • iteratedDeriv n G z := by
  rw [← iteratedDerivWithin_univ,show (fun w=>(w-z) • G w) = (fun w=>w-z) • G from rfl]
  have hshift : ContDiffWithinAt ℝ ((n+1:ℕ):ℕ∞ω) (fun w=>w-z) univ z :=
    (contDiff_id.sub contDiff_const).contDiffWithinAt
  rw [iteratedDerivWithin_smul (Set.mem_univ _) uniqueDiffOn_univ hshift hG.contDiffWithinAt]
  have hs (i : ℕ) : iteratedDeriv i (fun w=>w-z) z=if i=1 then 1 else 0 := by
    change iteratedDeriv i (fun w=>id (w-z)) z=_
    rw [iteratedDeriv_comp_sub_const]
    change iteratedDeriv i id (z-z)=_
    rw [iteratedDeriv_id]
    by_cases hi : i=0 <;> simp [hi]
  simp only [iteratedDerivWithin_univ]
  simp_rw [hs]
  rw [Finset.sum_range_succ',Finset.sum_range_succ']
  simp [Nat.choose_one_right]
  change ((n+1:ℕ):Jop)*iteratedDeriv n G z = (n+1:ℝ) • iteratedDeriv n G z
  rw [← nsmul_eq_mul,← Nat.cast_smul_eq_nsmul ℝ]
  exact congrArg (· • iteratedDeriv n G z) (Nat.cast_add_one n)

set_option maxHeartbeats 350000 in
/-- ALL positive angular orders of the original signed prefix
integral. The product has precisely two surviving terms. The
second term is a signed integration along the differentiated
vertical slope, not an unsigned replacement. -/
theorem signed_prefix_angular_jet {R L t z r s : ℝ} (n : ℕ)
    (ht : |t|≤1) (hθ : |tilt R L z|≤1)
    (B : ℝ→C(UnitInterval,Bop)) (hB : ContDiffAt ℝ (n+1:ℕ) B z) :
    iteratedDeriv (n+1)
      (fun w=>prefixOperator observationMeasure r (orderedDg t (tilt R L w)) (extend (B w)) s) z =
    prefixOperator observationMeasure r (orderedDg t (tilt R L z))
      (extend (iteratedDeriv (n+1) B z)) s +
      (n+1:ℝ) • prefixOperator observationMeasure r (orderedDg 0 (-(R^2/L)))
        (extend (iteratedDeriv n B z)) s := by
  let K₀ := fixedPrefix r (orderedDg (ι:=ι) t (tilt R L z)) (ColdStartV13.V13GainCOrderedPhysical.ordered_dg_meas _ _)
    (ordered_dg_mass t (tilt R L z) ht hθ).1 s
  let K₁ := fixedPrefix r (orderedDg (ι:=ι) 0 (-(R^2/L))) (ColdStartV13.V13GainCOrderedPhysical.ordered_dg_meas _ _)
    (signed_slope_derivative_mass R L).1 s
  have he : (fun w=>prefixOperator observationMeasure r (orderedDg t (tilt R L w)) (extend (B w)) s)
      = (K₀ ∘ B)+(fun w=>(w-z) • (K₁ ∘ B) w) := by
    funext w
    exact angle_comp_eq r R L t z w s (B w)
      (ordered_dg_mass t (tilt R L z) ht hθ).1 (signed_slope_derivative_mass R L).1
  have hg : ContDiffAt ℝ (n+1:ℕ) (fun w=>(w-z) • (K₁ ∘ B) w) z := by
    have hh : ContDiffAt ℝ (n+1:ℕ) (fun w:ℝ=>w-z) z :=
      (contDiff_id.sub contDiff_const).contDiffAt
    exact hh.smul (K₁.contDiff.comp_contDiffAt z hB)
  rw [he,iteratedDeriv_add (K₀.contDiff.comp_contDiffAt z hB) hg,
    iteratedDeriv_linear K₀ B (n+1) z hB,
    iteratedDeriv_shift_smul _ _ _ (K₁.contDiff.comp_contDiffAt z hB),
    iteratedDeriv_linear K₁ B n z (hB.of_le (by exact_mod_cast Nat.le_succ n))]
  rfl

#print axioms signed_prefix_angular_jet
end
end ColdStartV13.V13AngularPrefixJets

