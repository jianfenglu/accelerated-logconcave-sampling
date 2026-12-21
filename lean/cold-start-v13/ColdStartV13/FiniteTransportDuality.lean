/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license (docs/reuse/tauceti/LICENSE).
Adapted from TauCeti/MeasureTheory/OptimalTransport/Finite/Duality.lean,
commit 8da081f38942c3b2b4930ac863f772106d6ef9d8. See the scoped provenance note.
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Sion

/-!
# Finite transport duality for arbitrary real probability weights

This small Sion minimax development works directly on real arrays, avoiding a
dependency on an upstream specialized PMF transport matrix and dual attainment.
-/
namespace ColdStartV13.FiniteTransportDuality
open Set
open scoped BigOperators
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {μ : ι → ℝ} {ν : κ → ℝ} {f : ι × κ → ℝ}

def RealPlans (μ : ι → ℝ) (ν : κ → ℝ) : Set (ι × κ → ℝ) :=
  {f | (∀ i j, 0 ≤ f (i,j)) ∧ (∀ i, ∑ j, f (i,j) = μ i) ∧
    (∀ j, ∑ i, f (i,j) = ν j)}

def costFun (c f : ι × κ → ℝ) : ℝ := ∑ q, c q * f q

def dualValue (μ : ι → ℝ) (ν : κ → ℝ) (φ : ι → ℝ) (ψ : κ → ℝ) : ℝ :=
  (∑ i, μ i * φ i) + ∑ j, ν j * ψ j

private def simplex : Set (ι × κ → ℝ) :=
  {f | (∀ q, 0 ≤ f q) ∧ ∑ q, f q = 1}

private theorem simplex_convex : Convex ℝ (simplex : Set (ι × κ → ℝ)) := by
  intro f hf g hg a b ha hb hab
  refine ⟨fun q => add_nonneg (mul_nonneg ha (hf.1 q)) (mul_nonneg hb (hg.1 q)), ?_⟩
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hf.2, hg.2, mul_one] using hab

private theorem simplex_compact : IsCompact (simplex : Set (ι × κ → ℝ)) := by
  refine (isCompact_Icc (a := (0 : ι × κ → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · have he : (simplex : Set (ι × κ → ℝ)) =
        (⋂ q, {f | 0 ≤ f q}) ∩ {f | ∑ q, f q = 1} := by
      ext f
      simp [simplex]
    rw [he]
    exact (isClosed_iInter fun q => isClosed_le continuous_const (continuous_apply q)).inter
      (isClosed_eq (continuous_finsetSum _ fun q _ => continuous_apply q) continuous_const)
  · intro f hf
    refine ⟨hf.1, fun q => ?_⟩
    change f q ≤ 1
    rw [← hf.2]
    exact Finset.single_le_sum (fun i _ => hf.1 i) (Finset.mem_univ q)

private theorem realPlans_nonempty (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j)
    (hp : ∑ i, μ i = 1) (hq : ∑ j, ν j = 1) : (RealPlans μ ν).Nonempty := by
  refine ⟨fun ij => μ ij.1 * ν ij.2, fun i j => mul_nonneg (hμ i) (hν j), ?_, ?_⟩
  · intro i
    simp [← Finset.mul_sum, hq]
  · intro j
    simp [← Finset.sum_mul, hp]

private theorem realPlans_subset_stdSimplex (hp : ∑ i, μ i = 1) :
    RealPlans μ ν ⊆ simplex := fun f hf => by
  refine ⟨fun ij => hf.1 ij.1 ij.2, ?_⟩
  rw [Fintype.sum_prod_type]
  simpa only [hf.2.1] using hp

private theorem realPlans_closed : IsClosed (RealPlans μ ν) := by
  have h : RealPlans μ ν = (⋂ (i : ι) (j : κ), {f | 0 ≤ f (i,j)}) ∩
      (⋂ (i : ι), {f | ∑ j, f (i,j) = μ i}) ∩
      (⋂ (j : κ), {f | ∑ i, f (i,j) = ν j}) := by
    ext f
    simp [RealPlans, and_assoc]
  rw [h]
  exact ((isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_le continuous_const (continuous_apply (i,j))).inter
    (isClosed_iInter fun i => isClosed_eq
      (continuous_finsetSum _ fun j _ => continuous_apply (i,j)) continuous_const)).inter
    (isClosed_iInter fun j => isClosed_eq
      (continuous_finsetSum _ fun i _ => continuous_apply (i,j)) continuous_const)

private theorem realPlans_isCompact (hp : ∑ i, μ i = 1) : IsCompact (RealPlans μ ν) :=
  (simplex_compact (ι := ι) (κ := κ)).of_isClosed_subset realPlans_closed (realPlans_subset_stdSimplex hp)


private theorem sum_fst_mul (φ : ι → ℝ) (f : ι × κ → ℝ) :
    ∑ q, φ q.1 * f q = ∑ i, φ i * ∑ j, f (i, j) := by
  rw [Fintype.sum_prod_type]
  simp [Finset.mul_sum]

private theorem sum_snd_mul (ψ : κ → ℝ) (f : ι × κ → ℝ) :
    ∑ q, ψ q.2 * f q = ∑ j, ψ j * ∑ i, f (i, j) := by
  rw [Fintype.sum_prod_type_right]
  simp [Finset.mul_sum]

private theorem sum_gap_mul (c : ι × κ → ℝ) (φ : ι → ℝ) (ψ : κ → ℝ) (f : ι × κ → ℝ) :
    ∑ q, (c q - φ q.1 - ψ q.2) * f q
      = costFun c f - (∑ i, φ i * ∑ j, f (i, j)) - ∑ j, ψ j * ∑ i, f (i, j) := by
  simp only [sub_mul, Finset.sum_sub_distrib, sum_fst_mul, sum_snd_mul, costFun]
/-- The Lagrangian of the finite transport problem: the cost of the plan corrected by the two
marginal constraints, written so that the plan enters linearly through the pointwise gap. -/
private def lagrangian (c : ι × κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ) (f : ι × κ → ℝ)
    (p : (ι → ℝ) × (κ → ℝ)) : ℝ :=
  ∑ q, (c q - p.1 q.1 - p.2 q.2) * f q + dualValue μ ν p.1 p.2

private theorem lagrangian_eq (c : ι × κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ) (f : ι × κ → ℝ)
    (p : (ι → ℝ) × (κ → ℝ)) :
    lagrangian c μ ν f p = costFun c f + (∑ i, p.1 i * (μ i - ∑ j, f (i, j)))
      + ∑ j, p.2 j * (ν j - ∑ i, f (i, j)) := by
  rw [lagrangian, sum_gap_mul, dualValue]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_comm]
  ring

private theorem lagrangian_affine_left (c : ι × κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ)
    (f f' : ι × κ → ℝ) (p : (ι → ℝ) × (κ → ℝ)) (a b : ℝ) (hab : a + b = 1) :
    lagrangian c μ ν (a • f + b • f') p
      = a • lagrangian c μ ν f p + b • lagrangian c μ ν f' p := by
  simp only [lagrangian, smul_eq_mul]
  have hterm : ∀ q,
      (c q - p.1 q.1 - p.2 q.2) * ((a • f + b • f') q)
        = a * ((c q - p.1 q.1 - p.2 q.2) * f q)
          + b * ((c q - p.1 q.1 - p.2 q.2) * f' q) := by
    intro q
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun q _ ↦ hterm q,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  obtain rfl : a = 1 - b := by linarith
  ring

private theorem lagrangian_affine_right (c : ι × κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ) (f : ι × κ → ℝ)
    (p p' : (ι → ℝ) × (κ → ℝ)) (a b : ℝ) (hab : a + b = 1) :
    lagrangian c μ ν f (a • p + b • p')
      = a • lagrangian c μ ν f p + b • lagrangian c μ ν f p' := by
  rw [lagrangian_eq, lagrangian_eq, lagrangian_eq]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have hfst : ∀ i,
      (a * p.1 i + b * p'.1 i) * (μ i - ∑ j, f (i, j))
        = a * (p.1 i * (μ i - ∑ j, f (i, j)))
          + b * (p'.1 i * (μ i - ∑ j, f (i, j))) := by
    intro i
    ring
  have hsnd : ∀ j,
      (a * p.2 j + b * p'.2 j) * (ν j - ∑ i, f (i, j))
        = a * (p.2 j * (ν j - ∑ i, f (i, j)))
          + b * (p'.2 j * (ν j - ∑ i, f (i, j))) := by
    intro j
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hfst i,
    Finset.sum_congr rfl fun j _ ↦ hsnd j,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]
  obtain rfl : a = 1 - b := by linarith
  ring

private theorem continuous_lagrangian_left (c : ι × κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ)
    (p : (ι → ℝ) × (κ → ℝ)) : Continuous fun f ↦ lagrangian c μ ν f p := by
  simp only [lagrangian]
  exact (continuous_finsetSum _ fun q _ ↦ continuous_const.mul (continuous_apply q)).add
    continuous_const

private theorem continuous_lagrangian_right (c : ι × κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ)
    (f : ι × κ → ℝ) : Continuous fun p : (ι → ℝ) × (κ → ℝ) ↦ lagrangian c μ ν f p := by
  simp only [lagrangian, dualValue]
  refine (continuous_finsetSum _ fun q _ ↦ ?_).add ((continuous_finsetSum _ fun i _ ↦
    continuous_const.mul ((continuous_apply i).comp continuous_fst)).add
    (continuous_finsetSum _ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp continuous_snd)))
  exact ((continuous_const.sub ((continuous_apply q.1).comp continuous_fst)).sub
    ((continuous_apply q.2).comp continuous_snd)).mul continuous_const

private theorem iSup_lagrangian_of_mem (c : ι × κ → ℝ) (hf : f ∈ RealPlans μ ν) :
    ⨆ p : (ι → ℝ) × (κ → ℝ), ((lagrangian c μ ν f p : ℝ) : EReal)
      = ((costFun c f : ℝ) : EReal) := by
  have hconst : ∀ p : (ι → ℝ) × (κ → ℝ), lagrangian c μ ν f p = costFun c f := fun p ↦ by
    rw [lagrangian_eq]
    simp [hf.2.1, hf.2.2]
  simp only [hconst]
  exact iSup_const

private theorem iSup_lagrangian_of_notMem (c : ι × κ → ℝ) (hf : f ∈ simplex)
    (hnot : f ∉ RealPlans μ ν) :
    ⨆ p : (ι → ℝ) × (κ → ℝ), ((lagrangian c μ ν f p : ℝ) : EReal) = ⊤ := by
  classical
  refine (EReal.eq_top_iff_forall_lt _).2 fun y ↦ ?_
  suffices h : ∃ p : (ι → ℝ) × (κ → ℝ), y < lagrangian c μ ν f p by
    obtain ⟨p, hp⟩ := h
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hp)
      (le_iSup (fun p ↦ ((lagrangian c μ ν f p : ℝ) : EReal)) p)

  by_cases hrow : ∀ i, ∑ j, f (i, j) = μ i
  · obtain ⟨j₀, hj₀⟩ := not_forall.1 fun hcol ↦ hnot ⟨fun i j => hf.1 (i,j), hrow, hcol⟩
    have hd : ν j₀ - ∑ i, f (i, j₀) ≠ 0 := sub_ne_zero.2 (Ne.symm hj₀)
    refine ⟨(fun _ ↦ 0, fun j ↦ if j = j₀ then
      (y + 1 - costFun c f) / (ν j₀ - ∑ i, f (i, j₀)) else 0), ?_⟩
    rw [lagrangian_eq]
    have hz : ∑ i, (0 : ℝ) * (μ i - ∑ j, f (i, j)) = 0 := by simp
    have hs : ∀ t : ℝ, ∑ j, (if j = j₀ then t else 0) * (ν j - ∑ i, f (i, j))
        = t * (ν j₀ - ∑ i, f (i, j₀)) := fun t ↦ by
      simp [ite_mul, Finset.sum_ite_eq']
    rw [hz, hs, add_zero, div_mul_eq_mul_div, mul_div_assoc, div_self hd, mul_one]
    linarith
  · obtain ⟨i₀, hi₀⟩ := not_forall.1 hrow
    have hd : μ i₀ - ∑ j, f (i₀, j) ≠ 0 := sub_ne_zero.2 (Ne.symm hi₀)
    refine ⟨(fun i ↦ if i = i₀ then
      (y + 1 - costFun c f) / (μ i₀ - ∑ j, f (i₀, j)) else 0, fun _ ↦ 0), ?_⟩
    rw [lagrangian_eq]
    have hz : ∑ j, (0 : ℝ) * (ν j - ∑ i, f (i, j)) = 0 := by simp
    have hs : ∀ t : ℝ, ∑ i, (if i = i₀ then t else 0) * (μ i - ∑ j, f (i, j))
        = t * (μ i₀ - ∑ j, f (i₀, j)) := fun t ↦ by
      simp [ite_mul, Finset.sum_ite_eq']
    rw [hz, hs, add_zero, div_mul_eq_mul_div, mul_div_assoc, div_self hd, mul_one]
    linarith

private theorem iInf_lagrangian (c : ι × κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ)
    (p : (ι → ℝ) × (κ → ℝ)) (q₀ : ι × κ)
    (hq₀ : ∀ q, c q₀ - p.1 q₀.1 - p.2 q₀.2 ≤ c q - p.1 q.1 - p.2 q.2) :
    ⨅ f ∈ simplex, ((lagrangian c μ ν f p : ℝ) : EReal)
      = ((dualValue μ ν p.1 p.2 + (c q₀ - p.1 q₀.1 - p.2 q₀.2) : ℝ) : EReal) := by
  classical
  refine le_antisymm ?_ (le_iInf₂ fun f hf ↦ ?_)
  · have hmem : (fun q ↦ if q = q₀ then (1 : ℝ) else 0) ∈ simplex := by
      refine ⟨fun q ↦ by positivity, ?_⟩
      simp
    refine (biInf_le _ hmem).trans (le_of_eq ?_)
    rw [EReal.coe_eq_coe_iff, lagrangian, Finset.sum_eq_single q₀ (fun b _ hb ↦ by simp [hb])
      (by simp)]
    simp [add_comm]
  · rw [EReal.coe_le_coe_iff, lagrangian]
    have hcalc : c q₀ - p.1 q₀.1 - p.2 q₀.2 ≤ ∑ q, (c q - p.1 q.1 - p.2 q.2) * f q :=
      calc c q₀ - p.1 q₀.1 - p.2 q₀.2
          = ∑ q, (c q₀ - p.1 q₀.1 - p.2 q₀.2) * f q := by
            rw [← Finset.mul_sum, hf.2, mul_one]
        _ ≤ ∑ q, (c q - p.1 q.1 - p.2 q.2) * f q :=
            Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right (hq₀ q) (hf.1 q)
    linarith


private theorem lagrangian_minimax (c : ι × κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ)
    (hne : (simplex : Set (ι × κ → ℝ)).Nonempty) :
    (⨅ f ∈ simplex, ⨆ p : (ι → ℝ) × (κ → ℝ), (lagrangian c μ ν f p : EReal)) =
      ⨆ p : (ι → ℝ) × (κ → ℝ), ⨅ f ∈ simplex, (lagrangian c μ ν f p : EReal) := by
  have key : (⨅ f ∈ simplex, ⨆ p ∈ (Set.univ : Set ((ι → ℝ) × (κ → ℝ))),
        (lagrangian c μ ν f p : EReal))
      = ⨆ p ∈ (Set.univ : Set ((ι → ℝ) × (κ → ℝ))), ⨅ f ∈ simplex,
        (lagrangian c μ ν f p : EReal) := by
    refine Sion.minimax' hne (simplex_convex) simplex_compact
      (fun p _ => ?_) (fun p _ => ?_) convex_univ (fun f _ => ?_) (fun f _ => ?_)
    · exact (continuous_coe_real_ereal.comp
        (continuous_lagrangian_left c μ ν p)).lowerSemicontinuous.lowerSemicontinuousOn _
    · have h : ConvexOn ℝ (simplex) (fun f => lagrangian c μ ν f p) :=
        ⟨simplex_convex, fun x _ y _ a b _ _ hab =>
          (lagrangian_affine_left c μ ν x y p a b hab).le⟩
      exact h.quasiconvexOn.monotone_comp (g := Real.toEReal) EReal.coe_strictMono.monotone
    · exact (continuous_coe_real_ereal.comp
        (continuous_lagrangian_right c μ ν f)).upperSemicontinuous.upperSemicontinuousOn _
    · have h : ConcaveOn ℝ Set.univ (fun p => lagrangian c μ ν f p) :=
        ⟨convex_univ, fun x _ y _ a b _ _ hab =>
          (lagrangian_affine_right c μ ν f x y a b hab).ge⟩
      exact h.quasiconcaveOn.monotone_comp (g := Real.toEReal) EReal.coe_strictMono.monotone
  simpa only [iSup_univ] using key

theorem weakDuality (c : ι × κ → ℝ) {φ : ι → ℝ} {ψ : κ → ℝ}
    (hf : f ∈ RealPlans μ ν) (hfeas : ∀ i j, φ i + ψ j ≤ c (i,j)) :
    dualValue μ ν φ ψ ≤ costFun c f := by
  have hgap : 0 ≤ ∑ q, (c q - φ q.1 - ψ q.2) * f q :=
    Finset.sum_nonneg fun q _ => mul_nonneg (by linarith only [hfeas q.1 q.2]) (hf.1 q.1 q.2)
  rw [sum_gap_mul] at hgap
  simp only [hf.2.1, hf.2.2, dualValue] at *
  simp only [mul_comm (φ _) (μ _), mul_comm (ψ _) (ν _)] at hgap
  linarith only [hgap]

/-- The finite primal minimum is attained. For every positive error there are
feasible real potentials within that error; no rational-weight hypothesis. -/
theorem exists_optimal_and_approximateDual (c : ι × κ → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j)
    (hp : ∑ i, μ i = 1) (hq : ∑ j, ν j = 1) :
    ∃ A ∈ RealPlans μ ν, (∀ B ∈ RealPlans μ ν, costFun c A ≤ costFun c B) ∧
      ∀ ε : ℝ, 0 < ε → ∃ (φ : ι → ℝ) (ψ : κ → ℝ),
        (∀ i j, φ i + ψ j ≤ c (i,j)) ∧ costFun c A < dualValue μ ν φ ψ + ε := by
  classical
  have hne := realPlans_nonempty hμ hν hp hq
  have hc : Continuous (costFun c) :=
    continuous_finsetSum _ fun q _ => continuous_const.mul (continuous_apply q)
  obtain ⟨A, hA, hAmin⟩ := (realPlans_isCompact (ν := ν) hp).exists_isMinOn
    hne hc.continuousOn
  have hmin : ∀ B ∈ RealPlans μ ν, costFun c A ≤ costFun c B := isMinOn_iff.mp hAmin
  refine ⟨A, hA, hmin, fun ε hε => ?_⟩
  have : Nonempty (ι × κ) := by
    by_contra! h
    have := h
    have hsum := (realPlans_subset_stdSimplex hp hA).2
    simp at hsum
  have h1 : (costFun c A : EReal) ≤ ⨅ f ∈ simplex,
      ⨆ p : (ι → ℝ) × (κ → ℝ), (lagrangian c μ ν f p : EReal) := by
    refine le_iInf₂ fun B hB => ?_
    by_cases hmem : B ∈ RealPlans μ ν
    · rw [iSup_lagrangian_of_mem c hmem, EReal.coe_le_coe_iff]
      exact hmin B hmem
    · rw [iSup_lagrangian_of_notMem c hB hmem]
      exact le_top
  rw [lagrangian_minimax c μ ν (hne.mono (realPlans_subset_stdSimplex hp))] at h1
  have h2 := lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (sub_lt_self (costFun c A) hε)) h1
  obtain ⟨p, hP⟩ := lt_iSup_iff.mp h2
  obtain ⟨q₀, hq₀⟩ := Finite.exists_min fun q : ι × κ => c q - p.1 q.1 - p.2 q.2
  rw [iInf_lagrangian c μ ν p q₀ hq₀, EReal.coe_lt_coe_iff] at hP
  let d := c q₀ - p.1 q₀.1 - p.2 q₀.2
  refine ⟨fun i => p.1 i + d, p.2, fun i j => ?_, ?_⟩
  · dsimp [d]
    linarith only [hq₀ (i,j)]
  · have heq : dualValue μ ν (fun i => p.1 i + d) p.2 = dualValue μ ν p.1 p.2 + d := by
      simp only [dualValue, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp, one_mul]
      ring
    rw [heq]
    exact sub_lt_iff_lt_add.mp hP

/-- Exact primal/dual value equality, expressed with an extended-real
supremum to avoid an extra bounded-value side condition. -/
theorem finiteTransportDuality (c : ι × κ → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j)
    (hp : ∑ i, μ i = 1) (hq : ∑ j, ν j = 1) :
    (⨅ A : RealPlans μ ν, (costFun c A.1 : EReal)) =
      ⨆ p : {p : (ι → ℝ) × (κ → ℝ) // ∀ i j, p.1 i + p.2 j ≤ c (i,j)},
        (dualValue μ ν p.1.1 p.1.2 : EReal) := by
  obtain ⟨A, hA, hmin, happ⟩ := exists_optimal_and_approximateDual c hμ hν hp hq
  have hv : (⨅ A : RealPlans μ ν, (costFun c A.1 : EReal)) = ((costFun c A : ℝ) : EReal) :=
    le_antisymm (iInf_le (fun B : RealPlans μ ν => (costFun c B.1 : EReal)) ⟨A,hA⟩) (le_iInf fun B => EReal.coe_le_coe_iff.mpr (hmin B.1 B.2))
  rw [hv]
  refine le_antisymm ?_ (iSup_le fun p => EReal.coe_le_coe_iff.mpr (weakDuality c hA p.2))
  by_contra! h
  obtain ⟨r, hr₁, hr₂⟩ := EReal.exists_between_coe_real h
  obtain ⟨φ, ψ, hfeas, hh⟩ := happ (costFun c A - r) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr₂))
  have hv := le_iSup (fun p : {p : (ι → ℝ) × (κ → ℝ) // ∀ i j, p.1 i + p.2 j ≤ c (i,j)} =>
      (dualValue μ ν p.1.1 p.1.2 : EReal)) ⟨(φ,ψ),hfeas⟩
  have hlt := EReal.coe_lt_coe_iff.mp (hv.trans_lt hr₁)
  linarith only [hh, hlt]

end
end ColdStartV13.FiniteTransportDuality
