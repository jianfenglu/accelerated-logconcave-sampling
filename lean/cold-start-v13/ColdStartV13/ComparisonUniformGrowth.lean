import ColdStartV13.StandardAxiomAudit
import ColdStartV13.ComparisonSlopeKernel
import ColdStartV13.VisitRankOneGaussian

/-! A uniform finite-dimensional growth bound over the physical
length interval. In particular no inverse-length moment is required
for the scaled force defect. -/
namespace ColdStartV13.ComparisonUniformGrowth
open MeasureTheory ProbabilityTheory Set Filter Metric
open ColdStartV13.ComparisonLengthContinuous ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitArrayConditioning
open ColdStartV13.PhysicalLengthReplay ColdStartV13.RandomLengthDisintegration
open ColdStartV13.ComparisonMomentStep ColdStartV13.VisitRankOneGaussian
open scoped ENNReal
noncomputable section
variable {p H d : ℕ}

theorem projectedAt_smul (s a : ℝ) (z : Input p H d) :
    projectedAt s (a • z) = a • projectedAt s z := by
  unfold projectedAt
  rw [Prod.smul_mk]
  congr 1
  rw [Prod.smul_mk]
  congr 1
  unfold replaceProjection
  simp only [Prod.smul_fst,map_smul,smul_add,← smul_sub]

theorem projectedAt_uniform_growth :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0:ℝ) (1/16), ∀ z : Input p H d,
      ‖projectedAt s z‖ ≤ C*‖z‖ := by
  let K : Set (ℝ×Input p H d) := Icc (0:ℝ) (1/16) ×ˢ sphere 0 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_sphere ..)
  obtain ⟨D,hD⟩ := hK.bddAbove_image (projectedAt_continuous.norm.continuousOn)
  refine ⟨max 0 D,le_max_left _ _,fun s hs z => ?_⟩
  by_cases hz : z=0
  · subst z
    have e : projectedAt s (0 : Input p H d) = 0 := by
      simpa only [zero_smul] using (projectedAt_smul s 0 (0 : Input p H d))
    simp [e]
  · let y := ‖z‖⁻¹ • z
    have hy : ‖y‖ = 1 := by
      dsimp [y]
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    have hyK : (s,y) ∈ K := ⟨hs,mem_sphere_zero_iff_norm.mpr hy⟩
    have hb : ‖projectedAt s y‖ ≤ max 0 D :=
      (hD (Set.mem_image_of_mem _ hyK)).trans (le_max_right _ _)
    have hzy : z = ‖z‖ • y := by
      unfold y
      rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),one_smul]
    calc
      ‖projectedAt s z‖ = ‖z‖*‖projectedAt s y‖ := by
        rw [hzy,projectedAt_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),← hzy]
      _ ≤ max 0 D*‖z‖ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

variable {q L : ℝ}

theorem scaledDefect_uniform_growth (F : Frame p q L (Space d)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0:ℝ) (1/16), ∀ z : Input p (n+1) d,
      ‖rawRead F n (projectedAt s z)‖ ≤ C*(1+‖z‖) := by
  obtain ⟨P,hP,hProj⟩ := projectedAt_uniform_growth (p:=p) (H:=n+1) (d:=d)
  obtain ⟨C,hC⟩ := rawRead_lipschitz F n
  let K := (C:ℝ)*P+‖rawRead F n 0‖
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K,hK,fun s hs z => ?_⟩
  have h := hC.dist_le_mul (projectedAt s z) 0
  rw [dist_eq_norm,dist_zero_right] at h
  have hp := (mul_le_mul_of_nonneg_left (hProj s hs z) C.coe_nonneg)
  have hc : ‖rawRead F n (projectedAt s z)‖ ≤
      ‖rawRead F n (projectedAt s z)-rawRead F n 0‖+‖rawRead F n 0‖ :=
    norm_le_norm_sub_add _ _
  refine hc.trans ((add_le_add (h.trans hp) le_rfl).trans ?_)
  unfold K
  nlinarith [mul_nonneg (norm_nonneg (rawRead F n 0)) (norm_nonneg z),
    mul_nonneg C.coe_nonneg hP]

theorem physical_uniform_growth (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0:ℝ) (1/16), ∀ z : Phase d×Innovation p n d,
      ‖physicalAtLength F n ξ (s,z)‖ ≤ C*(1+‖z‖) := by
  obtain ⟨K,hK,hRaw⟩ := scaledDefect_uniform_growth F n
  let r := (Real.sqrt (1+ξ))⁻¹
  let C := (K+3)+abs r * (K+1+Real.sqrt ξ)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,fun s hs z => ?_⟩
  let b := s/2
  let x := z.1.1
  let p0 := z.1.2
  let z0 := z.2.2.1
  let z1 := z.2.2.2
  let I : Input p (n+1) d := (z.1,z.2.1)
  let W := impulseAtLength F n s I
  have hb0 : 0 ≤ b := div_nonneg hs.1 (by norm_num)
  have hb : |b| ≤ 1 := by rw [abs_of_nonneg hb0]; dsimp [b]; linarith only [hs.2]
  have hI : ‖I‖ ≤ ‖z‖ := by
    change max ‖z.1‖ ‖z.2.1‖ ≤ max ‖z.1‖ (max ‖z.2.1‖ ‖z.2.2‖)
    exact max_le_max le_rfl (le_max_left _ _)
  have hx : ‖x‖ ≤ ‖z‖ := (le_max_left _ _).trans (le_max_left _ _)
  have hp : ‖p0‖ ≤ ‖z‖ := (le_max_right _ _).trans (le_max_left _ _)
  have hz0 : ‖z0‖ ≤ ‖z‖ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hz1 : ‖z1‖ ≤ ‖z‖ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hbsmul (y : Space d) : ‖b • y‖ ≤ ‖y‖ := by
    rw [norm_smul,Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) hb
  have hW : ‖W‖ ≤ (K+1)*(1+‖z‖) := by
    change ‖p0 - b • rawRead F n (projectedAt s I)‖ ≤ _
    refine (norm_sub_le _ _).trans ((add_le_add hp ((hbsmul _).trans
      ((hRaw s hs I).trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) hI) hK)))).trans ?_)
    ring_nf
    linarith
  change max ‖x+b • W+b • z0‖ ‖r • (W+Real.sqrt ξ • z1)‖ ≤ _
  apply max_le
  · refine (norm_add_le _ _).trans (((add_le_add (norm_add_le _ _) le_rfl).trans
      (add_le_add (add_le_add hx ((hbsmul _).trans hW)) ((hbsmul _).trans hz0))).trans ?_)
    unfold C
    nlinarith [mul_nonneg (show 0 ≤ abs r * (K+1+Real.sqrt ξ) by positivity) (show 0 ≤ 1+‖z‖ by positivity)]
  · rw [norm_smul,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg r)).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    have hh := mul_le_mul_of_nonneg_left hz1 (Real.sqrt_nonneg ξ)
    refine (mul_le_mul_of_nonneg_left (add_le_add hW hh) (abs_nonneg r)).trans ?_
    unfold C
    nlinarith [mul_nonneg (abs_nonneg r) (Real.sqrt_nonneg ξ),
      mul_nonneg (show 0 ≤ K+3 by positivity) (show 0 ≤ 1+‖z‖ by positivity)]

end
end ColdStartV13.ComparisonUniformGrowth

#assert_standard_axioms ColdStartV13.ComparisonUniformGrowth.physical_uniform_growth
#print axioms ColdStartV13.ComparisonUniformGrowth.physical_uniform_growth
