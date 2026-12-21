import ColdStartV13.ConditionalQuantileLift

/-! # Invertible smooth triangular extension by a scalar fiber -/
namespace ColdStartV13.ConditionalQuantileHomeomorph
set_option maxHeartbeats 600000

open MeasureTheory ProbabilityTheory Set Filter Function
open ColdStartV13.PositiveQuantile ColdStartV13.ParametricQuantile
open ColdStartV13.ConditionalQuantileLift
open scoped ENNReal ProbabilityTheory

noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H]

theorem extend_homeomorph {f g : H → ℝ → ℝ} (hf : PositiveFiber f)
    (hg : PositiveFiber g) (hfm : Measurable (uncurry f))
    (hgm : Measurable (uncurry g)) (hfc : ContDiff ℝ 1 (cum f))
    (hgc : ContDiff ℝ 1 (cum g))
    (P : H ≃ₜ H) (hP : ContDiff ℝ 1 (P : H → H)) (hPi : ContDiff ℝ 1 (P.symm : H → H))
    {μ ν : Measure H} [SFinite μ] [SFinite ν] (hmap : μ.map P = ν) :
    ∃ T : H × ℝ ≃ₜ H × ℝ, ContDiff ℝ 1 (T : H × ℝ → H × ℝ) ∧
      ContDiff ℝ 1 (T.symm : H × ℝ → H × ℝ) ∧
      (μ ⊗ₘ densityKernel f).map T = ν ⊗ₘ densityKernel g ∧
      (∀ p : H × ℝ, (T p).1 = P p.1) ∧
      ∀ p : H × ℝ, 0 < deriv (fun t => (T (p.1,t)).2) p.2 := by
  let gh := fun x => g (P x)
  let fh := fun x => f (P.symm x)
  let hg' : PositiveFiber gh :=
    ⟨fun x => hg.integrable (P x),fun x => hg.continuous (P x),
      fun x => hg.positive (P x),fun x => hg.mass (P x)⟩
  let hf' : PositiveFiber fh :=
    ⟨fun x => hf.integrable (P.symm x),fun x => hf.continuous (P.symm x),
      fun x => hf.positive (P.symm x),fun x => hf.mass (P.symm x)⟩
  let T := fun p : H × ℝ => (P p.1,fiberQuantile hf hg' p)
  let R := fun p : H × ℝ => (P.symm p.1,fiberQuantile hg hf' p)
  obtain ⟨hT,hTmap⟩ := contDiff_and_map_lift hf hg hfm hgm hfc hgc hP hmap
  change ContDiff ℝ 1 T at hT
  have hfi : ContDiff ℝ 1 (cum fh) := hfc.comp ((hPi.comp contDiff_fst).prodMk contDiff_snd)
  have hR : ContDiff ℝ 1 R :=
    (hPi.comp contDiff_fst).prodMk (contDiff_fiberQuantile hg hf' hgc hfi)
  have hL (p : H × ℝ) : R (T p) = p := by
    apply Prod.ext
    · exact P.symm_apply_apply _
    · have h := matching hg hf' (T p)
      change cumulative (f (P.symm (P p.1))) ((R (T p)).2) =
        cumulative (g (P p.1)) ((T p).2) at h
      rw [P.symm_apply_apply] at h
      have h' := matching hf hg' p
      change cumulative (g (P p.1)) ((T p).2) = cumulative (f p.1) p.2 at h'
      rw [h'] at h
      exact (cumulative_strictMono (hf.integrable p.1) (hf.continuous p.1)
        (hf.positive p.1)).injective h
  have hR' (p : H × ℝ) : T (R p) = p := by
    apply Prod.ext
    · exact P.apply_symm_apply _
    · have h := matching hf hg' (R p)
      change cumulative (g (P (P.symm p.1))) ((T (R p)).2) =
        cumulative (f (P.symm p.1)) ((R p).2) at h
      rw [P.apply_symm_apply] at h
      have h' := matching hg hf' p
      change cumulative (f (P.symm p.1)) ((R p).2) = cumulative (g p.1) p.2 at h'
      rw [h'] at h
      exact (cumulative_strictMono (hg.integrable p.1) (hg.continuous p.1)
        (hg.positive p.1)).injective h
  let T' : H × ℝ ≃ₜ H × ℝ :=
    ⟨⟨T,R,hL,hR'⟩,hT.continuous,hR.continuous⟩
  refine ⟨T',hT,hR,hTmap,fun p => rfl,?_⟩
  intro p
  change 0 < deriv (fun t => fiberQuantile hf hg' (p.1,t)) p.2
  have h := rearrange_derivative (hf.integrable p.1) (hf.continuous p.1) (hf.positive p.1)
    (hf.mass p.1) (hg'.integrable p.1) (hg'.continuous p.1) (hg'.positive p.1) (hg'.mass p.1) p.2
  rw [show (fun t => fiberQuantile hf hg' (p.1,t)) =
    (rearrange (hf.integrable p.1) (hf.continuous p.1) (hf.positive p.1) (hf.mass p.1)
      (hg'.integrable p.1) (hg'.continuous p.1) (hg'.positive p.1) (hg'.mass p.1) : ℝ → ℝ) from rfl,
    h.deriv]
  exact div_pos (hf.positive _ _) (hg'.positive _ _)

end
end ColdStartV13.ConditionalQuantileHomeomorph
