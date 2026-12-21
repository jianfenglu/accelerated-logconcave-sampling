import ColdStartV13.InitialForceLpDerivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! One-sided differentiability in L² at the initial half-axis endpoints.
Only interior first derivative bounds are used to dominate closed-
interval secants. No higher derivative or boundary moment is assumed. -/
namespace ColdStartV13.InitialForceEndpointL2
open Set Filter Function MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology ENNReal
open ColdStartV13.ClockSliceL2
open ColdStartV13.InitialAxisL2Fit ColdStartV13.InitialAxisOriginalProfile ColdStartV13.InitialAxisParameter
open ColdStartV13.InitialForceLpDerivative
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing

noncomputable section

/-- Both one-sided neighborhoods really approach the point. -/
private theorem punctured_closed_unit_neBot {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    NeBot (𝓝[Icc (0:ℝ) 1 \ {t}] t) := by
  by_cases h : t<1
  · refine (left_nhdsWithin_Ioo_neBot h).mono (nhdsWithin_mono t fun v hv => ?_)
    exact ⟨⟨ht.1.trans hv.1.le,hv.2.le⟩,by simpa only [mem_singleton_iff] using hv.1.ne'⟩
  · have he : t=1 := le_antisymm ht.2 (le_of_not_gt h)
    subst t
    refine (right_nhdsWithin_Ioo_neBot (show (0:ℝ)<1 by norm_num)).mono
      (nhdsWithin_mono (1:ℝ) fun v hv => ?_)
    exact ⟨Ioo_subset_Icc_self hv,by simpa only [mem_singleton_iff] using hv.2.ne⟩

/-- One uses the open-interval derivative at the mean-value point,
not an a priori derivative bound at either secant endpoint. -/
private theorem closed_unit_norm_slope {q : ℝ→ℝ} {C : ℝ}
    (hcont : ContinuousOn q (Icc (0:ℝ) 1)) (hD : DifferentiableOn ℝ q (Ioo (0:ℝ) 1))
    (hb : ∀ s∈Ioo (0:ℝ) 1, ‖deriv q s‖≤C)
    {t u : ℝ} (ht : t∈Icc (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1) (hne : u≠t) :
    ‖slope q t u‖≤C := by
  have haux {a b : ℝ} (ha : a∈Icc (0:ℝ) 1) (hbb : b∈Icc (0:ℝ) 1) (h : a<b) :
      ‖slope q a b‖≤C := by
    have hc : Icc a b ⊆ Icc (0:ℝ) 1 := fun _ hx =>
      ⟨ha.1.trans hx.1,hx.2.trans hbb.2⟩
    have hd : Ioo a b ⊆ Ioo (0:ℝ) 1 := fun _ hx =>
      ⟨ha.1.trans_lt hx.1,hx.2.trans_le hbb.2⟩
    obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope' q h (hcont.mono hc) (hD.mono hd)
    rw [← he]
    exact hb s (hd hs)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [slope_comm]
    exact haux hu ht h
  · exact haux ht hu h

set_option maxHeartbeats 700000 in
/-- Closed-window Bochner derivative transfer for any given L²
representatives of the pointwise path. The bounding function is
only an L² envelope for the interior derivatives. -/
theorem canonical_closed_unit_L2_derivative {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (q : ℝ→Ω→ℝ) (P : ℝ→Lp ℝ 2 μ)
    (hP : ∀ v∈Icc (0:ℝ) 1, ⇑(P v)=ᵐ[μ] q v)
    (C : Ω→ℝ) (hC : MemLp C 2 μ)
    (hD : ∀ p,∀ v∈Icc (0:ℝ) 1,HasDerivAt (fun w=>q w p) (deriv (fun w=>q w p) v) v)
    (hDb : ∀ p,∀ v∈Ioo (0:ℝ) 1, ‖deriv (fun w=>q w p) v‖≤C p)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    ∃ hg : MemLp (fun p=>deriv (fun w=>q w p) t) 2 μ,
      HasDerivWithinAt P (hg.toLp (fun p=>deriv (fun w=>q w p) t)) (Icc (0:ℝ) 1) t := by
  classical
  let S := Icc (0:ℝ) 1
  let f := fun v => if v∈S then q v else 0
  let g := fun p => deriv (fun w=>q w p) t
  let l := 𝓝[S \ {t}] t
  have ht' : t∈S := ht
  let _ : NeBot l := punctured_closed_unit_neBot ht
  have hf (v : ℝ) : MemLp (f v) 2 μ := by
    by_cases hv : v∈S
    · simpa only [f,ite_eq_left hv] using MemLp.ae_eq (hP v hv) (Lp.memLp (P v))
    · simpa only [f,ite_eq_right hv] using (MemLp.zero : MemLp (0 : Ω→ℝ) 2 μ)
  have hS (v : ℝ) (hv : v∈S) : f v=q v := by simp only [f,ite_eq_left hv]
  have hWithin (p : Ω) : HasDerivWithinAt (fun v=>f v p) (g p) S t := by
    exact (hD p t ht).hasDerivWithinAt.congr_of_mem
      (fun v hv => congrFun (hS v hv) p) ht'
  have hsec (p : Ω) (v : ℝ) (hv : v∈S \ {t}) :
      ‖slope (fun w=>f w p) t v‖≤C p := by
    have hcont : ContinuousOn (fun w=>q w p) S :=
      fun w hw => (hD p w hw).continuousAt.continuousWithinAt
    have hDiff : DifferentiableOn ℝ (fun w=>q w p) (Ioo (0:ℝ) 1) :=
      fun w hw => (hD p w (Ioo_subset_Icc_self hw)).differentiableAt.differentiableWithinAt
    have h := closed_unit_norm_slope hcont hDiff (hDb p) ht hv.1 (by simpa using hv.2)
    simpa only [slope_def_module,hS t ht',hS v hv.1] using h
  have hsl (v : ℝ) : MemLp (fun p=>slope (fun w=>f w p) t v) 2 μ := by
    change MemLp ((v-t)⁻¹ • (f v-f t)) 2 μ
    exact ((hf v).sub (hf t)).const_smul _
  have hlim (p : Ω) : Tendsto (fun v=>slope (fun w=>f w p) t v) l (𝓝 (g p)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp (hWithin p)
  have hgM : AEStronglyMeasurable g μ := aestronglyMeasurable_of_tendsto_ae l
    (fun v => (hsl v).aestronglyMeasurable) (ae_of_all _ hlim)
  have hgb (p : Ω) : ‖g p‖≤C p := by
    apply le_of_tendsto (hlim p).norm
    filter_upwards [(self_mem_nhdsWithin : S \ {t}∈l)] with v hv
    exact hsec p v hv
  have hg : MemLp g 2 μ := hC.mono' hgM (ae_of_all _ hgb)
  have hCb : Integrable (fun p => (2*C p)^2) μ :=
    (memLp_two_iff_integrable_sq (hC.const_mul 2).aestronglyMeasurable).1 (hC.const_mul 2)
  have hbound : ∀ᶠ v in l, ∀ᵐ p ∂μ, ‖slope (fun w=>f w p) t v-g p‖^2 ≤ (2*C p)^2 := by
    filter_upwards [(self_mem_nhdsWithin : S \ {t}∈l)] with v hv
    exact ae_of_all _ fun p =>
      pow_le_pow_left₀ (norm_nonneg _) (((norm_sub_le _ _).trans
        (add_le_add (hsec p v hv) (hgb p))).trans_eq (by ring)) _
  refine ⟨hg,(toLp_hasDerivWithinAt_of_dominated_slope hf hg (fun p => (2*C p)^2)
    hCb hbound (ae_of_all _ hWithin)).congr_of_mem ?_ ht'⟩
  intro v hv
  apply Lp.ext
  exact (hP v hv).trans ((by simpa only [hS v hv] using (hf v).coeFn_toLp :
    ⇑((hf v).toLp (f v))=ᵐ[μ] q v).symm)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 750000 in
/-- The literal initial tested force on m×standard-Gaussian has its
actual pointwise derivative as the canonical one-sided L² derivative
at every closed-window time, in particular both endpoints. -/
theorem actual_initial_tested_force_L2_closed_derivative {U : V ι→ℝ} {κ a b e : ℝ}
    (hk : 1≤κ) (ha : 0<a) (ha1 : a≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x) (hb : 1/2<b) (he : 0<e)
    (A : ℝ→ℝ→V ι→V ι→V ι)
    (hAC : Continuous (fun p : Joint (V ι) => A p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hA₀ : ∀ θ y w,A 0 θ y w=w)
    (hDt : ∀ t∈Ioo (-b) b,∀ θ,|θ|≤e → ∀ y w,
      HasDerivAt (fun v=>A v θ y w)
       (-(1:ℝ) • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (1*Real.sqrt (1-t^2-θ^2)) (y+(1*t) • A t θ y w)) t)
    (u : V ι) (m : Measure (V ι)) [IsProbabilityMeasure m] (hm : MemLp (id : V ι→V ι) 2 m) :
    let Q := axisForceRead U a A (Prod.fst : V ι×V ι→V ι) Prod.snd
    let q := fun v p => inner ℝ (Q v p) u
    let μ := m.prod (stdGaussian (V ι))
    ∃ P : ℝ→Lp ℝ 2 μ,
      (∀ v∈Icc (0:ℝ) 1, ⇑(P v)=ᵐ[μ] q v) ∧
      ∀ v∈Icc (0:ℝ) 1, ∃ hd : MemLp (fun p=>deriv (fun s => q s p) v) 2 μ,
        HasDerivWithinAt P (hd.toLp (fun p=>deriv (fun s => q s p) v)) (Icc (0:ℝ) 1) v := by
  intro Q q μ
  obtain ⟨P,hRep,_⟩ := actual_initial_tested_force_L2_hasDerivAt hk ha ha1 hU hsc hLip
    x₀ hmode hb he A hAC hA₀ hDt u m hm
  obtain ⟨D,_,hE⟩ := initial_tested_time_has_envelope hk ha ha1 hU hsc hLip x₀ hmode
    hb he A hAC hA₀ hDt u
  let B := fun p : V ι×V ι => 2*(D+a*(‖p.1‖+‖p.2‖/2))
  let C := fun p : V ι×V ι => a*‖u‖*(‖p.2‖+B p+4*Fintype.card ι)
  have hx : MemLp (Prod.fst : V ι×V ι→V ι) 2 μ := hm.comp_fst _
  have hz : MemLp (Prod.snd : V ι×V ι→V ι) 2 μ := IsGaussian.memLp_two_id.comp_snd _
  have hB : MemLp B 2 μ := by
    have h' := ((memLp_const (μ:=μ) (p:=2) D).add
      ((hx.norm.add (hz.norm.const_smul ((2:ℝ)⁻¹))).const_smul a)).const_smul (2:ℝ)
    change MemLp (fun p : V ι×V ι => (2:ℝ) • (D+a • (‖p.1‖+(2:ℝ)⁻¹ • ‖p.2‖))) 2 μ at h'
    simpa only [B,smul_eq_mul,div_eq_mul_inv,mul_comm ((2:ℝ)⁻¹)] using h'
  have hC : MemLp C 2 μ := ((hz.norm.add hB).add (memLp_const _)).const_mul _
  have hDiff (p : V ι×V ι) (v : ℝ) (hv : v∈Icc (0:ℝ) 1) :
      HasDerivAt (fun w=>q w p) (deriv (fun w=>q w p) v) v := by
    have hRaw := (actual_initial_force_hasDerivAt hk ha hU hsc hLip
      x₀ hmode hb he A hDt p hv).2.2.differentiableAt
    have hh : DifferentiableAt ℝ (fun w=>q w p) v :=
      (((toDual ℝ (V ι) u).differentiableAt.comp v hRaw)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => real_inner_comm ..)
    exact hh.hasDerivAt
  exact ⟨P,hRep,fun t ht => canonical_closed_unit_L2_derivative μ q P hRep C hC hDiff
    (fun p v hv => ((hE p).2 v hv).2) ht⟩

end
end ColdStartV13.InitialForceEndpointL2
