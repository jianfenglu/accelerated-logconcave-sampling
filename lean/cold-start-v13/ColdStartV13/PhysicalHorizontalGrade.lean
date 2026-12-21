import ColdStartV13.PhysicalHorizontalAdjoint
import ColdStartV13.HorizontalConditionalScale
import ColdStartV13.GainForwardClock
import ColdStartV13.VisitCoefficients

/-! First derivative of the manuscript's actual graded horizontal
readout after the first angular leg. The scalar transport is matched
by its ODE, not by marginal equality in law. -/
namespace ColdStartV13.PhysicalHorizontalGrade
open Set MeasureTheory InnerProductSpace
open ColdStartV13.GaussianSobolev ColdStartV13.GainAngleRead ColdStartV13.GainSkewScalar
open ColdStartV13.GainForwardClock ColdStartV13.GainActualForwardClock
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.VisitCoefficients
open ColdStartV13.HorizontalConditionalScale ColdStartV13.PhysicalHorizontalAdjoint
open scoped NNReal ContDiff

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "W" => V ι

set_option maxHeartbeats 1200000 in
theorem actual_ordered_graded_horizontal {U : W→ℝ} {κ a r R L b e : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : W) (hmode : ∀ x,U x₀≤U x) (hR : 0<R) (hR1 : R≤1/2)
    (hL : 2≤L) (hb : endpoint R<b)
    (A : ℝ→ℝ→W→W→W)
    (hA₀ : ∀ θ x w,A 0 θ x w=w)
    (hDt : ∀ t∈Ioo (-b) b,∀ θ,|θ|≤e → ∀ x w,
      HasDerivAt (fun u=>A u θ x w)
        (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
          (r*Real.sqrt (1-t^2-θ^2)) (x+(r*t) • A t θ x w)) t)
    (p : ℕ) (x w g : W) {z : ℝ} (hz : z∈Icc (0:ℝ) 1)
    (hθ : |tilt R L z|≤e) :
    let F := scaledPotential U a
    let μ := gibbs F
    let f := meanForce μ F
    let θ := tilt R L z
    let c := Real.sqrt (1-θ^2)
    let r₁ := r*c
    let y := shiftedCenter A r x g θ
    let g₁ := fun v=>time p R v/c
    let read := fun v=>orderedForce A f r x w g (time p R v) θ
    ∃ B : W×W→ℝ→W, ∃ φ : ℝ→(W≃W),
      (∀ v∈Icc (0:ℝ) 1,orderedRead A r x w g (time p R v) θ=B (y,w) (g₁ v)) ∧
      (∀ v∈Icc (0:ℝ) 1,φ (g₁ v) w=B (y,w) (g₁ v)) ∧
      ∀ v∈Ioc (0:ℝ) 1,∀ h : W,
        let t := g₁ v
        let C := fun j q =>
          (r₁ • (fderiv ℝ (φ t).symm (φ t q))
            ((fderiv ℝ (f (r₁*Real.sqrt (1-t^2))) (y+(r₁*t) • (φ t q))) h)) j
        HasDerivWithinAt (fun u=>inner ℝ (read u) h)
          ((gradeWeight p R v/c)*divergence C w) (Icc (0:ℝ) 1) v := by
  intro F μ f θ c r₁ y g₁ read
  let T := endpoint R
  have hTp : 0<T := Real.sqrt_pos.mpr (by nlinarith)
  have hΘ : |θ|≤R^2/L := tilt_abs (by linarith) hz.1 hz.2
  have hGeom (t : ℝ) (ht : t∈Icc 0 T) : Geometry R L t θ :=
    ⟨hR,hR1,hL,ht.1,ht.2,hΘ⟩
  obtain ⟨hc,hc1,_,hB1,_,_,_,_,_⟩ := conditioned_horizontal_scale
    (hGeom T ⟨hTp.le,le_rfl⟩) (r:=r)
  have hr₁ : 0<r₁ := mul_pos hr hc
  have hr₁hi : r₁≤1 := (mul_le_of_le_one_right hr.le hc1).trans hr1
  let t₀ := T/c
  let s₀ := (1+t₀)/2
  have ht₀p : 0<t₀ := div_pos hTp hc
  have ht₀1 : t₀<1 := hB1
  have ht₀s : t₀<s₀ := by dsimp [s₀]; linarith
  have hs₀ : 0<s₀ := ht₀p.trans ht₀s
  have hs₀1 : s₀<1 := by dsimp [s₀]; linarith
  obtain ⟨B,hB,φ,hφ,hDer⟩ :=
    actual_scalar_gain_pointwise hk ha hr₁ hr₁hi hU hsc hLip x₀ hmode hs₀ hs₀1 y
  have hWidth (t : ℝ) (ht : t∈Icc 0 T) :
      r₁*Real.sqrt (1-(t/c)^2) = r*Real.sqrt (1-t^2-θ^2) :=
    (conditioned_horizontal_scale (hGeom t ht) (r:=r)).2.2.2.2.2.2.2.1
  have hrT (t : ℝ) : r₁*(t/c)=r*t := by
    change (r*c)*(t/c)=r*t
    rw [mul_assoc,← mul_div_assoc,mul_comm c t,mul_div_cancel_right₀ _ hc.ne']
  have hcT (t : ℝ) : c*(t/c)=t := by
    rw [← mul_div_assoc,mul_comm c t,mul_div_cancel_right₀ _ hc.ne']
  have hcap (t : ℝ) (ht : t∈Icc 0 t₀) : c*t∈Icc 0 T := by
    refine ⟨mul_nonneg hc.le ht.1,?_⟩
    exact (mul_le_mul_of_nonneg_left ht.2 hc.le).trans_eq (hcT T)
  have hsInt : Icc 0 t₀⊆Icc 0 s₀ := Icc_subset_Icc_right ht₀s.le
  let K : ℝ≥0 := ⟨a,ha.le⟩
  have hK (q : ℝ) (hq : 0<q) (hqr : q≤r₁) : LipschitzWith K (f q) :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode q hq (hqr.trans hr₁hi)
  let A₁ := fun (p : W×W) (u : ℝ)=>A (c*u) θ p.1 p.2
  have hA₁ (j : W×W) : A₁ j 0=j.2 ∧ ∀ u∈Icc 0 t₀,HasDerivWithinAt (A₁ j)
      (-r₁ • f (r₁*Real.sqrt (1-u^2)) (j.1+(r₁*u) • A₁ j u)) (Icc 0 t₀) u := by
    refine ⟨by simp [A₁,hA₀],fun u hu=>?_⟩
    have htu : c*u∈Icc 0 T := hcap u hu
    have hti : c*u∈Ioo (-b) b := ⟨by linarith [htu.1,hTp,hb],htu.2.trans_lt hb⟩
    have hSc : HasDerivAt (fun s : ℝ=>c*s) c u := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id u).const_mul c
    have h := (hDt (c*u) hti θ hθ j.1 j.2).scomp u hSc
    have hcu : c*u/c=u := mul_div_cancel_left₀ u hc.ne'
    have hwidth := hWidth (c*u) htu
    rw [hcu] at hwidth
    have hctr := hrT (c*u)
    rw [hcu] at hctr
    have h' : HasDerivAt (A₁ j)
        (c • (-r • f (r*Real.sqrt (1-(c*u)^2-θ^2)) (j.1+(r*(c*u)) • A₁ j u))) u := h
    rw [← hwidth,← hctr,smul_smul,mul_neg,mul_comm c r] at h'
    exact h'.hasDerivWithinAt
  have hB₀ (j : W×W) : B j 0=j.2 ∧ ∀ u∈Icc 0 t₀,HasDerivWithinAt (B j)
      (-r₁ • f (r₁*Real.sqrt (1-u^2)) (j.1+(r₁*u) • B j u)) (Icc 0 t₀) u :=
    ⟨(hB j).1,fun u hu=>((hB j).2 u (hsInt hu)).mono hsInt⟩
  have hAB (j : W×W) (u : ℝ) (hu : u∈Icc 0 t₀) : A₁ j u=B j u :=
    axis_paths_agree A₁ B f hr₁ ht₀p ht₀1 K hK hA₁ hB₀ j u hu
  have hTime (v : ℝ) (hv : v∈Icc (0:ℝ) 1) : time p R v∈Icc 0 T :=
    time_bounds p R hv.1 hv.2
  have hScaled (v : ℝ) (hv : v∈Icc (0:ℝ) 1) : g₁ v∈Icc 0 t₀ :=
    ⟨div_nonneg (hTime v hv).1 hc.le,div_le_div_of_nonneg_right (hTime v hv).2 hc.le⟩
  have hRead (v : ℝ) (hv : v∈Icc (0:ℝ) 1) :
      orderedRead A r x w g (time p R v) θ = B (y,w) (g₁ v) := by
    have hh := hAB (y,w) (g₁ v) (hScaled v hv)
    change A (c*(time p R v/c)) θ y w=B (y,w) (g₁ v) at hh
    rwa [hcT] at hh
  have hQ (v : ℝ) (hv : v∈Icc (0:ℝ) 1) :
      read v=axisForce μ F r₁ y (g₁ v) (B (y,w) (g₁ v)) := by
    change f (r*Real.sqrt (1-(time p R v)^2-θ^2))
        (y+(r*time p R v) • orderedRead A r x w g (time p R v) θ) =
      f (r₁*Real.sqrt (1-(time p R v/c)^2))
        (y+(r₁*(time p R v/c)) • B (y,w) (g₁ v))
    rw [hRead v hv,hWidth _ (hTime v hv),hrT]
  have hα : 0<alpha p R := by
    have hroot : root p (1-T)<1 := by
      by_contra! h
      have he := one_le_pow₀ (n:=2^p) h
      rw [root_pow p (by have h' := endpoint_le_one R; linarith)] at he
      linarith
    exact sub_pos.mpr hroot
  have hTimeP (v : ℝ) (hv : v∈Ioc (0:ℝ) 1) : 0<time p R v := by
    have hav : 0<alpha p R*v := mul_pos hα hv.1
    have ha1 := (alpha_bounds p R).2
    have hb0 : 0≤1-alpha p R*v := by
      linarith [mul_le_of_le_one_right hα.le hv.2]
    exact sub_pos.mpr (pow_lt_one₀ hb0 (by linarith) (by positivity))
  refine ⟨B,φ,hRead,fun v hv=>hφ _ (hsInt (hScaled v hv)) w,fun v hv h=>?_⟩
  have hvI : v∈Icc (0:ℝ) 1 := ⟨hv.1.le,hv.2⟩
  have hvS : g₁ v∈Ioo 0 s₀ :=
    ⟨div_pos (hTimeP v hv) hc,(hScaled v hvI).2.trans_lt ht₀s⟩
  have hG : HasDerivAt g₁ (gradeWeight p R v/c) v :=
    (grade_deriv p R v).div_const c
  have hdLocal := (hDer _ hvS w h).scomp v hG
  have hh := hdLocal.hasDerivWithinAt.congr_of_mem
    (s:=Icc (0:ℝ) 1) (fun u hu=>congrArg (fun q : W=>inner ℝ q h) (hQ u hu)) hvI
  simpa only [smul_eq_mul] using hh

end
end ColdStartV13.PhysicalHorizontalGrade

#print axioms ColdStartV13.PhysicalHorizontalGrade.actual_ordered_graded_horizontal
