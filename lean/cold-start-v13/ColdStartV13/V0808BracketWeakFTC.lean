import ColdStartV13.StandardAxiomAudit
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The precision-averaged clock follows the average of the genuine
finite-precision derivatives in the weak FTC sense. This module is
measure theory only: its joint L¹ input must be supplied by the actual
physical derivative bill, not by a bound on one isolated error. -/
namespace ColdStartV13.V0808BracketWeakFTC
open Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section
variable {P : Type*} [MeasurableSpace P]

def time (b : ℝ) : Measure ℝ := volume.restrict (Ioc (0:ℝ) b)

instance time_sfinite (b : ℝ) : SFinite (time b) := by
  unfold time
  infer_instance

def average (π : Measure P) (F : ℝ→P→ℝ) (t : ℝ) : ℝ := ∫ p,F t p ∂π

def rate (π : Measure P) (D : ℝ×P→ℝ) (t : ℝ) : ℝ := ∫ p,D (t,p) ∂π

/-- Restrict the existing joint derivative bill to a prefix, integrate
the literal fibre FTC and use the exact same precision measure. -/
theorem average_prefix (π : Measure P) [SFinite π] {c : ℝ}
    (F : ℝ→P→ℝ) (D : ℝ×P→ℝ) (h₀ : Integrable (F 0) π)
    (hD : Integrable D ((time c).prod π))
    (hF : ∀ᵐ p ∂π,∀ t∈Icc (0:ℝ) c,F t p=F 0 p+∫ r in (0:ℝ)..t,D (r,p))
    {t : ℝ} (ht : t∈Icc (0:ℝ) c) :
    Integrable (F t) π ∧
      average π F t=average π F 0+∫ r in (0:ℝ)..t,rate π D r := by
  have hsub : time t≤time c := Measure.restrict_mono_set _ (fun _ hz=>⟨hz.1,hz.2.trans ht.2⟩)
  have hDt : Integrable D ((time t).prod π) := hD.mono_measure (Measure.prod_mono hsub le_rfl)
  have hI : Integrable (fun p=>∫ r,D (r,p) ∂time t) π := hDt.integral_prod_right
  have hEq : (fun p=>F 0 p+∫ r,D (r,p) ∂time t)=ᵐ[π] F t := by
    filter_upwards [hF] with p hp
    simpa only [time,intervalIntegral.integral_of_le ht.1] using (hp t ht).symm
  have hFt : Integrable (F t) π := (h₀.add hI).congr hEq
  refine ⟨hFt,?_⟩
  unfold average
  rw [integral_congr_ae hEq.symm,integral_add h₀ hI,intervalIntegral.integral_of_le ht.1]
  have hSwap : (∫ r,∫ p,D (r,p) ∂π ∂time t) =
      ∫ p,∫ r,D (r,p) ∂time t ∂π :=
    integral_integral_swap (f:=fun r p=>D (r,p)) hDt
  exact congrArg (fun k : ℝ=>(∫ p,F 0 p ∂π)+k) hSwap.symm

/-- A continuous literal fibre with its actual interior derivative
satisfies the weak FTC under just the same joint absolute bill. -/
theorem fibre_prefix (π : Measure P) [SFinite π] {c : ℝ}
    (F : ℝ→P→ℝ) (D : ℝ×P→ℝ) (hD : Integrable D ((time c).prod π))
    (hF : ∀ᵐ p ∂π,ContinuousOn (fun t=>F t p) (Icc (0:ℝ) c) ∧
      ∀ t∈Ioo (0:ℝ) c,HasDerivAt (fun r=>F r p) (D (t,p)) t) :
    ∀ᵐ p ∂π,∀ t∈Icc (0:ℝ) c,F t p=F 0 p+∫ r in (0:ℝ)..t,D (r,p) := by
  filter_upwards [hF,hD.prod_left_ae] with p hp hInt
  intro t ht
  have hsub : Icc (0:ℝ) t ⊆ Icc (0:ℝ) c := fun _ hr=>⟨hr.1,hr.2.trans ht.2⟩
  have hInt' : IntervalIntegrable (fun r=>D (r,p)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2
      (hInt.mono_measure (Measure.restrict_mono_set _ (fun _ hz=>⟨hz.1,hz.2.trans ht.2⟩)))
  have hsub' : Ioo (0:ℝ) t ⊆ Ioo (0:ℝ) c := fun _ hr=>⟨hr.1,hr.2.trans_le ht.2⟩
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hp.1.mono hsub)
    (fun r hr=>hp.2 r (hsub' hr)) hInt'
  linarith only [hFTC]

/-- The primitive's derivative is the average of the native rates
almost everywhere, which is exactly the notion used by the signed
time quadrature (no derivative is declared at atoms/endpoints). -/
theorem derivative (π : Measure P) [SFinite π] {c : ℝ} (hc : 0≤c)
    (F : ℝ→P→ℝ) (D : ℝ×P→ℝ) (h₀ : Integrable (F 0) π)
    (hD : Integrable D ((time c).prod π))
    (hF : ∀ᵐ p ∂π,∀ t∈Icc (0:ℝ) c,F t p=F 0 p+∫ r in (0:ℝ)..t,D (r,p)) :
    ∀ᵐ t ∂time c,HasDerivAt (average π F) (rate π D t) t := by
  have hR : IntervalIntegrable (rate π D) volume 0 c :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hc).2 hD.integral_prod_left
  have hInside : ∀ᵐ t ∂time c,t∈Ioo (0:ℝ) c := by
    unfold time
    rw [←restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hInside,ae_restrict_of_ae hR.ae_hasDerivAt_integral] with t ht h
  rw [uIcc_of_le hc] at h
  have hd := h ⟨ht.1.le,ht.2.le⟩ 0 ⟨le_rfl,hc⟩
  have hNear : average π F =ᶠ[𝓝 t]
      (fun v=>average π F 0+∫ r in (0:ℝ)..v,rate π D r) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with v hv
    exact (average_prefix π F D h₀ hD hF ⟨hv.1.le,hv.2.le⟩).2
  exact (hd.const_add (average π F 0)).congr_of_eventuallyEq hNear

/-- Anchor at a true interior clock. This avoids making any claim
about the off-support endpoint choices of a chart equivalence. -/
theorem interior_prefix (π : Measure P) [SFinite π] {c a : ℝ} (ha : a∈Ioo (0:ℝ) c)
    (F : ℝ→P→ℝ) (D : ℝ×P→ℝ) (hD : Integrable D ((time c).prod π))
    (hF : ∀ᵐ p ∂π,∀ t∈Ioo (0:ℝ) c,HasDerivAt (fun r=>F r p) (D (t,p)) t) :
    ∀ᵐ p ∂π,∀ t∈Ioo (0:ℝ) c,F t p=(F a p-(∫ r in (0:ℝ)..a,D (r,p)))+∫ r in (0:ℝ)..t,D (r,p) := by
  filter_upwards [hF,hD.prod_left_ae] with p hp hInt
  intro t ht
  have hia (b : ℝ) (hb : b∈Ioo (0:ℝ) c) :
      IntervalIntegrable (fun r=>D (r,p)) volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1.le).2
      (hInt.mono_measure (Measure.restrict_mono_set _ (fun _ hz=>⟨hz.1,hz.2.trans hb.2.le⟩)))
  have hU : uIcc a t ⊆ Ioo (0:ℝ) c := ordConnected_Ioo.uIcc_subset ha ht
  have hJ := (hia a ha).symm.trans (hia t ht)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr=>hp r (hU hr)) hJ
  have hSplit := intervalIntegral.integral_add_adjacent_intervals (hia a ha) hJ
  linarith only [hFTC,hSplit]

/-- The genuine bracket of the original open-clock pairing has the
expected derivative almost everywhere. A single integrable interior
anchor and the native joint absolute rate suffice. -/
theorem interior_derivative (π : Measure P) [SFinite π] {c a : ℝ} (ha : a∈Ioo (0:ℝ) c)
    (F : ℝ→P→ℝ) (D : ℝ×P→ℝ) (h₀ : Integrable (F a) π)
    (hD : Integrable D ((time c).prod π))
    (hF : ∀ᵐ p ∂π,∀ t∈Ioo (0:ℝ) c,HasDerivAt (fun r=>F r p) (D (t,p)) t) :
    ∀ᵐ t ∂time c,HasDerivAt (average π F) (rate π D t) t := by
  let G := fun p=>F a p-∫ r,D (r,p) ∂time a
  let F₀ := fun t p=>G p+∫ r in (0:ℝ)..t,D (r,p)
  have hsub : time a≤time c :=
    Measure.restrict_mono_set _ (fun _ hz=>⟨hz.1,hz.2.trans ha.2.le⟩)
  have hDa := hD.mono_measure (Measure.prod_mono hsub (le_rfl : π≤π))
  have hG : Integrable G π := h₀.sub hDa.integral_prod_right
  have hF₀ : F₀ 0=G := by funext p; simp [F₀]
  have hF₀' : ∀ᵐ p ∂π,∀ t∈Icc (0:ℝ) c,
      F₀ t p=F₀ 0 p+∫ r in (0:ℝ)..t,D (r,p) :=
    ae_of_all _ (fun p t _=>by rw [hF₀])
  have hSame (t : ℝ) (ht : t∈Ioo (0:ℝ) c) : average π F t=average π F₀ t := by
    unfold average
    apply integral_congr_ae
    filter_upwards [interior_prefix π ha F D hD hF] with p hp
    simpa only [F₀,G,intervalIntegral.integral_of_le ha.1.le,time] using hp t ht
  have hDF₀ := derivative π (ha.1.trans ha.2).le F₀ D (hF₀.symm ▸ hG) hD hF₀'
  have hInside : ∀ᵐ t ∂time c,t∈Ioo (0:ℝ) c := by
    unfold time
    rw [←restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hDF₀,hInside] with t ht hi
  apply ht.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hi.1 hi.2] with r hr
  exact hSame r hr

end
end ColdStartV13.V0808BracketWeakFTC
#assert_standard_axioms ColdStartV13.V0808BracketWeakFTC.average_prefix
#print axioms ColdStartV13.V0808BracketWeakFTC.average_prefix
#assert_standard_axioms ColdStartV13.V0808BracketWeakFTC.fibre_prefix
#print axioms ColdStartV13.V0808BracketWeakFTC.fibre_prefix
#assert_standard_axioms ColdStartV13.V0808BracketWeakFTC.derivative
#print axioms ColdStartV13.V0808BracketWeakFTC.derivative
#assert_standard_axioms ColdStartV13.V0808BracketWeakFTC.interior_prefix
#print axioms ColdStartV13.V0808BracketWeakFTC.interior_prefix
#assert_standard_axioms ColdStartV13.V0808BracketWeakFTC.interior_derivative
#print axioms ColdStartV13.V0808BracketWeakFTC.interior_derivative
