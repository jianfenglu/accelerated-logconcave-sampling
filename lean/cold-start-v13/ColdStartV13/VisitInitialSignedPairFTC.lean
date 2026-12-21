import ColdStartV13.VisitInitialSignedNeumann
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace ColdStartV13.VisitInitialSignedPairFTC
open Set Filter MeasureTheory Finset Polynomial
open ColdStartV13.VisitInitialSignedNeumann ColdStartV13.VisitController
open ColdStartV13.VisitGrid ColdStartV13.Quadrature
open scoped BigOperators
noncomputable section

def cdf {I : Type*} (i : Finset I) (τ w : I→ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ i, (Ici (τ j)).indicator (fun _=>w j) x

/-- Signed initial-clock integral of a continuous pairing with its real
interior derivative. No endpoint derivatives or derivative continuity
are required. The cumulative rule counts the atom at x, literally. -/
theorem signed_atomic_cdf {I : Type*} (slots : Finset I) (τ w : I→ℝ)
    {c : ℝ} (hc : 0≤c) (hτ : ∀ j∈slots,τ j∈Icc (0:ℝ) c)
    (hMass : ∑ j∈slots,w j=c) (F g : ℝ→ℝ)
    (hF : ContinuousOn F (Icc 0 c)) (hg : IntervalIntegrable g volume 0 c)
    (hD : ∀ x∈Ioo (0:ℝ) c,HasDerivAt F (g x) x) :
    (∫ x in (0:ℝ)..c,F x) - ∑ j∈slots,w j * F (τ j) =
      ∫ x in (0:ℝ)..c,(cdf slots τ w x-x)*g x := by
  have hInd (J : Set ℝ) (hJ : MeasurableSet J) :
      IntervalIntegrable (J.indicator g) volume 0 c :=
    ⟨hg.1.indicator hJ,hg.2.indicator hJ⟩
  have h0c := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc hF hD hg
  have h0τ (j : I) (hj : j∈slots) : (∫x in (0:ℝ)..τ j,g x)=F (τ j)-F 0 := by
    have h := hτ j hj
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.1
      (hF.mono (Icc_subset_Icc_right h.2))
      (fun x hx=>hD x ⟨hx.1,hx.2.trans_le h.2⟩)
      (hg.mono_set (by rw [uIcc_of_le h.1,uIcc_of_le hc]; exact Icc_subset_Icc_right h.2))
  have hIio (j : I) (hj : j∈slots) :
      (∫x in (0:ℝ)..c,(Iio (τ j)).indicator g x)=F (τ j)-F 0 := by
    calc
      _ = ∫x in (0:ℝ)..c,(Iic (τ j)).indicator g x := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [Iio_ae_eq_Iic (μ:=volume) (a:=τ j)] with x hx _
        by_cases ha : x∈Iio (τ j)
        · have hb : x∈Iic (τ j) := Eq.mp hx ha
          simp only [Set.indicator_of_mem ha,Set.indicator_of_mem hb]
        · have hb : x∉Iic (τ j) := fun h=>ha (Eq.mpr hx h)
          simp only [Set.indicator_of_notMem ha,Set.indicator_of_notMem hb]
      _ = ∫x in (0:ℝ)..τ j,g x := intervalIntegral.integral_indicator (hτ j hj)
      _ = _ := h0τ j hj
  have hIci (j : I) (hj : j∈slots) :
      (∫x in (0:ℝ)..c,(Ici (τ j)).indicator g x)=F c-F (τ j) := by
    have he : (fun x=>(Iio (τ j)).indicator g x+(Ici (τ j)).indicator g x)=g := by
      funext x
      by_cases hx : x<τ j
      · simp [Set.indicator,hx,not_le.mpr hx]
      · simp [Set.indicator,hx,le_of_not_gt hx]
    have h := intervalIntegral.integral_add
      (hInd (Iio (τ j)) measurableSet_Iio) (hInd (Ici (τ j)) measurableSet_Ici)
    rw [he,hIio j hj,h0c] at h
    linarith
  have hC (x : ℝ) :
      cdf slots τ w x*g x=∑ j∈slots, w j*((Ici (τ j)).indicator g x) := by
    unfold cdf
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hx : x∈Ici (τ j)
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  have hCG : IntervalIntegrable (fun x=>cdf slots τ w x*g x) volume 0 c := by
    simp_rw [hC]
    refine ⟨integrable_finsetSum slots (fun j _=>
      ((hInd (Ici (τ j)) measurableSet_Ici).const_mul (w j)).1),
      integrable_finsetSum slots (fun j _=>
      ((hInd (Ici (τ j)) measurableSet_Ici).const_mul (w j)).2)⟩
  have hIG : IntervalIntegrable (fun x : ℝ=>x*g x) volume 0 c :=
    hg.continuousOn_mul continuous_id.continuousOn
  have hCInt :
      (∫x in (0:ℝ)..c,cdf slots τ w x*g x)= c*F c-∑j∈slots,w j*F (τ j) := by
    simp_rw [hC]
    rw [intervalIntegral.integral_finsetSum (fun j _=>(hInd (Ici (τ j)) measurableSet_Ici).const_mul (w j))]
    simp_rw [intervalIntegral.integral_const_mul]
    calc
      _ = ∑j∈slots,w j*(F c-F (τ j)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hIci j hj]
      _ = _ := by simp_rw [mul_sub]; rw [Finset.sum_sub_distrib,←Finset.sum_mul,hMass]
  have hID :
      (∫x in (0:ℝ)..c,x*g x)=c*F c-(∫x in (0:ℝ)..c,F x) := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u:=fun x : ℝ=>x) (u':=fun _=>1) (v:=F) (v':=g)
      continuous_id.continuousOn (by rwa [uIcc_of_le hc])
      (fun x _=>hasDerivAt_id x)
      (by simpa only [min_eq_left hc,max_eq_right hc] using hD)
      intervalIntegrable_const hg
    simpa only [zero_mul,sub_zero,one_mul] using h
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub hCG hIG,hCInt,hID]
  ring

def initialCDF (m : ℕ) (x : ℝ) : ℝ :=
  cdf (range ((2^m)^2+1)) (fun j=>node ((2^m)^2) j/2)
    (fun j=>(1/2:ℝ)*fejer (gridN m) j) x

/-- Exact signed initial Fejér pairing with the manuscript's
cumulative discrepancy. -/
theorem signed_actual {m : ℕ} (hm : 1≤m) (F g : ℝ→ℝ)
    (hF : ContinuousOn F (Icc (0:ℝ) (1/2)))
    (hg : IntervalIntegrable g volume 0 (1/2))
    (hD : ∀ x∈Ioo (0:ℝ) (1/2),HasDerivAt F (g x) x) :
    signedFejer m F=∫ x in (0:ℝ)..(1/2),(initialCDF m x-x)*g x := by
  have hMass : ∑ j∈range ((2^m)^2+1), ((1/2:ℝ)*fejer (gridN m) j)=1/2 := by
    have h := signed_eval_double hm (1:ℝ[X]) (by
      simpa only [Polynomial.natDegree_one] using (show 0<((2:ℕ)^m)^2 by positivity))
    have hh : (1/2:ℝ)-(∑ j∈range ((2^m)^2+1), ((1/2:ℝ)*fejer (gridN m) j))=0 := by
      simpa [signedFejer] using h
    linarith
  have hNode (j : ℕ) (_hj : j∈range ((2^m)^2+1)) : node ((2^m)^2) j/2∈Icc (0:ℝ) (1/2) := by
    unfold node
    exact ⟨by linarith [Real.cos_le_one (angle ((2^m)^2) j)],
      by linarith [Real.neg_one_le_cos (angle ((2^m)^2) j)]⟩
  exact signed_atomic_cdf _ _ _ (by norm_num) hNode hMass F g hF hg hD

#print axioms signed_atomic_cdf
#print axioms signed_actual
end
end ColdStartV13.VisitInitialSignedPairFTC
