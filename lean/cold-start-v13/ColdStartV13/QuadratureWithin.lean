import ColdStartV13.ClockWithinProfiles
import ColdStartV13.QuadratureReconstruct

/-!
# Exact closed-interval input for the checked Chebyshev readouts

Affine endpoint germs adapt the one-sided input API to the existing proof.
No cosine argument or interpolation node evaluates these germs outside [0,1].
The series reconstruction, coefficient decay, and finite rates are unchanged.
-/

namespace ColdStartV13.QuadratureWithin

open Set Filter Finset
open scoped Topology
open ColdStartV13.Quadrature ColdStartV13.QuadratureTail ColdStartV13.QuadratureExact
open ColdStartV13.QuadratureReconstruct ColdStartV13.QuadratureTensor
open ColdStartV13.ClockWithinProfiles

noncomputable section

variable {E : Type*} [NormedAddCommGroup E]

section Normed

variable [NormedSpace ℝ E]

private def endpointGerm (f df : ℝ → E) (t : ℝ) : E :=
  if t < 0 then f 0 + t • df 0
  else if 1 < t then f 1 + (t - 1) • df 1
  else f t

private theorem endpointGerm_eqOn (f df : ℝ → E) :
    EqOn (endpointGerm f df) f unit := by
  intro t ht
  unfold endpointGerm
  rw [ite_eq_right (not_lt_of_ge ht.1), ite_eq_right (not_lt_of_ge ht.2)]

private theorem H0 : (0 : ℝ) ∈ unit := ⟨le_rfl, zero_le_one⟩
private theorem H1 : (1 : ℝ) ∈ unit := ⟨zero_le_one, le_rfl⟩

private theorem endpointGerm_hasDerivAt
    {f df : ℝ → E} (h : ∀ t ∈ unit, HasDerivWithinAt f (df t) unit t)
    {t : ℝ} (ht : t ∈ unit) : HasDerivAt (endpointGerm f df) (df t) t := by
  have hD (u : ℝ) (hu : u ∈ unit) : HasDerivWithinAt (endpointGerm f df) (df u) unit u :=
    (h u hu).congr_of_mem (endpointGerm_eqOn f df) hu
  rcases eq_or_lt_of_le ht.1 with ht0 | ht0
  · subst t
    have hleft : HasDerivAt (fun u : ℝ => f 0 + u • df 0) (df 0) 0 := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const (df 0)).const_add (f 0)
    have hl : HasDerivWithinAt (endpointGerm f df) (df 0) (Iic 0) 0 := by
      refine hleft.hasDerivWithinAt.congr_of_mem (fun u hu => ?_) (show (0 : ℝ) ≤ 0 from le_rfl)
      rcases lt_or_eq_of_le (show u ≤ (0 : ℝ) from hu) with hu | rfl
      · exact ite_eq_left hu
      · simpa only [zero_smul, add_zero] using endpointGerm_eqOn f df H0
    refine ((hD 0 H0).union hl).hasDerivAt
      (mem_of_superset (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)) ?_)
    intro u hu
    by_cases hpos : 0 ≤ u
    · exact Or.inl ⟨hpos, le_of_lt hu⟩
    · exact Or.inr (le_of_lt (lt_of_not_ge hpos))
  · rcases eq_or_lt_of_le ht.2 with ht1 | ht1
    · subst t
      have hright : HasDerivAt (fun u : ℝ => f 1 + (u - 1) • df 1) (df 1) 1 := by
        simpa only [one_smul, id_eq] using
          (((hasDerivAt_id (1 : ℝ)).sub_const 1).smul_const (df 1)).const_add (f 1)
      have hr : HasDerivWithinAt (endpointGerm f df) (df 1) (Ici 1) 1 := by
        refine hright.hasDerivWithinAt.congr_of_mem (fun u hu => ?_) (show (1 : ℝ) ≤ 1 from le_rfl)
        rcases eq_or_lt_of_le (show (1 : ℝ) ≤ u from hu) with hu | hu
        · subst u
          simpa only [sub_self, zero_smul, add_zero] using endpointGerm_eqOn f df H1
        · exact (ite_eq_right (not_lt_of_ge ((zero_lt_one : (0:ℝ)<1).trans hu).le)).trans (ite_eq_left hu)
      refine ((hD 1 H1).union hr).hasDerivAt
        (mem_of_superset (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)) ?_)
      intro u hu
      by_cases hlow : u ≤ 1
      · exact Or.inl ⟨le_of_lt hu, hlow⟩
      · exact Or.inr (le_of_lt (lt_of_not_ge hlow))
    · exact (hD t ht).hasDerivAt (Icc_mem_nhds ht0 ht1)

private theorem cosineCoeff_congr_unit [CompleteSpace E] {f g : ℝ → E}
    (h : EqOn f g unit) (j : ℕ) : cosineCoeff f j = cosineCoeff g j := by
  unfold cosineCoeff
  congr 1
  funext t
  rw [h (shiftedNode_mem t)]

/-- Exact Appendix A cosine recurrence from a within-unit derivative. -/
theorem cosineCoeff_recurrence_within [CompleteSpace E] {f df : ℝ → E} {j : ℕ}
    (hj : 0 < j) (hf : ContinuousOn f unit) (hdf : ContinuousOn df unit)
    (hd : ∀ x ∈ unit, HasDerivWithinAt f (df x) unit x) :
    (4 * (j : ℝ)) • cosineCoeff f j = cosineCoeff df (j+1) - cosineCoeff df (j-1) := by
  let g := endpointGerm f df
  have he := endpointGerm_eqOn f df
  have hg := cosineCoeff_recurrence hj (hf.congr he) hdf
    (fun x hx => endpointGerm_hasDerivAt hd hx)
  rwa [cosineCoeff_congr_unit he] at hg

private def extension (g : ℕ → ℝ → E) (j : ℕ) : ℝ → E := endpointGerm (g j) (g (j+1))

private theorem extension_eqOn (g : ℕ → ℝ → E) (j : ℕ) : EqOn (extension g j) (g j) unit :=
  endpointGerm_eqOn _ _

private theorem extension_deriv {g : ℕ → ℝ → E} {j : ℕ}
    (h : ∀ t ∈ unit, HasDerivWithinAt (g j) (g (j+1) t) unit t) {x : ℝ} (hx : x ∈ unit) :
    HasDerivAt (extension g j) (extension g (j+1) x) x :=
  (endpointGerm_hasDerivAt h hx).congr_deriv ((extension_eqOn g (j+1)) hx).symm

private theorem modeCoeff_congr_unit [CompleteSpace E] {f g : ℝ → E}
    (h : EqOn f g unit) (j : ℕ) : modeCoefficient f j = modeCoefficient g j := by
  unfold modeCoefficient positiveModeCoefficient
  rw [cosineCoeff_congr_unit h 0, cosineCoeff_congr_unit h j]

/-- Both normalized series recover the original within-unit profiles, including endpoints. -/
theorem reconstruct_within [CompleteSpace E] {k : ℕ} (g : ℕ → ℝ → E)
    (hCont : ∀ j ≤ k+4, ContinuousOn (g j) unit)
    (hDer : ∀ j < k+4, ∀ t ∈ unit, HasDerivWithinAt (g j) (g (j+1) t) unit t)
    {B : ℝ} (hB : 0 ≤ B) (hTop : ∀ t ∈ unit, ‖g (k+4) t‖ ≤ B)
    {x : ℝ} (hx : x ∈ unit) :
    HasSum (fun j => mode j x • modeCoefficient (g 0) j) (g 0 x) ∧
    HasSum (fun j => modeSlope j x • modeCoefficient (g 0) j) (g 1 x) := by
  have hh := reconstruct_from_derivatives (extension g)
    (fun j hj => (hCont j hj).congr (extension_eqOn g j))
    (fun j hj t ht => extension_deriv (hDer j hj) ht) hB
    (fun t ht => (extension_eqOn g (k+4) ht).symm ▸ hTop t ht) hx
  simp_rw [modeCoeff_congr_unit (extension_eqOn g 0)] at hh
  rwa [extension_eqOn g 0 hx, extension_eqOn g 1 hx] at hh

private theorem gridRead_congr_unit (p : ℕ) (read : ℕ → ℝ) {f g : ℝ → E}
    (h : EqOn f g unit) : gridRead p read f = gridRead p read g := by
  unfold gridRead
  refine sum_congr rfl (fun j _ => ?_)
  congr 2
  refine sum_congr rfl (fun i _ => ?_)
  rw [h (show node p i ∈ unit from shiftedNode_mem (angle p i))]

end Normed

section Fit

variable [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The actual DCT-I value and derivative rates, with the original constants and
only within-unit derivatives of the supplied L² profiles. -/
theorem interpolate_rates_within {p M k : ℕ} (hp : 0 < p) (hM : M ≤ p+1)
    (hFreq : 2*(k+4) ≤ M) {f : ℝ → E} {B : ℝ} (hB : 0 ≤ B)
    (cert : WithinSliceCertificate k f B) {x : ℝ} (hx : x ∈ unit) :
    ‖f x - interpolate p f x‖ ≤ (1+valueNorm p) * baseError M k B ∧
    ‖cert.profiles 1 x - interpolateSlope p f x‖ ≤ (2+slopeNorm p) * baseError M k B := by
  let g := extension cert.profiles
  have hEq : EqOn (g 0) f unit := fun t ht =>
    (extension_eqOn cert.profiles 0 ht).trans (congrFun cert.value_eq t)
  let gCert : SliceCertificate k (g 0) B :=
    ⟨g, rfl,
      fun j hj => (cert.continuous j hj).congr (extension_eqOn cert.profiles j),
      fun j hj t ht => extension_deriv (cert.derive j hj) ht,
      fun t ht => by
        change ‖extension cert.profiles (k+4) t‖ ≤ B
        rw [extension_eqOn cert.profiles (k+4) ht]
        exact cert.top_bound t ht⟩
  have h := interpolate_rates hp hM hFreq hB gCert hx
  change ‖g 0 x - interpolate p (g 0) x‖ ≤ _ ∧
    ‖g 1 x - interpolateSlope p (g 0) x‖ ≤ _ at h
  have hV : interpolate p (g 0) x = interpolate p f x := gridRead_congr_unit _ _ hEq
  have hD : interpolateSlope p (g 0) x = interpolateSlope p f x := gridRead_congr_unit _ _ hEq
  have hJ : g 1 x = cert.profiles 1 x := extension_eqOn cert.profiles 1 hx
  rwa [hEq hx, hV, hD, hJ] at h

end Fit
end
end ColdStartV13.QuadratureWithin

#print axioms ColdStartV13.QuadratureWithin.cosineCoeff_recurrence_within
#print axioms ColdStartV13.QuadratureWithin.reconstruct_within
#print axioms ColdStartV13.QuadratureWithin.interpolate_rates_within
