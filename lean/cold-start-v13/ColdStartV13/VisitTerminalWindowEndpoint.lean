import ColdStartV13.VisitTerminalAffine
namespace ColdStartV13.VisitTerminalWindowEndpoint
open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Filter Set
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitSourceSpareScoreProjection ColdStartV13.VisitMomentumSemigroup
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitSparePrecisionSpeed
open ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitActualSpareInterval ColdStartV13.VisitTerminalAffine
open scoped ENNReal
noncomputable section
variable {I A : Type*} [Fintype I] [MeasurableSpace A]
local notation "X" => V I
local notation "γ" => (stdGaussian X)

/-- Finite squared residual sum, integrated in the actual retained history. -/
def energy {M : Type*} [Fintype M] (K : Kernel A X) (ρ : Measure A)
    (B : M→A→ℝ) (u : M→A→X) (c p : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ∑ i, ∫⁻ y, ENNReal.ofReal (‖B i x + spareCovector (K x) c p y (u i x)‖^2)
    ∂physicalMomentumLaw (K x) c p ∂ρ

private theorem lift_square {S : Type*} [MeasurableSpace S] (μ ν : Measure S)
    (f g : S→ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 ν)
    (h : (∫ y,‖f y‖^2 ∂μ)≤∫ y,‖g y‖^2 ∂ν) :
    (∫⁻ y, ENNReal.ofReal (‖f y‖^2) ∂μ) ≤∫⁻ y, ENNReal.ofReal (‖g y‖^2) ∂ν := by
  rw [← ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow (p:=2) (by norm_num)) (ae_of_all _ fun _=>sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal (hg.integrable_norm_pow (p:=2) (by norm_num)) (ae_of_all _ fun _=>sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

private theorem fibre {c p v : ℝ} (ν : Measure X) [IsProbabilityMeasure ν] (B : ℝ) (u : X)
    (hc : 0≤c) (hc1 : c≤1/128) (hp : 10≤p) (hpv : p<v) (hK : klDiv ν γ≠∞) :
    (∫⁻ y, ENNReal.ofReal (‖B + spareCovector ν c p y u‖^2) ∂physicalMomentumLaw ν c p) ≤
    ∫⁻ y, ENNReal.ofReal (‖B + spareCovector ν c v y u‖^2) ∂physicalMomentumLaw ν c v := by
  let F := fun j y=>B+spareCovector ν c j y u
  let μ := physicalMomentumLaw ν c
  have hL := affine_contraction ν hc hc1 hp hpv hK B u
  have hH := affine_contraction ν (v:=v+1) hc hc1 (hp.trans hpv.le) (lt_add_one v) hK B u
  exact lift_square (μ p) (μ v) (F p) (F v) hL.1 hH.1 hL.2

theorem energy_mono {M : Type*} [Fintype M] (K : Kernel A X) [IsMarkovKernel K]
    (ρ : Measure A) (B : M→A→ℝ) (u : M→A→X) {c p v : ℝ}
    (hc : 0≤c) (hc1 : c≤1/128) (hp : 10≤p) (hpv : p<v)
    (hK : ∀ᵐ x ∂ρ,klDiv (K x) γ≠∞) :
    energy K ρ B u c p ≤ energy K ρ B u c v := by
  unfold energy
  apply lintegral_mono_ae
  filter_upwards [hK] with x hx
  apply Finset.sum_le_sum
  intro i _
  exact fibre (K x) (B i x) (u i x) hc hc1 hp hpv hx

/-- Native projected marks at p are bounded by the entire following unit
interval. No assumed projection, no uniform conditional fourth and no
integrability of the unsmoothed adjoint are used here. -/
theorem point_to_window {M : Type*} [Fintype M] (K : Kernel A X) [IsMarkovKernel K]
    (ρ : Measure A) (B : M→A→ℝ) (u : M→A→X) {c a : ℝ}
    (hc : 0≤c) (hc1 : c≤1/128) (ha : 10≤a)
    (hK : ∀ᵐ x ∂ρ,klDiv (K x) γ≠∞) :
    energy K ρ B u c a ≤ ∫⁻ p in Icc a (a+1),energy K ρ B u c p := by
  rw [← restrict_Ioc_eq_restrict_Icc]
  have hv : volume (Ioc a (a+1))=1 := by rw [Real.volume_Ioc];simp
  calc
    _ = ∫⁻ _ in Ioc a (a+1), energy K ρ B u c a := by simp [hv]
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc (μ:=volume)] with p hp
      exact energy_mono K ρ B u hc hc1 ha hp.1 hK

end
end ColdStartV13.VisitTerminalWindowEndpoint
#print axioms ColdStartV13.VisitTerminalWindowEndpoint.point_to_window
