import ColdStartV13.ClockWithinProfiles
import ColdStartV13.ClockPureSkew
import ColdStartV13.GainClockLpInvariant
import ColdStartV13.GainLinearGrowthFlow
import ColdStartV13.ImplicitRowStarCML
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The real frozen skew generator and trajectory growth provide the
polynomial envelopes required by the quotient difference theorem. -/
namespace ColdStartV13.ClockOrbitEnvelope
open MeasureTheory Set Filter Finset
open scoped NNReal Topology ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.ClockPureSobolev ColdStartV13.ClockPureSkew ColdStartV13.ClockProductRows
open ColdStartV13.GainClockJets ColdStartV13.GainClockLpInvariant
open ColdStartV13.GainLinearGrowthFlow ColdStartV13.ClockWithinProfiles
open ColdStartV13.ClockSliceL2 ColdStartV13.QuadratureTensor
open private ColdStartV13.GaussianSobolevGrowth.growth_finset_sum from ColdStartV13.GaussianSobolevGrowth
open private ColdStartV13.ImplicitRowStarCML.basisDir_sum from ColdStartV13.ImplicitRowStarCML
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
local notation "X" => V I
local notation "Y" => V J

omit [DecidableEq I] in
theorem orbit_affine_bound (S : X→X) (Ψ : ℝ→X→X)
    (hΨ₀ : ∀ z,Ψ 0 z=z)
    (hΨ : ∀ t∈unit,∀ z,HasDerivWithinAt (fun u=>Ψ u z) (S (Ψ t z)) unit t)
    {a b : ℝ≥0} (hS : ∀ z,‖S z‖≤(a:ℝ)*‖z‖+b) :
    ∃ K : ℝ,0≤K ∧ ∀ t∈unit,∀ z,‖Ψ t z‖≤K*(1+‖z‖) := by
  let K := Real.exp (a:ℝ)+|gronwallBound 0 a b 1|
  have hk : 0≤K := by dsimp [K]; positivity
  refine ⟨K,hk,fun t ht z=>?_⟩
  have h := linear_growth_trajectory_bound S a b hS (fun u=>Ψ u z)
    (show ‖Ψ 0 z‖≤‖z‖ by rw [hΨ₀]) (fun u hu=>hΨ u hu z) t ht
  rw [sub_zero] at h
  have he : gronwallBound ‖z‖ a b 1=‖z‖*Real.exp (a:ℝ)+gronwallBound 0 a b 1 := by
    by_cases H : (a:ℝ)=0 <;> simp [gronwallBound,H]
  have H : |gronwallBound 0 a b 1|≤K := le_add_of_nonneg_left (Real.exp_nonneg _)
  have HD : Real.exp (a:ℝ)≤K := le_add_of_nonneg_right (abs_nonneg _)
  exact h.trans (he.trans_le (by
    calc
      _ ≤ ‖z‖*K+K := add_le_add (mul_le_mul_of_nonneg_left HD (norm_nonneg _))
        ((le_abs_self _).trans H)
      _ = _ := by ring))

theorem clockJet_all_growth {ρ : ℝ} (hρ : 0<ρ) (S : X→X) (C : I→I→X→ℝ)
    (hC : ∀ i j,smoothGrowth ρ (C i j)) (hsk : ∀ x i j,C i j x= -C j i x)
    (hdiv : ∀ x i,S x i=ρ^2*divergence (C i) x) (f : X→ℝ)
    (hf : smoothGrowth ρ f) (n : ℕ) : smoothGrowth ρ (clockJet S f n) := by
  rw [← clock_iterate_eq_jet ρ hρ C S f hf hC hsk hdiv n]
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact clockStep_smoothGrowth hρ hC ih

def rawClockProfile (S : X→X) (f : J→X→ℝ) (Ψ : ℝ→X→X) (j : ℕ) (t : ℝ) (z : X) : Y :=
  if t∈unit then WithLp.toLp 2 (fun i=>clockJet S (f i) j (Ψ t z)) else 0

set_option maxHeartbeats 1250000 in
theorem rawClockProfile_envelopes {ρ : ℝ} (hρ : 0<ρ) (S : X→X) (C : I→I→X→ℝ)
    (hC : ∀ i j,smoothGrowth ρ (C i j)) (hsk : ∀ x i j,C i j x= -C j i x)
    (hdiv : ∀ x i,S x i=ρ^2*divergence (C i) x) (f : J→X→ℝ)
    (hf : ∀ i,smoothGrowth ρ (f i)) (Ψ : ℝ→X→X)
    (hΨ₀ : ∀ z,Ψ 0 z=z)
    (hΨ : ∀ t∈unit,∀ z,HasDerivWithinAt (fun u=>Ψ u z) (S (Ψ t z)) unit t)
    (hPres : ∀ t∈unit,Measure.map (Ψ t) (gaussian I)=gaussian I)
    {a b : ℝ≥0} (hS : ∀ z,‖S z‖≤(a:ℝ)*‖z‖+b) :
    let g := rawClockProfile S f Ψ
    (∀ j t,MemLp (g j t) 2 (gaussian I)) ∧
    (∀ j t,t∈unit → ∀ z,HasDerivWithinAt (fun u=>g j u z) (g (j+1) t z) unit t) ∧
    ∀ j,∃ A : X→ℝ,MemLp A 2 (gaussian I) ∧ ∀ t∈unit,∀ z,‖g j t z‖≤A z := by
  intro g
  let q := fun j i=>clockJet S (f i) j
  let Q : ℕ→X→Y := fun j z=>WithLp.toLp 2 (fun i=>q j i z)
  have hG (j : ℕ) (i : J) : smoothGrowth ρ (q j i) :=
    clockJet_all_growth hρ S C hC hsk hdiv _ (hf i) j
  have hQ (j : ℕ) : ContDiff ℝ ∞ (Q j) :=
    (contDiff_piLp (p:=2)).2 (fun i=>(hG j i).1)
  have hg (j : ℕ) (t : ℝ) (ht : t∈unit) (z : X) : g j t z=Q j (Ψ t z) := by
    simp only [g,rawClockProfile,ite_eq_left ht,Q,q]
  have hDer (j : ℕ) (t : ℝ) (ht : t∈unit) (z : X) :
      HasDerivWithinAt (fun u=>g j u z) (g (j+1) t z) unit t := by
    have hD (i : J) : HasDerivWithinAt (fun u=>q j i (Ψ u z)) (q (j+1) i (Ψ t z)) unit t :=
      (((hG j i).1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivWithinAt t (hΨ t ht z))
    have hP := hasDerivWithinAt_pi.mpr hD
    let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : J=>ℝ)).symm.toContinuousLinearMap
    have HH : HasDerivWithinAt (fun u=>Q j (Ψ u z)) (Q (j+1) (Ψ t z)) unit t :=
      L.hasFDerivAt.comp_hasDerivWithinAt t hP
    rw [hg (j+1) t ht z]
    exact HH.congr (fun u hu=>hg j u hu z) (hg j t ht z)
  obtain ⟨K,hK,hK'⟩ := orbit_affine_bound S Ψ hΨ₀ hΨ hS
  have hEn (j : ℕ) : ∃ A : X→ℝ,MemLp A 2 (gaussian I) ∧
      ∀ t∈unit,∀ z,‖g j t z‖≤A z := by
    have hPG (i : J) : PolyGrowth (q j i) := by simpa [jet,scaledDerivatives] using (hG j i).2 0 Fin.elim0
    choose c hc k hp using hPG
    let A : J→X→ℝ := fun i z=>c i*(1+2*K^2)^(k i)*(1+‖z‖^2)^(k i)
    have hA (i : J) (z : X) : 0≤A i z :=
      mul_nonneg (mul_nonneg (hc i) (by positivity)) (by positivity)
    have hAp (i : J) : PolyGrowth (A i) :=
      ⟨c i*(1+2*K^2)^(k i),mul_nonneg (hc i) (by positivity),k i,
        fun z=>by rw [abs_of_nonneg (hA i z)]⟩
    let B := fun z=>∑ i : J,A i z
    have hBG := ColdStartV13.GaussianSobolevGrowth.growth_finset_sum univ A (fun i _=>hAp i)
    have hBC : Continuous B := continuous_finsetSum _ (fun i _=>by dsimp [A]; fun_prop)
    have hB := (memLp_two_iff_integrable_sq hBC.stronglyMeasurable.aestronglyMeasurable).mpr
      (by simpa only [pow_two] using (hBG.mul hBG).integrable (hBC.measurable.mul hBC.measurable))
    refine ⟨B,hB,fun t ht z=>?_⟩
    rw [hg j t ht z]
    have hSq : 1+‖Ψ t z‖^2≤(1+2*K^2)*(1+‖z‖^2) := by
      have hh := pow_le_pow_left₀ (norm_nonneg _) (hK' t ht z) 2
      have H : (1+‖z‖)^2≤2*(1+‖z‖^2) := by nlinarith [sq_nonneg (‖z‖-1)]
      rw [mul_pow] at hh
      nlinarith [mul_le_mul_of_nonneg_left H (sq_nonneg K),sq_nonneg ‖z‖]
    calc
      _ = ‖∑ i : J,(Q j (Ψ t z)) i • basisDir i‖ := by
        rw [ColdStartV13.ImplicitRowStarCML.basisDir_sum]
      _ ≤ ∑ i : J,‖(Q j (Ψ t z)) i • basisDir i‖ := norm_sum_le ..
      _ ≤ B z := by
        apply sum_le_sum
        intro i _
        have hn : ‖(basisDir i : Y)‖=1 := by simp [basisDir]
        rw [norm_smul,hn,mul_one,Real.norm_eq_abs]
        change |q j i (Ψ t z)|≤A i z
        exact (hp i (Ψ t z)).trans ((mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hSq (k i)) (hc i)).trans_eq (by dsimp [A]; rw [mul_pow,mul_assoc]))
  refine ⟨fun j t=>?_,hDer,hEn⟩
  by_cases ht : t∈unit
  · obtain ⟨A,hA,hA'⟩ := hEn j
    have hΨm := aeMeasurable_of_same_map (gaussian I) (Ψ t) (hPres t ht)
    have hgM : AEStronglyMeasurable (g j t) (gaussian I) := by
      rw [funext (hg j t ht)]
      exact (((hQ j).continuous.measurable.comp_aemeasurable hΨm)).aestronglyMeasurable
    exact hA.mono' hgM (ae_of_all _ (hA' t ht))
  · rw [show g j t=(fun _ : X=>(0:Y)) from funext (fun _=>by simp [g,rawClockProfile,ht])]
    exact memLp_const _

end
end ColdStartV13.ClockOrbitEnvelope
#print axioms ColdStartV13.ClockOrbitEnvelope.orbit_affine_bound
#print axioms ColdStartV13.ClockOrbitEnvelope.clockJet_all_growth
#print axioms ColdStartV13.ClockOrbitEnvelope.rawClockProfile_envelopes
