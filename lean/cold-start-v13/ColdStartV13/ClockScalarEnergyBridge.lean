import ColdStartV13.ClockPureSkew
import ColdStartV13.ClockMatrixInverse
import ColdStartV13.ClockMatrixEndpoint

/-! Finite tested matrix caps imply Gaussian growth, and
pointwise scalar tensor energy bounds pass to Gaussian Sobolev energies. -/
namespace ColdStartV13.ClockScalarEnergyBridge
open MeasureTheory Finset
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.CumulantMajorant ColdStartV13.ClockProductRows
open ColdStartV13.ClockPureSobolev ColdStartV13.ClockDivergenceSobolev
open ColdStartV13.ClockMatrixInverse ColdStartV13.ClockMatrixEndpoint
open private ColdStartV13.ClockProductRows.jet_smooth from ColdStartV13.ClockProductRows
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem split_single {A D : Type} [Fintype A] [Fintype D] [DecidableEq A] [DecidableEq D]
    {m : A→D→ℝ} {c : ℝ} (hm : splitBound m c) (i : A) (j : D) : |m i j|≤c := by
  let f := fun a : A=>if a=i then (1:ℝ) else 0
  let g := fun b : D=>if b=j then (1:ℝ) else 0
  have hf : energy f=1 := by simp [energy,f,ite_pow]
  have hg : energy g=1 := by simp [energy,g,ite_pow]
  have hact (a : A) : action m g a=m a j := by simp [action,g,mul_ite]
  have h := hm f g
  simpa [hact,hf,hg,f,ite_mul] using h

theorem clock_coeff_growth (ρ : ℝ) (M : Mat ι) (hM : Smooth M)
    (hcap : ∀ n,∃ c : ℝ,0≤c ∧ ∀ x,Both (jetMatrix ρ x M n) c) :
    ∀ i j,smoothGrowth ρ (M i j) := by
  intro i j
  refine ⟨hM i j,fun n d=>?_⟩
  obtain ⟨c,hc,hcM⟩ := hcap n
  refine ⟨c,hc,0,fun x=>?_⟩
  simpa [inputRows,jetMatrix] using split_single (hcM x).1 (d,i) j

theorem scalar_energy_from_pointwise (ρ : ℝ) (n : ℕ) (f : V ι→ℝ)
    (hf : smoothGrowth ρ f) {c : ℝ}
    (h : ∀ x,(∑ d : Fin n→ι,(jet ρ d f x)^2)≤c) :
    scalarEnergy ρ n f≤c := by
  have hI (d : Fin n→ι) :
      Integrable (fun x=>(jet ρ d f x)^2) (gaussian ι) := by
    have hm := (ColdStartV13.ClockProductRows.jet_smooth ρ d f hf.1).continuous.measurable
    have hg : PolyGrowth (jet ρ d f) := hf.2 n d
    simpa only [pow_two] using (hg.mul hg).integrable (hm.mul hm)
  unfold scalarEnergy
  change ∑ d : Fin n→ι, (∫ x,(jet ρ d f x)^2 ∂gaussian ι)≤c
  rw [← integral_finsetSum _ (fun d _=>hI d)]
  have hc : Integrable (fun _ : V ι=>c) (gaussian ι) := integrable_const c
  have hh := integral_mono (integrable_finsetSum _ (fun d _=>hI d)) hc h
  simpa using hh

end
end ColdStartV13.ClockScalarEnergyBridge
#print axioms ColdStartV13.ClockScalarEnergyBridge.clock_coeff_growth
#print axioms ColdStartV13.ClockScalarEnergyBridge.scalar_energy_from_pointwise
