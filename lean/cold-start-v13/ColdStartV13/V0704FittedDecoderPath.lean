import ColdStartV13.V0704FittedKernel
import ColdStartV13.V0704ExactDecoderPath
import ColdStartV13.V0704RootExactCoupling
import ColdStartV13.VisitGaussianV0704Step91ExactPathNonexpansion
import ColdStartV13.VisitGaussianV0704Step89DecoderLocalExactCoupling
import ColdStartV13.V0704PathTelescope
import ColdStartV13.V0704ValidRay
import ColdStartV13.VisitMeanForceZeroGainFittedKernelCore

/-! Measured finite-depth telescope of the fitted scalar root and the actual
local zero-output transition kernels, without choosing jointly measurable optimal
couplings. Identifying the resulting fitted law with the original comparator
tape is a separate pushforward identity. -/
namespace ColdStartV13.V0704FittedDecoderPath
open ClockScheduledHstarPrice VisitGrid VisitController ComparisonTableTree
open GibbsCurvature GaussianPosterior GaussianSobolev
open VisitGaussianV0704Step92DecoderTestTelescope (TestClose of_tape advance)
open VisitGaussianV0704Step79ExactPosteriorPath (fromPrior step step_apply)
open VisitGaussianOffTreeSolve (Valid fit)
open V0704ExactDecoderPath (rayLaw rayRadius firstGain)
open VisitMeanForceZeroGainFittedStep (kernel localChild localChild_measurable)
open MeasureTheory ProbabilityTheory
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "γ" => stdGaussian E
local notation "Γ" => Measure.prod γ γ

/-- Full fitted-kernel path test error. Each native solve costs ε₀^target once,
including the initial solve, and subsequent exact steps cost no Lipschitz inflation. -/
theorem fitted_price (target : ℕ) :
    ∃ A₀ : ℕ,∀ {d : ℕ} (C : Data d), A₀≤C.A →
    ∀ [Nontrivial (V (Fin d))] [IsProbabilityMeasure (gibbs (scaledPotential C.U C.a))]
      (x : V (Fin d)) (n : ℕ), 2*n+2≤C.k →
      TestClose (fittedLaw C x n) (rayLaw (gibbs (scaledPotential C.U C.a)) C.p C.q x n)
        (((n:ℝ)+1)*(Precision.ε₀ C.A C.k)^target) := by
  obtain ⟨Ar,hRoot⟩ := V0704RootExactCoupling.actual target
  obtain ⟨Al,hLocal⟩ := VisitGaussianV0704Step89DecoderLocalExactCoupling.actual target
  refine ⟨max Ar Al,?_⟩
  intro d C hA hDim hPrior x n hn
  let π := gibbs (scaledPotential C.U C.a)
  let ε := Precision.ε₀ C.A C.k
  let i := firstRoot C.p
  let P := fittedLaw C x
  let Q := rayLaw π C.p C.q x
  let g := VisitShift.endpoint (C.q^2)
  let F := fun j=>kernel C i 0 (path C.p j)
  let r := fun j=>radius C.q i (path C.p j)
  let K := fun j=>step π (r j) g
  have radiusBounds (j : ℕ) : 0<r j ∧ r j≤1 :=
    radius_bounds C.frame.q_pos C.frame.q_ceil i (path C.p j)
  have hg := GainSkewScalar.local_clock_gain (sq_pos_of_pos C.frame.q_pos) C.frame.q_ceil
  change 0<g ∧ g<1 ∧ Real.sqrt (1-g^2)=C.q^2 at hg
  have hga : |g|<1 := by rw [abs_of_pos hg.1]; exact hg.2.1
  have hP (j : ℕ) : IsProbabilityMeasure (P j) := fitted_probability C x j
  have hQ (j : ℕ) : IsProbabilityMeasure (Q j) :=
    V0704ExactDecoderPath.ray_probability π C.p C.frame.q_pos x j
  have hF (j : ℕ) : IsMarkovKernel (F j) := VisitMeanForceZeroGainFittedStep.kernel_markov C i 0 _
  have hK (j : ℕ) : IsMarkovKernel (K j) :=
    V0704ExactDecoderPath.step_markov π (radiusBounds j).1 g
  have hRootFit : TestClose (P 0) (Q 0) (ε^target) := by
    let y := fun z : V (Fin d)=>C.frame.rootSolve x z i
    have hy : HasLaw y (P 0) (stdGaussian (V (Fin d))) :=
      ⟨(rootSolve_measurable C.frame x i).aemeasurable,rfl⟩
    obtain ⟨T,hT,hD,hN⟩ := hRoot C ((le_max_left Ar Al).trans hA) x i
    have hT' : HasLaw T (Q 0) (stdGaussian (V (Fin d))) := hT
    let := hP 0
    let := hQ 0
    exact of_tape (stdGaussian (V (Fin d))) y T hy hT' hD hN
  have localFit {j : ℕ} (hj : j<n) (z : V (Fin d)) :
      TestClose (F j z) (K j z) (ε^target) := by
    let l := path C.p j
    have hlen : 2*l.length+2≤C.k := by
      simp only [l,path,List.length_replicate]
      omega
    have hv : Valid C (r j) (C.q^2) (1/2) :=
      valid_path C i l hlen
    let y := fun w : V (Fin d)×V (Fin d)=>localChild C i 0 l (z,w)
    let μ := (stdGaussian (V (Fin d))).prod (stdGaussian (V (Fin d)))
    have hy : HasLaw y (F j z) μ :=
      ⟨((localChild_measurable C i 0 l).comp (measurable_const.prodMk measurable_id)).aemeasurable,rfl⟩
    obtain ⟨T,hT,hD,hN⟩ := hLocal C ((le_max_right Ar Al).trans hA) hv z 0
    have hT' : HasLaw T (K j z) μ := by
      dsimp only [K]
      rw [step_apply π (radiusBounds j).1 g z,hg.2.2]
      exact hT
    have he (w : V (Fin d)×V (Fin d)) : fit C hv z w (outIndex 0)=y w :=
      congrFun (fitted_eq C hv z w) (outIndex 0)
    simp_rw [he] at hD hN
    let := hF j
    let := hK j
    have H := of_tape μ y T hy hT' hD hN
    have e : (VisitCoefficientPhysicalDyadic.base C)⁻¹=ε := (Precision.ε₀_dyadic C.k16 rfl).symm
    simpa only [e] using H
  have hRec : ∀ {j : ℕ}, j<n → Q (j+1)=K j ∘ₘ Q j := by
    intro j _
    change step π (rayRadius C.p C.q j) g ∘ₘ Q j=K j ∘ₘ Q j
    exact congrArg (fun ρ=>step π ρ g ∘ₘ Q j) (radius_at_zero_path C.p C.q j).symm
  refine V0704PathTelescope.uniform (P:=P) (Q:=Q) hP hQ hF hK (fun _=>rfl)
    hRec hRootFit localFit ?_
  intro j _ f L hL hf
  exact VisitGaussianV0704Step91ExactPathNonexpansion.step_test C (radiusBounds j).1
    (radiusBounds j).2 hga hg.1.ne' f (L:=L) hL hf

end
end ColdStartV13.V0704FittedDecoderPath
#print axioms ColdStartV13.V0704FittedDecoderPath.fitted_price
