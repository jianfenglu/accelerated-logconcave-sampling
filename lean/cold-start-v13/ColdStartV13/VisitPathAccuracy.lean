import ColdStartV13.VisitPathKernel
import ColdStartV13.VisitCenterTelescope
import ColdStartV13.VisitRMS

/-! The finite physical comparison path in §4. A uniform fixed-history
same-Gaussian fit turns into the exact mixed-law Wasserstein error.
The true center kernels telescope back to the starting posterior. -/
namespace ColdStartV13.VisitPathAccuracy
open MeasureTheory ProbabilityTheory GaussianConvolution
open ColdStartV13.GaussianPosterior ColdStartV13.GaussianObservationTwo
open ColdStartV13.TransportFromLSI ColdStartV13.VisitPathMetric ColdStartV13.VisitPathKernel
open ColdStartV13.VisitCenterWasserstein ColdStartV13.VisitCenterTelescope
open ColdStartV13.VisitCenterProjected ColdStartV13.GibbsCurvature ColdStartV13.V13PosteriorTransport
open ColdStartV13.VisitRMS
open scoped ProbabilityTheory ENNReal BigOperators
noncomputable section

section Read
variable {E T Z : Type*} [MeasurableSpace E] [MeasurableSpace T] [MeasurableSpace Z]

def readKernel (ν : Measure T) (R : E×T→Z) : Kernel E Z :=
  (Kernel.id ×ₖ Kernel.const E ν).map R

theorem readKernel_apply (ν : Measure T) [IsProbabilityMeasure ν] {R : E×T→Z}
    (hR : Measurable R) (x : E) : readKernel ν R x = ν.map (fun z => R (x,z)) := by
  rw [readKernel, Kernel.map_apply _ hR, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hR measurable_prodMk_left]
  rfl

theorem readKernel_mix (p : Measure E) [IsProbabilityMeasure p] (ν : Measure T)
    [IsProbabilityMeasure ν] {R : E×T→Z} (hR : Measurable R) :
    readKernel ν R ∘ₘ p = (p.prod ν).map R := by
  rw [readKernel,← Measure.map_comp p _ hR,← Measure.compProd_eq_comp_prod,Measure.compProd_const]

end Read

section Physical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

def gaussianPair (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure (E×E) :=
  (stdGaussian E).prod (stdGaussian E)

instance : IsProbabilityMeasure (gaussianPair E) := by unfold gaussianPair; infer_instance

def fromObservation (r t θ : ℝ) (x : E) (z : E×E) : E :=
  x+r • (t • z.1+θ • z.2)

omit [Nontrivial E] in
/-- An exact pair of observation coordinates, proved by the gain and
skew transport laws, gives the center kernel for the same tape. -/
theorem map_observation_center (p : Measure E) [IsProbabilityMeasure p]
    {r : ℝ} (hr : 0<r) (t θ : ℝ) (x : E) {Q : E×E→E×E} (hQ : Measurable Q)
    (hLaw : (gaussianPair E).map Q = (pairObservationJoint p x r t θ).fst) :
    (gaussianPair E).map (fromObservation r t θ x ∘ Q) =
      centerKernel p r (t^2+θ^2) x := by
  have hC : Measurable (fromObservation r t θ x) := by unfold fromObservation; fun_prop
  rw [← Measure.map_map hC hQ,hLaw,centerKernel_apply p hr]
  rw [Measure.fst,Measure.map_map hC measurable_fst]
  exact center_read_projected p x hr t θ

omit [Nontrivial E] in
private theorem center_markov (p : Measure E) [IsProbabilityMeasure p] {r : ℝ}
    (hr : 0<r) (t : ℝ) : IsMarkovKernel (centerKernel p r t) := by
  have hK := posteriorKernel_markov p hr
  let := hK
  exact Kernel.IsMarkovKernel.map _ (measurable_center_update r t)

/-- Exact coefficient-one physical-path budget and posterior telescope.
The initial term is included by taking the initial true law to be
`δ_X` at radius one and using `θ₀=0` for the first gain. The local
fit is evaluated in Euclidean L² with the two original Gaussian
inputs shared, rather than as a pointwise-in-noise bound. -/
theorem v13_physical_fit_path {U : E→ℝ} {κ a : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hd : Differentiable ℝ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀≤U x) (X : E) (n : ℕ)
    (r t θ η : ℕ→ℝ) (approx trueLaw : ℕ→Measure E)
    [∀ i, IsProbabilityMeasure (approx i)] [∀ i, IsProbabilityMeasure (trueLaw i)]
    (hr : ∀ i, 0<r i) (hr1 : ∀ i, r i≤1)
    (hg : ∀ i, (t i)^2+(θ i)^2<1)
    (hRad : ∀ i, r (i+1)=r i*noiseScale (t i) (θ i))
    (hStart : r 0=1) (ha0 : approx 0=Measure.dirac X) (ht0 : trueLaw 0=Measure.dirac X)
    (A B : ℕ→ E×(E×E)→E) (hA : ∀ i, Measurable (A i)) (hB : ∀ i, Measurable (B i))
    (hη : ∀ i<n, 0≤η i) :
    let p := gibbs (scaledPotential U a)
    let : IsProbabilityMeasure p := gibbs_probability (scaled_integrable ha
      (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hd.continuous x₀ hmode))
    let K := fun i => centerKernel p (r i) ((t i)^2+(θ i)^2)
    (∀ i, trueLaw (i+1)=K i ∘ₘ trueLaw i) →
    (∀ i<n, approx (i+1)=readKernel (gaussianPair E) (A i) ∘ₘ approx i) →
    (∀ i<n, ∀ x, (gaussianPair E).map (fun z => B i (x,z)) = K i x) →
    (∀ i<n, ∀ x, MemLp (fun z => A i (x,z)-B i (x,z)) 2 (gaussianPair E)) →
    (∀ i<n, ∀ x, rms (gaussianPair E) (fun z => A i (x,z)-B i (x,z))≤η i) →
    (∀ i<n, MemLp (fun x : E => x) 2 (K i ∘ₘ approx i)) →
    (∀ i<n, MemLp (fun x : E => x) 2 (K i ∘ₘ trueLaw i)) →
    MemLp (fun x : E => x) 2 (posteriorKernel p (r n) ∘ₘ approx n) →
    MemLp (fun x : E => x) 2 (posteriorKernel p (r n) ∘ₘ trueLaw n) →
    distance (approx n) (trueLaw n) ≤ ENNReal.ofReal (∑ i ∈ Finset.range n, η i) ∧
    distance (posteriorKernel p (r n) ∘ₘ approx n) (posterior p 1 X) ≤
      ENNReal.ofReal (∑ i ∈ Finset.range n, η i) := by
  intro p hp K hTrue hApprox hBmap hL hE hMA hMT hPA hPT
  let := hp
  let hK (i : ℕ) : IsMarkovKernel (K i) := center_markov p (hr i) ((t i)^2+(θ i)^2)
  let : ∀ i, IsMarkovKernel (K i) := hK
  have hLocal (i : ℕ) (hi : i<n) :
      distance (approx (i+1)) (K i ∘ₘ approx i) ≤ ENNReal.ofReal (η i) := by
    have hBker : readKernel (gaussianPair E) (B i) = K i := by
      ext x s hs
      rw [readKernel_apply _ (hB i),hBmap i hi]
    rw [hApprox i hi,← hBker, readKernel_mix _ _ (hA i), readKernel_mix _ _ (hB i)]
    obtain ⟨hl,hNorm⟩ := rms_prod_le_of_all_slices (approx i) (gaussianPair E)
      (fun z => A i z-B i z) ((hA i).sub (hB i)) (hη i hi) (hL i hi) (hE i hi)
    refine (distance_le_map _ _ (hA i) (hB i)).trans ?_
    rw [← ENNReal.ofReal_toReal hl.ne]
    exact ENNReal.ofReal_le_ofReal hNorm
  have hNc (i : ℕ) (hi : i<n) (x y : E) :
      primalHalfW2Sq (K i x) (K i y) ≤ ENNReal.ofReal (halfQuadraticCost x y) := by
    dsimp only [K]
    rw [centerKernel_apply p (hr i),centerKernel_apply p (hr i)]
    exact center_channel_nonexpansive hk ha (hr i) (hr1 i) (by positivity) (hg i).le
      hsc hd hLip x₀ hmode x y
  have hPath := accumulate_path K approx trueLaw η n hη (ha0.trans ht0.symm)
    (fun i _ => hTrue i) hLocal hMA hMT hNc
  refine ⟨hPath,?_⟩
  let : IsMarkovKernel (posteriorKernel p (r n)) := posteriorKernel_markov p (hr n)
  have hCN (x y : E) :
      primalHalfW2Sq (posteriorKernel p (r n) x) (posteriorKernel p (r n) y) ≤
        ENNReal.ofReal (halfQuadraticCost x y) := by
    rw [posteriorKernel_apply,posteriorKernel_apply]
    obtain ⟨h₁,h₂⟩ := v13_posterior_transport_nonexpansion hk ha (hr n) (hr1 n)
      hsc hd hLip x₀ hmode x y
    exact h₁.trans h₂
  have hP := posterior_center_chain p r t θ trueLaw hr hg hRad hTrue n
  have hInit : posteriorKernel p (r n) ∘ₘ trueLaw n = posterior p 1 X := by
    rw [hP,hStart,ht0]
    ext s hs
    rw [Measure.bind_apply hs (posteriorKernel p 1).aemeasurable,lintegral_dirac,posteriorKernel_apply]
  rw [← hInit]
  exact (distance_kernel_nonexpansive _ _ _ hPA hPT hCN).trans hPath

end Physical
end
end ColdStartV13.VisitPathAccuracy

#print axioms ColdStartV13.VisitPathAccuracy.map_observation_center
#print axioms ColdStartV13.VisitPathAccuracy.v13_physical_fit_path
