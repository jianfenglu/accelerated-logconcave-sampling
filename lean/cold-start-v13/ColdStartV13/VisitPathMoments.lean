import ColdStartV13.VisitPathAccuracy

/-! Finite moments along the physical center and decoder kernels.
Nonexpansiveness transports finite second moments from a single
reference point; an actual common-tape L² fit then preserves them
along the approximate path. -/
namespace ColdStartV13.VisitPathMoments
open MeasureTheory ProbabilityTheory GaussianConvolution
open ColdStartV13.TransportFromLSI ColdStartV13.VisitPathMetric
open ColdStartV13.VisitCenterTelescope ColdStartV13.VisitCenterWasserstein ColdStartV13.VisitPathAccuracy
open ColdStartV13.GaussianPosterior ColdStartV13.GaussianObservationTwo
open scoped ENNReal ProbabilityTheory

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

theorem moment_compare (p q : Measure E) :
    eLpNorm (id : E→E) 2 p ≤ eLpNorm (id : E→E) 2 q+distance p q := by
  unfold distance
  rw [ENNReal.add_iInf]
  apply le_iInf
  intro π
  have h1 : π.1.map Prod.fst = p := π.2.1
  have h2 : π.1.map Prod.snd = q := π.2.2
  have hA : eLpNorm (id : E→E) 2 p = eLpNorm Prod.fst 2 π.1 := by
    exact (congrArg (fun μ : Measure E => eLpNorm (id : E→E) 2 μ) h1.symm).trans
      (eLpNorm_map_measure measurable_id.aestronglyMeasurable measurable_fst.aemeasurable)
  have hB : eLpNorm (id : E→E) 2 q = eLpNorm Prod.snd 2 π.1 := by
    exact (congrArg (fun μ : Measure E => eLpNorm (id : E→E) 2 μ) h2.symm).trans
      (eLpNorm_map_measure measurable_id.aestronglyMeasurable measurable_snd.aemeasurable)
  rw [hA,hB]
  change eLpNorm Prod.fst 2 π.1 ≤ eLpNorm Prod.snd 2 π.1 +
    eLpNorm (fun z : E×E => z.1-z.2) 2 π.1
  conv_lhs => rw [show (Prod.fst : E×E→E) = Prod.snd + (fun z => z.1-z.2) by
    funext z
    simp only [Pi.add_apply]
    abel]
  exact eLpNorm_add_le (by norm_num)

theorem moment_of_near (p q : Measure E) (hq : MemLp (id : E→E) 2 q)
    (hW : distance p q < ⊤) : MemLp (id : E→E) 2 p :=
  (moment_compare p q).trans_lt (ENNReal.add_lt_top.mpr ⟨hq,hW⟩)

private theorem power_moment (p : Measure E) :
    eLpNorm (id : E→E) 2 p ^ 2 = ∫⁻ z, ‖z‖ₑ^(2:ℕ) ∂p := by
  simpa only [NNReal.coe_ofNat,ENNReal.coe_ofNat,ENNReal.rpow_two,id_eq] using
    (eLpNorm_nnreal_pow_eq_lintegral (μ:=p) (p:=(2:NNReal))
      (by norm_num) (measurable_id.aestronglyMeasurable : AEStronglyMeasurable (id : E→E) p))

theorem kernel_memLp (K : Kernel E E) [IsMarkovKernel K]
    (p : Measure E) [IsProbabilityMeasure p] (hp : MemLp (id : E→E) 2 p)
    (h0 : MemLp (id : E→E) 2 (K 0))
    (hK : ∀ x, primalHalfW2Sq (K x) (K 0) ≤ ENNReal.ofReal (halfQuadraticCost x 0)) :
    MemLp (id : E→E) 2 (K ∘ₘ p) := by
  let C := (eLpNorm (id : E→E) 2 (K 0)).toReal
  have hC : ENNReal.ofReal C = eLpNorm (id : E→E) 2 (K 0) := ENNReal.ofReal_toReal h0.ne
  let F : E→ℝ := fun z => C+‖z‖
  have hF : MemLp F 2 p := (memLp_const C).add hp.norm
  have hFm : Measurable F := by unfold F; fun_prop
  have hS (x : E) : eLpNorm (id : E→E) 2 (K x) ≤ ‖F x‖ₑ := by
    have hK' : distance (K x) (K 0) ≤ ENNReal.ofReal ‖x‖ := by
      apply distance_le_of_half_cost _ _ (norm_nonneg _)
      simpa only [halfQuadraticCost,sub_zero] using hK x
    refine (moment_compare (K x) (K 0)).trans ((add_le_add le_rfl hK').trans_eq ?_)
    rw [← hC,← ENNReal.ofReal_add (by unfold C; positivity) (norm_nonneg _), ← ofReal_norm]
    simp [F,Real.norm_eq_abs,abs_of_nonneg (show 0≤C+‖x‖ by unfold C; positivity)]
  have hNormMeas : Measurable (fun z : E => ‖z‖ₑ^(2:ℕ)) := measurable_id.enorm.pow_const _
  have hbd :
      eLpNorm (id : E→E) 2 (K ∘ₘ p)^2 ≤ (eLpNorm F 2 p)^2 := by
    rw [power_moment, Measure.lintegral_bind K.aemeasurable hNormMeas.aemeasurable]
    have hh := eLpNorm_nnreal_pow_eq_lintegral (μ:=p) (p:=(2:NNReal))
      (by norm_num) hFm.aestronglyMeasurable
    rw [show eLpNorm F 2 p ^ 2 = ∫⁻ z, ‖F z‖ₑ ^ (2:ℕ) ∂p by
      simpa only [NNReal.coe_ofNat,ENNReal.coe_ofNat,ENNReal.rpow_two] using hh]
    apply lintegral_mono
    intro x
    change (∫⁻ y, ‖y‖ₑ^2 ∂K x) ≤ ‖F x‖ₑ^2
    rw [← power_moment]
    exact pow_le_pow_left' (hS x) _
  have hNorm : eLpNorm (id : E→E) 2 (K ∘ₘ p) ≤ eLpNorm F 2 p := by
    exact (ENNReal.rpow_le_rpow_iff (show (0:ℝ)<2 by norm_num)).mp
      (by simpa only [ENNReal.rpow_two] using hbd)
  exact hNorm.trans_lt hF

section Source
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem center_anchor (p : Measure E) [IsProbabilityMeasure p]
    {r : ℝ} (hr : 0<r) (t : ℝ) : MemLp (id : E→E) 2 (centerKernel p r t 0) := by
  rw [centerKernel_apply p hr]
  let Q := posterior p r (0:E)
  let γ := stdGaussian E
  obtain ⟨hQ,hQx⟩ := ColdStartV13.PosteriorMoments.position_memLp p hr (0:E)
  let := hQ
  have hG : MemLp (id : E→E) 2 γ := IsGaussian.memLp_two_id
  have hX : MemLp (Prod.fst : E×E→E) 2 (Q.prod γ) := by
    have hF : MemLp (id : E→E) 2 ((Q.prod γ).map Prod.fst) := by
      rw [Measure.map_fst_prod,measure_univ,one_smul]
      exact hQx
    exact hF.comp_of_map measurable_fst.aemeasurable
  have hY : MemLp (Prod.snd : E×E→E) 2 (Q.prod γ) := by
    have hS : MemLp (id : E→E) 2 ((Q.prod γ).map Prod.snd) := by
      rw [Measure.map_snd_prod,measure_univ,one_smul]
      exact hG
    exact hS.comp_of_map measurable_snd.aemeasurable
  unfold centerChannel blendLaw
  rw [memLp_map_measure_iff measurable_id.aestronglyMeasurable (measurable_blend _ _ _).aemeasurable]
  have hEq :
      (id : E→E) ∘ (fun w : E×E => blend t (r*Real.sqrt (t*(1-t))) 0 w.1 w.2) =
        t • (Prod.fst : E×E→E) + (r*Real.sqrt (t*(1-t))) • (Prod.snd : E×E→E) := by
    funext z
    simp only [Function.comp_apply,id_eq,blend,smul_zero,zero_add,Pi.add_apply,Pi.smul_apply]
  rw [hEq]
  exact (hX.const_smul t).add (hY.const_smul (r*Real.sqrt (t*(1-t))))

omit [SecondCountableTopology E] in
theorem posterior_anchor (p : Measure E) [IsProbabilityMeasure p]
    {r : ℝ} (hr : 0<r) : MemLp (id : E→E) 2 (posteriorKernel p r 0) := by
  rw [posteriorKernel_apply]
  exact (ColdStartV13.PosteriorMoments.position_memLp p hr (0:E)).2

open ColdStartV13.GibbsCurvature ColdStartV13.VisitRMS ColdStartV13.V13PosteriorTransport

variable [Nontrivial E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The manuscript physical fit-to-path estimate with all center
and posterior L² moments proved, not supplied. -/
theorem v13_physical_fit_path_moments {U : E→ℝ} {κ a : ℝ}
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
    distance (approx n) (trueLaw n) ≤ ENNReal.ofReal (∑ i ∈ Finset.range n, η i) ∧
    distance (posteriorKernel p (r n) ∘ₘ approx n) (posterior p 1 X) ≤
      ENNReal.ofReal (∑ i ∈ Finset.range n, η i) := by
  intro p hp K hTrue hApprox hBmap hL hE
  let := hp
  let hK (i : ℕ) : IsMarkovKernel (K i) := by
    dsimp only [K,centerKernel]
    let := posteriorKernel_markov p (hr i)
    exact Kernel.IsMarkovKernel.map _ (measurable_center_update _ _)
  let : ∀ i, IsMarkovKernel (K i) := hK
  have hc (i : ℕ) (x : E) : primalHalfW2Sq (K i x) (K i 0) ≤
      ENNReal.ofReal (halfQuadraticCost x 0) := by
    dsimp only [K]
    rw [centerKernel_apply p (hr i),centerKernel_apply p (hr i)]
    exact center_channel_nonexpansive hk ha (hr i) (hr1 i) (by positivity) (hg i).le hsc hd hLip x₀ hmode x 0
  have hStep (i : ℕ) (ν : Measure E) [IsProbabilityMeasure ν] (hν : MemLp (id : E→E) 2 ν) :
      MemLp (id : E→E) 2 (K i ∘ₘ ν) :=
    kernel_memLp (K i) ν hν (center_anchor p (hr i) _) (hc i)
  have hDirac : MemLp (id : E→E) 2 (Measure.dirac X) :=
    (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mpr (integrable_dirac (by finiteness))
  have hTrueL (i : ℕ) : MemLp (id : E→E) 2 (trueLaw i) := by
    induction i with
    | zero => exact ht0.symm ▸ hDirac
    | succ i ih => rw [hTrue i]; exact hStep i (trueLaw i) ih
  have hApproxL (i : ℕ) (hi : i≤n) : MemLp (id : E→E) 2 (approx i) := by
    induction i with
    | zero => exact ha0.symm ▸ hDirac
    | succ i ih =>
      have hlt : i<n := by omega
      have hm := hStep i (approx i) (ih hlt.le)
      refine moment_of_near (approx (i+1)) (K i ∘ₘ approx i) hm ?_
      have hBker : readKernel (gaussianPair E) (B i) = K i := by
        ext x s hs
        rw [readKernel_apply _ (hB i),hBmap i hlt]
      rw [hApprox i hlt,← hBker,readKernel_mix _ _ (hA i),readKernel_mix _ _ (hB i)]
      obtain ⟨hl,-⟩ := rms_prod_le_of_all_slices (approx i) (gaussianPair E)
        (fun z => A i z-B i z) ((hA i).sub (hB i)) (hη i hlt) (hL i hlt) (hE i hlt)
      exact (distance_le_map _ _ (hA i) (hB i)).trans_lt hl
  let P := posteriorKernel p (r n)
  let : IsMarkovKernel P := posteriorKernel_markov p (hr n)
  have hpC (x : E) : primalHalfW2Sq (P x) (P 0) ≤ ENNReal.ofReal (halfQuadraticCost x 0) := by
    dsimp only [P]
    rw [posteriorKernel_apply,posteriorKernel_apply]
    obtain ⟨h₁,h₂⟩ := v13_posterior_transport_nonexpansion hk ha (hr n) (hr1 n)
      hsc hd hLip x₀ hmode x 0
    exact h₁.trans h₂
  exact v13_physical_fit_path hk ha hsc hd hLip x₀ hmode X n r t θ η approx trueLaw
    hr hr1 hg hRad hStart ha0 ht0 A B hA hB hη hTrue hApprox hBmap hL hE
    (fun i hi => hStep i _ (hApproxL i hi.le)) (fun i _ => hStep i _ (hTrueL i))
    (kernel_memLp P _ (hApproxL n le_rfl) (posterior_anchor p (hr n)) hpC)
    (kernel_memLp P _ (hTrueL n) (posterior_anchor p (hr n)) hpC)

end Source
end
end ColdStartV13.VisitPathMoments

#print axioms ColdStartV13.VisitPathMoments.kernel_memLp
#print axioms ColdStartV13.VisitPathMoments.center_anchor
#print axioms ColdStartV13.VisitPathMoments.v13_physical_fit_path_moments
