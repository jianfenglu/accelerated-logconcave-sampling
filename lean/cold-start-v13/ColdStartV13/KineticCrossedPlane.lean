import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticRandomPlaneMeasure
import ColdStartV13.KineticPhysicalCurrent

/-! The precise physical inequality on v13 line 382. -/
namespace ColdStartV13.KineticCrossedPlane
open MeasureTheory ProbabilityTheory InformationTheory Filter Set InnerProductSpace
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint ColdStartV13.GaussianPosterior
open ColdStartV13.SourceShiftedPlane ColdStartV13.KineticRandomPosterior
open ColdStartV13.KineticRandomPlaneMeasure ColdStartV13.KineticPhysicalCurrent
open ColdStartV13.GibbsCurvature ColdStartV13.EntropyJacobian
open ColdStartV13.ShiftedPlane ColdStartV13.ScoreAlgebra ColdStartV13.HeatPosteriorUpper
open scoped ENNReal RealInnerProductSpace ProbabilityTheory MeasureTheory
noncomputable section
variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [mE : MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]

omit [FiniteDimensional ℝ E] mE [BorelSpace E] in
private theorem innerL2 {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {f g : A→E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun z => inner ℝ (f z) (g z)) μ :=
  (L2.integrable_inner (𝕜:=ℝ) (hf.toLp f) (hg.toLp g)).congr
    ((hf.coeFn_toLp.and hg.coeFn_toLp).mono fun z ⟨hz,hz'⟩ => by
      change inner ℝ (hf.toLp f z) (hg.toLp g z) = inner ℝ (f z) (g z)
      rw [hz,hz'])

/-- The score-plane estimate truly tests the physical momentum difference.
B is X plus independent Gaussian noise, B' is randomized from B, and
the actual mean force is given by E[P−W|X] divided by b. The bound uses
the real original Gibbs relative score rather than a new surrogate. -/
theorem physical_randomized_shifted_plane
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {U V : E→ℝ} (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    (hTail : DensityTail (normalizedDensity U))
    {m : ℝ} {L : NNReal} (hm : 0 < m) (hSC : StrongConvexOn (univ : Set E) m V)
    (hLip : LipschitzWith L (fderiv ℝ V))
    {v ξ b : ℝ} (hv : 0 < v) (hξ : 0 < ξ) (hwindow : 2*ξ*v ≤ 1) (hb : 0 < b)
    (K : Kernel E E) [IsMarkovKernel K] {X f : Ω→E} (hX : Measurable X)
    (hXL : μ.map X = gibbs U) (hf : MemLp f 2 μ) (g : E→E)
    (hg : (μ[f | mE.comap X]) =ᵐ[μ] (fun ω => b • g (X ω)))
    (hgL : MemLp g 2 (gibbs U)) :
    let p := gibbs U
    let q := gibbs V
    letI : IsProbabilityMeasure p := gibbs_probability hIU
    let σ := μ.prod (stdGaussian E)
    let Y := fun z : Ω×E => X z.1+Real.sqrt v • z.2
    let hY : Measurable Y := by dsimp only [Y]; fun_prop
    let M := σ ⊗ₘ K.comap Y hY
    let Γ := heatLaw p v ⊗ₘ K
    let d := fun z : (Ω×E)×E => Y z.1-z.2
    let l := fun z : E×E =>
      Real.log (HeatEquation.density p v z.1)-Real.log (HeatEquation.density q v z.2)
    let gap := fun x => forceGap V x (gradient V x) (g x) ξ
    let FI := fun x => ‖gradient V x-gradient U x‖^2
    Integrable (gibbsLogRatio U V) p → Integrable gap p → Integrable FI p →
      Integrable l Γ → MemLp (fun z : E×E => z.1-z.2) 2 Γ →
    (klDiv p q).toReal-(∫ x, gap x ∂p)-v*(∫ x, FI x ∂p) ≤
      (∫ z, l z ∂Γ)+(∫ z, inner ℝ (d z) (f z.1.1) ∂M)/b := by
  dsimp only
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let p := gibbs U
  let q := gibbs V
  let : IsProbabilityMeasure p := gibbs_probability hIU
  let : IsMarkovKernel (posteriorKernel p (Real.sqrt v)) := posteriorKernel_markov p (Real.sqrt_pos.mpr hv)
  let σ := μ.prod (stdGaussian E)
  let Y := fun z : Ω×E => X z.1+Real.sqrt v • z.2
  have hY : Measurable Y := by unfold Y; fun_prop
  let M := σ ⊗ₘ K.comap Y hY
  let Γ := heatLaw p v ⊗ₘ K
  let J := Γ ⊗ₘ (posteriorKernel p (Real.sqrt v)).comap Prod.fst measurable_fst
  let d := fun z : (Ω×E)×E => Y z.1-z.2
  let l := fun z : E×E =>
    Real.log (HeatEquation.density p v z.1)-Real.log (HeatEquation.density q v z.2)
  let gap := fun x => forceGap V x (gradient V x) (g x) ξ
  let FI := fun x => ‖gradient V x-gradient U x‖^2
  change Integrable (gibbsLogRatio U V) p → Integrable gap p → Integrable FI p →
    Integrable l Γ → MemLp (fun z : E×E => z.1-z.2) 2 Γ →
      (klDiv p q).toReal-(∫ x, gap x ∂p)-v*(∫ x, FI x ∂p) ≤
        (∫ z, l z ∂Γ)+(∫ z, inner ℝ (d z) (f z.1.1) ∂M)/b
  intro hLog hGap hFI hL hD
  let Φ := fun z : (Ω×E)×E => ((Y z.1,z.2),X z.1.1)
  have hΦ : Measurable Φ := by unfold Φ; fun_prop
  have hJ : M.map Φ = J := by
    have hj := randomized_gaussian_posterior μ hX hv K
    simpa only [p, q, hXL, Φ, M, σ, Y, Γ, J] using hj
  have hfst : J.map Prod.fst = Γ := Measure.fst_compProd Γ _
  have hsnd : J.map Prod.snd = p := randomized_posterior_prior p hv K
  have hG : MemLp (g ∘ Prod.snd) 2 J :=
    hgL.comp_measurePreserving ⟨measurable_snd,hsnd⟩
  have hD' : MemLp ((fun z : E×E => z.1-z.2) ∘ Prod.fst) 2 J :=
    hD.comp_measurePreserving ⟨measurable_fst,hfst⟩
  have hD'' : MemLp d 2 M :=
    hD'.comp_measurePreserving ⟨hΦ,hJ⟩
  let cross := fun a : (E×E)×E => inner ℝ (a.1.1-a.1.2) (g a.2)
  have hCross : Integrable cross J := innerL2 hD' hG
  have h := randomized_shifted_plane_cost hU hV hIU hIV hTail hm hSC hLip hv hξ hwindow K g
    hLog hGap hFI hL hCross
  change (klDiv p q).toReal-(∫ x, gap x ∂p)-v*(∫ x, FI x ∂p) ≤
    (∫ z, l z ∂Γ)+(∫ a, cross a ∂J) at h
  have hCrossMap : (∫ a, cross a ∂J) = ∫ z, inner ℝ (d z) (g (X z.1.1)) ∂M := by
    have hCM : AEStronglyMeasurable cross (M.map Φ) := by rw [hJ]; exact hCross.aestronglyMeasurable
    rw [← hJ]
    exact integral_map hΦ.aemeasurable hCM
  have hPhys := crossed_force_markov μ hX hf v b g hg K hD''
  change (∫ z, inner ℝ (d z) (f z.1.1) ∂M) = b*(∫ z, inner ℝ (d z) (g (X z.1.1)) ∂M) at hPhys
  rw [hCrossMap] at h
  rwa [hPhys,mul_div_cancel_left₀ _ hb.ne']

end
end ColdStartV13.KineticCrossedPlane

#print axioms ColdStartV13.KineticCrossedPlane.physical_randomized_shifted_plane

#assert_standard_axioms ColdStartV13.KineticCrossedPlane.physical_randomized_shifted_plane
