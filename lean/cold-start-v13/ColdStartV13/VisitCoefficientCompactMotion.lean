import ColdStartV13.VisitCoefficientTruncation
/-! Localize differentiation under the true array law to a compact box.
All domination of a clipped, compactly supported physical residual follows
from joint continuity and a compact parameter neighborhood. -/
namespace ColdStartV13.VisitCoefficientCompactMotion
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientTransportEnergy ColdStartV13.VisitCoefficientTruncation
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitFullArraySpareDerivative
open AutoSamplingTheory.TechnicalLemmas.Analysis.Calculus.Cutoff
open ColdStartV13.RetainedWarmLikelihood
open private block from ColdStartV13.VisitCoefficientMaterialLaw
open scoped Topology
noncomputable section
variable {m d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "Γ" => stdGaussian Y

theorem read_cont {J : Set ℝ} (β : ℝ) {e : ℝ→Fin m→ℝ} (he : ∀ i,ContinuousOn (fun s=>e s i) J) :
    ContinuousOn (fun a : ℝ×Y => normalizedRead β (e a.1) a.2) (J ×ˢ univ) := by
  change ContinuousOn (fun a : ℝ×Y => β⁻¹ • (lift (e a.1)).adjoint a.2) _
  simp_rw [read_sum]
  change ContinuousOn (β⁻¹ • (fun a : ℝ×Y => ∑ j,e a.1 j • block a.2 j)) _
  apply ContinuousOn.const_smul
  apply continuousOn_finsetSum
  intro i _
  refine ((he i).comp continuous_fst.continuousOn (fun x hx=>hx.1)).smul ?_
  exact (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous.comp
    (continuous_pi (fun k => ((PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin m×Fin d => ℝ) (i,k)).continuous.comp continuous_snd))))).continuousOn

theorem w_cont {J : Set ℝ} (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hβ : β^2<1)
    {e h : ℝ→Fin m→ℝ} (he : ∀ i,ContinuousOn (fun s=>e s i) J)
    (hh : ∀ i,ContinuousOn (fun s=>h s i) J) :
    ContinuousOn (fun a : ℝ×Y => velocity μ β (e a.1) (h a.1) a.2) (J ×ˢ univ) := by
  let Z := fun a : ℝ×Y => z μ β (normalizedRead β (e a.1) a.2)
  have hz : ContinuousOn Z (J ×ˢ univ) := (z_C1 μ hβ).continuous.comp_continuousOn (read_cont _ he)
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m×Fin d=>ℝ)).symm.continuous.comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  exact ((hh i.1).comp continuous_fst.continuousOn (fun x hx=>hx.1)).mul
    ((PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin d=>ℝ) i.2).continuous.comp_continuousOn hz)

theorem wt_cont {J : Set ℝ} (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hβ : β^2<1)
    {e : ℝ→Fin m→ℝ} (he : ∀ i,ContinuousOn (fun s=>e s i) J) :
    ContinuousOn (fun a : ℝ×Y => weight μ β (e a.1) a.2) (J ×ˢ univ) :=
  (Real.continuous_exp.comp (ell_contDiff μ hβ).continuous).comp_continuousOn (read_cont _ he)

def cutD (i n : ℕ) (E D : ℝ→Y→ℝ) (t : ℝ) (y : Y) :=
  radialSmoothCutoff (rad n) y * (Real.cos (E t y/rad i)*D t y)

theorem fixed_law_slice {T W : Type*} [TopologicalSpace T] [TopologicalSpace W]
    {J : Set ℝ} {F : ℝ×T→W} {t : ℝ} (ht : t∈J) (h : ContinuousOn F (J ×ˢ univ)) :
    Continuous (fun y=>F (t,y)) := by
  have hf : ContinuousOn (fun y : T=>(t,y)) univ := (continuous_const.prodMk continuous_id).continuousOn
  have hm : MapsTo (fun y : T=>(t,y)) univ (J ×ˢ univ) := fun _ _=>⟨ht,Set.mem_univ _⟩
  exact continuousOn_univ.mp (ContinuousOn.comp (g:=F) (f:=fun y : T=>(t,y)) h hf hm)

set_option maxHeartbeats 600000 in
theorem compact_deriv (μ : Measure X) [IsProbabilityMeasure μ] {β t : ℝ} (hb : 0<β) (hβ : β^2<1)
    (e h : ℝ→Fin m→ℝ) {J : Set ℝ} (hJ : J∈𝓝 t) (hc : IsCompact J)
    (he : ∀ s∈J,∀ k,HasDerivAt (fun r => e r k) (h s k) s)
    (hh : ∀ k,ContinuousOn (fun s=>h s k) J) (hlen : ∀ s∈J,(∑ k,e s k^2)=β^2)
    (E D : ℝ→Y→ℝ) (hd : ∀ s∈J,∀ y,HasDerivAt (fun r=>E r y) (D s y) s)
    (hE : ∀ s∈J,ContDiff ℝ 1 (E s))
    (hjE : ContinuousOn (fun a : ℝ×Y=>E a.1 a.2) (J ×ˢ univ))
    (hjD : ContinuousOn (fun a : ℝ×Y=>D a.1 a.2) (J ×ˢ univ)) (i n : ℕ) :
    let f := fun s=>cut i n (E s)
    let w := velocity μ β (e t) (h t)
    let law := fun s=>(sourceRetainedJoint μ (axis β (e s)) β).fst
    HasDerivAt (fun s=>∫ y,(f s y)^2 ∂law s)
      (2*∫ y,f t y*(cutD i n E D t y+fderiv ℝ (f t) y (w y)) ∂law t) t := by
  intro f w law
  let χ := radialSmoothCutoff (rad n) (E:=Y)
  let jq := J ×ˢ (univ : Set Y)
  let U := fun a : ℝ×Y=> weight μ β (e a.1) a.2 *
    (2*f a.1 a.2*cutD i n E D a.1 a.2+(f a.1 a.2)^2*inner ℝ (velocity μ β (e a.1) (h a.1) a.2) a.2)
  have hχ := (radialSmoothCutoff_contDiff (E:=Y) (rad_pos n))
  have hclip : ContDiff ℝ 1 (clip i) := by unfold clip;fun_prop
  have hcj : ContinuousOn (fun a : ℝ×Y=> χ a.2) jq := (hχ.continuous.comp continuous_snd).continuousOn
  have hf : ContinuousOn (fun a : ℝ×Y=>f a.1 a.2) jq :=
    hcj.mul (hclip.continuous.comp_continuousOn hjE)
  have hD : ContinuousOn (fun a : ℝ×Y=>cutD i n E D a.1 a.2) jq :=
    hcj.mul ((Real.continuous_cos.comp_continuousOn (hjE.div_const _)).mul hjD)
  have hec (k : Fin m) : ContinuousOn (fun s=>e s k) J :=
    fun s hs => (he s hs k).continuousAt.continuousWithinAt
  have hU : ContinuousOn U jq := (wt_cont μ hβ hec).mul
    (((continuousOn_const.mul hf).mul hD).add ((hf.pow 2).mul
      ((w_cont μ hβ hec hh).inner continuous_snd.continuousOn)))
  let box := J ×ˢ tsupport χ
  have hbC : IsCompact box := hc.prod (radialSmoothCutoff_hasCompactSupport (E:=Y) (rad_pos n))
  have hUC : ContinuousOn U box := hU.mono (fun a ha=>⟨ha.1,Set.mem_univ _⟩)
  obtain ⟨M,hM⟩ := hbC.exists_bound_of_continuousOn hUC
  have hdcut (s : ℝ) (hjs : s∈J) (y : Y) := (((clip_deriv i (E s y)).comp s (hd s hjs y)).const_mul (χ y))
  have ht := mem_of_mem_nhds hJ
  have hct : Continuous (cutD i n E D t) := fixed_law_slice (F:=fun a : ℝ×Y => cutD i n E D a.1 a.2) ht hD
  apply squared_energy μ hb hβ e h J hJ he hlen f (cutD i n E D) hdcut
      (fun s hs => (hχ.of_le (by simp)).mul (hclip.comp (hE s hs)))
      (radialSmoothCutoff_hasCompactSupport (E:=Y) (rad_pos n)).mul_right hct (fun _=>max 0 M) (integrable_const _)
  apply ae_of_all
  intro y s hs
  by_cases hy : y∈tsupport χ
  · exact (hM (s,y) ⟨hs,hy⟩).trans (le_max_right _ _)
  · have hn : χ y=0 := image_eq_zero_of_notMem_tsupport hy
    change |weight μ β (e s) y * (2*(χ y * _)*_+(χ y * _)^2*_)| ≤ _
    simp only [hn,zero_mul,mul_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero,abs_zero]
    exact le_max_left _ _
end
end ColdStartV13.VisitCoefficientCompactMotion
#print axioms ColdStartV13.VisitCoefficientCompactMotion.compact_deriv
