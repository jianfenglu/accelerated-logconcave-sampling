import ColdStartV13.VisitTerminalAEMaterial
/-! Sum over the actual material coordinates before paying the coefficient
estimate. The total energy does not acquire any output-dimension factor.
Only a.e. intermediate time slices have to be integrable. -/
namespace ColdStartV13.VisitTerminalMaterialSum
open MeasureTheory ProbabilityTheory Filter Set Finset InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientLieDivergence ColdStartV13.VisitCoefficientMaterialAdjoint
open ColdStartV13.VisitCoefficientArrayCurvature ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitTerminalAEMaterial
open scoped Topology ENNReal
noncomputable section
variable {m d : ℕ} {M : Type*} [Fintype M]
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "γ" => stdGaussian X

theorem summed_endpoint (μ : Measure X) [IsProbabilityMeasure μ] {β a b : ℝ}
    (hb : 0<β) (hβ : β^2<1) (hkl : klDiv μ γ≠⊤) (hab : a≤b)
    (e h : ℝ→Fin m→ℝ) {J : Set ℝ} (hc : IsCompact J) (hJ : ∀ t∈Icc a b,J∈𝓝 t)
    (he : ∀ s∈J,∀ k,HasDerivAt (fun r=>e r k) (h s k) s)
    (hh : ∀ k,ContinuousOn (fun s=>h s k) J) (hlen : ∀ s∈J,(∑k,e s k^2)=β^2)
    (B : M→Y→ℝ) (hB : ∀i,ContDiff ℝ 1 (B i)) (N : M→Y→Y) (hN : ∀i,ContDiff ℝ 2 (N i))
    (H : ℝ→ℝ) (hiH : IntegrableOn H (Ioc a b)) :
    let ρ := volume.restrict (Ioc a b)
    let law := fun s=>(sourceRetainedJoint μ (axis β (e s)) β).fst
    let E := fun i s=>residual μ β (e s) (B i) (N i)
    let w := fun s=>velocity μ β (e s) (h s)
    let U := fun i s y=>fderiv ℝ (B i) y (w s y) - rowAdjoint (arrayV μ β (e s))
      (correctedRow μ β (e s) (h s) (N i)) y
    let P := fun i s=>∫ y,(U i s y)^2 ∂law s
    (∀i, Integrable (fun y=>(E i a y)^2) (law a)) →
    (∀i,AEStronglyMeasurable (P i) ρ) →
    (∀ᵐ s ∂ρ,(∀i,Integrable (fun y=>(U i s y)^2) (law s)) ∧
      (∫ y,∑ i,(U i s y)^2 ∂law s)≤H s) →
    Integrable (fun y=>∑ i,(E i b y)^2) (law b) ∧
    (∫ y,∑ i,(E i b y)^2 ∂law b)≤
      2*(∫ y,∑ i,(E i a y)^2 ∂law a) + 4*(b-a)*(∫ s in Ioc a b,H s) := by
  intro ρ law E w U P h0 hP hU
  have hsum : ∀ᵐ s ∂ρ,(∑ i,P i s)≤H s := hU.mono fun s hs=> by
    rw [integral_finsetSum _ (fun i _=>hs.1 i)] at hs
    exact hs.2
  have hnon (i : M) (s : ℝ) : 0≤P i s := integral_nonneg fun _=>sq_nonneg _
  have hI (i : M) : Integrable (P i) ρ := hiH.mono' (hP i) (hsum.mono fun s hs=> by
    rw [Real.norm_of_nonneg (hnon i s)]
    exact (Finset.single_le_sum (fun j _=>hnon j s) (Finset.mem_univ i)).trans hs)
  have hEnd (i : M) := material_endpoint μ hb hβ hkl hab e h hc hJ he hh hlen (B i) (hB i) (N i) (hN i)
    (P i) (hI i) (h0 i) (hU.mono fun s hs=>⟨hs.1 i,le_rfl⟩)
  refine ⟨integrable_finsetSum _ (fun i _=>(hEnd i).1),?_⟩
  rw [integral_finsetSum _ (fun i _=>(hEnd i).1),integral_finsetSum _ (fun i _=>h0 i)]
  have hA := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(hEnd i).2)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at hA
  apply hA.trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [←integral_finsetSum _ (fun i _=>hI i)]
  exact integral_mono_ae (integrable_finsetSum _ (fun i _=>hI i)) hiH hsum
end
end ColdStartV13.VisitTerminalMaterialSum
#print axioms ColdStartV13.VisitTerminalMaterialSum.summed_endpoint
