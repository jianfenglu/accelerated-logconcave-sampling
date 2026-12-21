import ColdStartV13.VisitTerminalMaterialMeas
import ColdStartV13.VisitTerminalMaterialSum
/-! Sum over the actual material coordinates before paying the coefficient
estimate. The total energy does not acquire any output-dimension factor.
Only a.e. intermediate time slices have to be integrable. -/
namespace ColdStartV13.VisitTerminalMaterialNative
open ColdStartV13.VisitTerminalMaterialSum ColdStartV13.VisitTerminalMaterialMeas
open ColdStartV13.VisitCoefficientResidualMotion ColdStartV13.VisitCoefficientCompactMotion
open ColdStartV13.VisitCoefficientScoreMotion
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

theorem native_sum (μ : Measure X) [IsProbabilityMeasure μ] {β a b : ℝ}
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
    Integrable (fun y=>∑ i,(E i a y)^2) (law a) →
    (∀ᵐ s ∂ρ,Integrable (fun y=>∑ i,(U i s y)^2) (law s) ∧
      (∫ y,∑ i,(U i s y)^2 ∂law s)≤H s) →
    Integrable (fun y=>∑ i,(E i b y)^2) (law b) ∧
    (∫ y,∑ i,(E i b y)^2 ∂law b)≤
      2*(∫ y,∑ i,(E i a y)^2 ∂law a) + 4*(b-a)*(∫ s in Ioc a b,H s) := by
  intro ρ law E w U h0 hU
  have hE (i : M) (s : ℝ) : ContDiff ℝ 1 (E i s) := smooth μ hβ (e s) (B i) (hB i) (N i) (hN i)
  have h0i (i : M) : Integrable (fun y=>(E i a y)^2) (law a) :=
    h0.mono' ((hE i a).continuous.pow 2).aestronglyMeasurable (ae_of_all _ (fun y=>by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact Finset.single_le_sum (fun j _=>sq_nonneg (E j a y)) (Finset.mem_univ i)))
  apply summed_endpoint μ hb hβ hkl hab e h hc hJ he hh hlen B hB N hN H hiH h0i
  · intro i
    exact native_cost μ hb hβ hab e h hJ he hh hlen (B i) (hB i) (N i) (hN i)
  · filter_upwards [hU,ae_restrict_mem measurableSet_Ioc (μ:=volume)] with s hs ht
    have hJs := mem_of_mem_nhds (hJ s ⟨ht.1.le,ht.2⟩)
    refine ⟨fun i=>?_,hs.2⟩
    have hec (k) : ContinuousOn (fun s=>e s k) J := fun s hs=>(he s hs k).continuousAt.continuousWithinAt
    have hd := (joint μ hβ e h hec hh (B i) (hB i) (N i) (hN i)).2
    have hM : Continuous (motion μ β (e s) (h s) (N i)) := fixed_law_slice hJs hd
    have hw : Continuous (w s) := (velocity_C2 μ hβ (e s) (h s)).continuous
    have hEq : U i s=fun y=>motion μ β (e s) (h s) (N i) y+fderiv ℝ (E i s) y (w s y) := by
      funext y
      have H' := actual_material_adjoint μ hβ e (h s) (he s hJs)
        (Filter.mem_of_superset (hJ s ⟨ht.1.le,ht.2⟩) (fun r hr=>hlen r hr)) (B i) ((hB i).differentiable one_ne_zero) (N i) (hN i) y
      rw [(time μ hβ e (h s) (he s hJs) (B i) (N i) y).deriv] at H'
      exact H'.symm
    have hUc : Continuous (U i s) := hEq ▸ hM.add (((hE i s).continuous_fderiv (by norm_num)).clm_apply hw)
    exact hs.1.mono' (hUc.pow 2).aestronglyMeasurable (ae_of_all _ (fun y=>by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact Finset.single_le_sum (fun j _=>sq_nonneg (U j s y)) (Finset.mem_univ i)))
end
end ColdStartV13.VisitTerminalMaterialNative
#print axioms ColdStartV13.VisitTerminalMaterialNative.native_sum
