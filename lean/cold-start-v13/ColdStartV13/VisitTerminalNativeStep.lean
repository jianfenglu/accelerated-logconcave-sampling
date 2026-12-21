import ColdStartV13.VisitTerminalMaterialENN
import ColdStartV13.VisitTerminalZero
namespace ColdStartV13.VisitTerminalNativeStep
open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientMaterialAdjoint ColdStartV13.VisitCoefficientSplitArray
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientMaterialLaw ColdStartV13.VisitCoefficientLieDivergence
open ColdStartV13.VisitCoefficientArrayCurvature ColdStartV13.VisitTerminalFullRows
open ColdStartV13.VisitTerminalMaterialENN ColdStartV13.VisitTerminalZero
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSparePrecisionSpeed
open ColdStartV13.VisitTerminalResidual
open private block from ColdStartV13.VisitCoefficientMaterialLaw
open scoped ENNReal Topology
noncomputable section
variable {m d : ℕ} {M : Type*} [Fintype M]
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "Z" => ArraySpace (m+1) d
local notation "γ" => stdGaussian X

/-- One physical coefficient increase at fixed p: its only additive source
is the true fresh retained-row cost, independent of p, and its only varying
source is the actual summed material derivative under the moving full law. -/
theorem price (μ : Measure X) [IsProbabilityMeasure μ] (hKL : klDiv μ γ≠⊤)
    (v₀ v₁ : Fin m→ℝ) (hv₀ : (∑i,v₀ i^2)=1) {b₀ b₁ p a b : ℝ}
    (hb₀ : b₀^2≤1/128) (hp : 10≤p) (hab : a≤b) (e h : ℝ→Fin (m+1)→ℝ)
    {J : Set ℝ} (hc : IsCompact J) (hJ : ∀t∈Icc a b,J∈𝓝 t)
    (he : ∀s∈J,∀k,HasDerivAt (fun r=>e r k) (h s k) s)
    (hh : ∀k,ContinuousOn (fun s=>h s k) J) (hlen : ∀s∈J,(∑k,e s k^2)=(precisionGain p)^2)
    (hstart : e a=coeff v₀ b₀ (√(spareVariance (b₀^2) p))) (hstop : e b=coeff v₁ b₁ (√(spareVariance (b₁^2) p)))
    (B : M→Y→ℝ) (N : M→Y→Y) (hB : ∀i,ContDiff ℝ 1 (B i)) (hN : ∀i,ContDiff ℝ 2 (N i))
    (hZero : b₀=0 ∨ ∀i x j,v₀ j=0 ∨ block (N i x) j=0)
    (C : ℝ→ℝ≥0∞) (hC : AEMeasurable C (volume.restrict (Ioc a b))) :
    let β := precisionGain p
    let ρ := volume.restrict (Ioc a b)
    let law := fun s=>(sourceRetainedJoint μ (axis β (e s)) β).fst
    let w := fun s=>velocity μ β (e s) (h s)
    let U := fun i s y=>fderiv ℝ (fun z : Z=>B i (keep z)) y (w s y) -
      rowAdjoint (arrayV μ β (e s)) (correctedRow μ β (e s) (h s) (row (N i))) y
    (∀ᵐ s ∂ρ,C s≠⊤ → Integrable (fun y=>∑i,(U i s y)^2) (law s) ∧
      ENNReal.ofReal (∫ y,∑i,(U i s y)^2 ∂law s)≤C s) →
    fullEnergy μ v₁ b₁ B N p ≤ 2*zeroEnergy μ v₀ b₀ B N+ENNReal.ofReal (4*(b-a))*(∫⁻ s,C s ∂ρ) := by
  intro β ρ law w U hU
  have hp0 : 0<p := by linarith
  have hβ₀ : 0<β := Real.sqrt_pos.mpr (by positivity)
  have hβ₂ : β^2=p/(1+p) := Real.sq_sqrt (by positivity)
  have hβ : β^2<1 := by rw [hβ₂]; exact (div_lt_one₀ (by positivity)).mpr (by linarith)
  let BB := fun i (z : Z)=>B i (keep z)
  let NN := fun i=>row (N i)
  let E := fun i s=>residual μ β (e s) (BB i) (NN i)
  let G := fun s=>∫⁻ y,ENNReal.ofReal (∑i,(E i s y)^2) ∂law s
  have hBB (i : M) : ContDiff ℝ 1 (BB i) := (hB i).comp keep.contDiff
  have hNN (i : M) : ContDiff ℝ 2 (NN i) := ins.contDiff.comp ((hN i).comp keep.contDiff)
  have H := priced μ hβ₀ hβ hKL hab e h hc hJ he hh hlen BB hBB NN hNN C hC hU
  change G b ≤2*G a+_ at H
  have heq (s : ℝ) (v : Fin m→ℝ) (b' : ℝ) (hs : e s=coeff v b' (√(spareVariance (b'^2) p))) :
      G s=fullEnergy μ v b' B N p := by
    dsimp only [G,E,BB,NN,law,fullEnergy]
    rw [hs]
    apply lintegral_congr
    intro z
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>sq_nonneg _)]
    exact Finset.sum_congr rfl (fun i _=>by rw [Real.norm_eq_abs,sq_abs])
  rw [heq a v₀ b₀ hstart,heq b v₁ b₁ hstop,zero_eq μ v₀ hv₀ hb₀ hp B N
    (fun i=>(hB i).continuous.measurable) hN hZero] at H
  exact H
end
end ColdStartV13.VisitTerminalNativeStep
#print axioms ColdStartV13.VisitTerminalNativeStep.price
