import ColdStartV13.VisitTerminalNativeStep
import ColdStartV13.VisitTerminalAverage
import ColdStartV13.VisitTerminalNativeHessian
namespace ColdStartV13.VisitTerminalOneCoefficient
open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Set Filter
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientMaterialAdjoint ColdStartV13.VisitCoefficientSplitArray
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientMaterialLaw ColdStartV13.VisitCoefficientLieDivergence
open ColdStartV13.VisitCoefficientArrayCurvature ColdStartV13.VisitTerminalFullRows
open ColdStartV13.VisitTerminalNativeStep ColdStartV13.VisitTerminalZero
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSparePrecisionSpeed
open ColdStartV13.VisitTerminalResidual ColdStartV13.VisitTerminalAverage
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitTerminalNativeHessian
open private block from ColdStartV13.VisitCoefficientMaterialLaw
open scoped ENNReal NNReal Topology
noncomputable section
variable {m d : ℕ} {M : Type*} [Fintype M]
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "Z" => ArraySpace (m+1) d
local notation "γ" => stdGaussian X

def material (μ : Measure X) (β : ℝ) (e h : Fin (m+1)→ℝ) (B : Y→ℝ) (N : Y→Y) (y : Z) :=
  fderiv ℝ (fun z : Z=>B (keep z)) y (velocity μ β e h y)-
    rowAdjoint (arrayV μ β e) (correctedRow μ β e h (row N)) y

theorem from_native_window (μ : Measure X) [IsProbabilityMeasure μ] (hKL : klDiv μ γ≠⊤)
    (v₀ v₁ : Fin m→ℝ) (hv₀ : (∑i,v₀ i^2)=1) (hv₁ : (∑i,v₁ i^2)=1)
    {b₀ b₁ p₀ a b : ℝ} (hb₀ : b₀^2≤1/128) (hb₁ : b₁^2≤1/128) (hp : 10≤p₀) (hab : a≤b)
    (e h : ℝ→ℝ→Fin (m+1)→ℝ)
    (B : M→Y→ℝ) (N : M→Y→Y) (hB : ∀i,ContDiff ℝ 1 (B i)) (hN : ∀i,ContDiff ℝ 2 (N i))
    (hZero : b₀=0 ∨ ∀i x j,v₀ j=0 ∨ block (N i x) j=0)
    (C : ℝ→ℝ→ℝ≥0∞) (hCM : Measurable (Function.uncurry C)) (P : ℝ→ℝ≥0∞) :
    let ν := volume.restrict (Icc p₀ (p₀+1))
    let ρ := volume.restrict (Ioc a b)
    (∀ᵐ p ∂ν, ∃J : Set ℝ, IsCompact J ∧ (∀t∈Icc a b,J∈𝓝 t) ∧
      (∀s∈J,∀k,HasDerivAt (fun r=>e p r k) (h p s k) s) ∧
      (∀k,ContinuousOn (fun t=>h p t k) J) ∧
      (∀t∈J,(∑k,e p t k^2)=(precisionGain p)^2) ∧
      e p a=coeff v₀ b₀ (√(spareVariance (b₀^2) p)) ∧ e p b=coeff v₁ b₁ (√(spareVariance (b₁^2) p))) →
    (∀ᵐ p ∂ν,∀ᵐ s ∂ρ,C p s≠⊤ →
      let β := precisionGain p
      let law := (sourceRetainedJoint μ (axis β (e p s)) β).fst
      let F := fun y=>∑i,(material μ β (e p s) (h p s) (B i) (N i) y)^2
      Integrable F law ∧ ENNReal.ofReal (∫ y,F y ∂law) ≤ C p s) →
    (∀ᵐ s ∂ρ,(∫⁻ p,C p s ∂ν)≤P s) →
    fullEnergy μ v₁ b₁ B N p₀ ≤ 2*zeroEnergy μ v₀ b₀ B N+
      ENNReal.ofReal (4*(b-a))*(∫⁻ s,P s ∂ρ) := by
  intro ν ρ hpath hU hP
  let c : ℝ≥0 := ⟨4*(b-a),by positivity⟩
  have hcoef : (c : ℝ≥0∞)=ENNReal.ofReal (4*(b-a)) := ENNReal.ofReal_coe_nnreal.symm
  rw [←hcoef]
  let : SFinite ρ := by dsimp [ρ];infer_instance
  apply terminal_from_material μ v₁ hv₁ hb₁ hp hKL B N (fun i=>(hB i).continuous.measurable) hN ρ C hCM c
    (zeroEnergy μ v₀ b₀ B N) P _ hP
  filter_upwards [hpath,hU,ae_restrict_mem measurableSet_Icc (μ:=volume)] with p hm hu hpp
  obtain ⟨_,hc,hJ,he,hh,hlen,hstart,hstop⟩ := hm
  have hM : Measurable (C p) := hCM.comp (measurable_const.prodMk measurable_id)
  rw [hcoef]
  exact price μ hKL v₀ v₁ hv₀ hb₀ (hp.trans hpp.1) hab (e p) (h p) hc hJ he hh hlen hstart hstop B N hB hN
    hZero (C p) hM.aemeasurable hu

end
end ColdStartV13.VisitTerminalOneCoefficient
#print axioms ColdStartV13.VisitTerminalOneCoefficient.from_native_window
