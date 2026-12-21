import ColdStartV13.VisitGeneralSelectedGrowth
import ColdStartV13.VisitGeneralSelectedMeasurable
import ColdStartV13.VisitGeneralPolynomialJointAdjoint
import ColdStartV13.VisitAdjointRootGrowth
import ColdStartV13.VisitAdjointSourceCostMeasurable
import ColdStartV13.VisitActualClockWindowSupport

namespace ColdStartV13.VisitGeneralActualWindowAdjoint
open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.VisitPositionHessianRoot
open ColdStartV13.VisitPositionAugmentedHessian
open ColdStartV13.VisitRectangularPositionAdjoint (sourceR)
open ColdStartV13.VisitMatrixPositionCutoff (localDiv jetCost scoreCost)
open ColdStartV13.VisitDerivativeBump
open ColdStartV13.VisitGeneralSelectedField
open ColdStartV13.VisitGeneralSelectedSmooth (selectedBlock_C2)
open ColdStartV13.VisitGeneralSelectedGrowth (actual_source_clock_polynomial)
open ColdStartV13.VisitGeneralSelectedMeasurable
open ColdStartV13.VisitGeneralPolynomialJointAdjoint
open ColdStartV13.VisitActualClockWindowSupport
open ColdStartV13.VisitAdjointRootGrowth
open ColdStartV13.VisitAdjointSourceCostMeasurable
open scoped ContDiff Gradient ENNReal RealInnerProductSpace Topology
noncomputable section
set_option maxSynthPendingDepth 16
set_option synthInstance.maxSize 1024
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
local notation "X" => V I
local notation "S" => X×X
local notation "Γ" => stdGaussian X
local notation "vol" => (volume : Measure X)

omit [DecidableEq I] in
set_option maxHeartbeats 650000 in
theorem selected_input_data
    (L : ℝ→S→ℝ) (a : ℝ) (t : ℝ→ℝ) (ht : Measurable t)
    (ht₀ : ∀ p∈Icc a (a+1),0≤t p)
    (χ : ℝ→ℝ) (hχ : ∀ p,χ p≤1)
    (hL : ∀ p∈Icc a (a+1), ContDiff ℝ 2 (L p)) (n : ℕ) {C : ℝ} (hC : 1≤C)
    (hSmooth : ∀ p∈Icc a (a+1),ContDiff ℝ 3 (momScore (L p)))
    (hD1 : StronglyMeasurable (fun q : ℝ×S=>fderiv ℝ (momScore (L q.1)) q.2))
    (hD2 : StronglyMeasurable (fun q : ℝ×S=>fderiv ℝ (fderiv ℝ (momScore (L q.1))) q.2))
    (hD3 : StronglyMeasurable (fun q : ℝ×S=>fderiv ℝ (fderiv ℝ (fderiv ℝ (momScore (L q.1)))) q.2))
    (hGrow : ∀ p∈Icc a (a+1),∀ z : S,
      ‖fderiv ℝ (momScore (L p)) z‖≤C*(1+‖z‖)^n ∧
      ‖fderiv ℝ (fderiv ℝ (momScore (L p))) z‖≤C*(1+‖z‖)^n ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (momScore (L p)))) z‖≤C*(1+‖z‖)^n) :
    let T := selectedBlock (fun p=>momScore (L p)) t a χ
    let G := (bumpLaw a χ).real univ*(∫ z : X,(1+‖z‖)^n ∂Γ)
    (∀ o, ContDiff ℝ 2 (T o)) ∧ (∀ o x,(T o x).adjoint=T o x) ∧
      StronglyMeasurable (fun z : S=>T z.2 z.1) ∧
      StronglyMeasurable (fun z : S=>fderiv ℝ (T z.2) z.1) ∧
      (∀ z : S, ‖T z.2 z.1‖≤(C*G)*(1+‖z‖)^n ∧
        ‖fderiv ℝ (T z.2) z.1‖≤(C*G)*(1+‖z‖)^n) := by
  intro T G
  let w := fun p=>momScore (L p)
  let L' := fun p => L (clipPrecision a p)
  let w' := fun p => momScore (L' p)
  let C' : ℝ×S →ℝ×S := fun q=>(clipPrecision a q.1,q.2)
  have hC' : Measurable C' := ((clipPrecision_measurable a).comp measurable_fst).prodMk measurable_snd
  have hEqual : selectedBlock w' t a χ = T := by
    funext o x
    change (∫ q,retainedBlock w' t o x q ∂(bumpLaw a χ).prod Γ) =
      (∫ q,retainedBlock w t o x q ∂(bumpLaw a χ).prod Γ)
    apply integral_congr_ae
    have hu : ∀ᵐ q : ℝ×X ∂(bumpLaw a χ).prod Γ,q.1∈Icc a (a+1) :=
      (measurePreserving_fst (μ:=bumpLaw a χ) (ν:=Γ)).quasiMeasurePreserving.ae (bumpLaw_supported a χ)
    filter_upwards [hu] with p hp
    simp only [retainedBlock,w',L',w,clipPrecision_eq hp]
  have hSw (p : ℝ) : ContDiff ℝ 3 (w' p) := hSmooth _ (clipPrecision_mem a _)
  have hS2 (p : ℝ) : ContDiff ℝ 2 (w' p) := (hSw p).of_le (by norm_num)
  have hG3 (p : ℝ) (z : S) :
      ‖fderiv ℝ (w' p) z‖≤C*(1+‖z‖)^n ∧
      ‖fderiv ℝ (fderiv ℝ (w' p)) z‖≤C*(1+‖z‖)^n ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (w' p))) z‖≤C*(1+‖z‖)^n :=
    hGrow _ (clipPrecision_mem a _) z
  have hCp : 0≤C := by linarith
  have hLocal (x y : X) (hy : y∈Metric.ball x 1) (z : X) :
      C*(1+‖(y,z)‖)^n≤(C*(2+‖x‖)^n)*(1+‖z‖)^n := by
    have h₁ := Metric.mem_ball.mp hy
    rw [dist_eq_norm] at h₁
    have hy' : ‖y‖≤‖y-x‖+‖x‖ := by simpa only [sub_add_cancel] using norm_add_le (y-x) x
    have hyz : ‖(y,z)‖≤(1+‖x‖)+‖z‖ := by
      rw [Prod.norm_def,max_le_iff]
      exact ⟨by linarith [norm_nonneg z],le_add_of_nonneg_left (by positivity)⟩
    have hz : 1+‖(y,z)‖≤(2+‖x‖)*(1+‖z‖) := by
      nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg z),norm_nonneg z]
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz n) hCp
    rw [mul_pow] at h
    exact h.trans_eq (by ring)
  have hm1 : StronglyMeasurable (fun q : ℝ×S=>fderiv ℝ (w' q.1) q.2) := by
    simpa only [Function.comp_def,C',w',L'] using hD1.comp_measurable hC'
  have hm2 : StronglyMeasurable (fun q : ℝ×S=>fderiv ℝ (fderiv ℝ (w' q.1)) q.2) := by
    simpa only [Function.comp_def,C',w',L'] using hD2.comp_measurable hC'
  have hm3 : StronglyMeasurable (fun q : ℝ×S=>fderiv ℝ (fderiv ℝ (fderiv ℝ (w' q.1))) q.2) := by
    simpa only [Function.comp_def,C',w',L'] using hD3.comp_measurable hC'
  have hSelected (o : X) := selectedBlock_C2 t χ o w' ht ht₀ hχ hSw hm1 hm2 hm3 (fun x=>by
      refine ⟨Metric.ball x 1,Metric.ball_mem_nhds _ zero_lt_one,C*(2+‖x‖)^n,n,by positivity,?_⟩
      intro p _ y hy z
      obtain ⟨h₁,h₂,h₃⟩ := hG3 p (y,z)
      exact ⟨h₁.trans (hLocal x y hy z),h₂.trans (hLocal x y hy z),h₃.trans (hLocal x y hy z)⟩)
  have hT (o : X) : ContDiff ℝ 2 (T o) := hEqual ▸ (hSelected o).1
  have hSym (o x : X) : (T o x).adjoint=T o x := by
    rw [←hEqual]
    exact selectedBlock_adjoint_eq L' t a χ x o
      (ae_of_all _ fun p=>hL _ (clipPrecision_mem a _)) ((hSelected o).2.1 x)
  obtain ⟨hT₀,hT₁⟩ := source_clock_joint_measurable w' a t ht χ hχ hS2
    hm1 hm2 (fun o=>(hSelected o).2.2)
  rw [hEqual] at hT₀ hT₁
  have hTG := actual_source_clock_polynomial w' t ht₀ χ hχ
    (fun p _=>hS2 p) (fun o=>(hSelected o).2.2) n hCp
    (fun p _ z=>⟨(hG3 p z).1,(hG3 p z).2.1⟩)
  rw [hEqual] at hTG
  exact ⟨hT,hSym,hT₀,hT₁,hTG⟩

#print axioms selected_input_data

end
end ColdStartV13.VisitGeneralActualWindowAdjoint
