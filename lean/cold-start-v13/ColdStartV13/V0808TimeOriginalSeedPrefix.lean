import ColdStartV13.V0808TimeOriginalSeed
import ColdStartV13.VisitControllerWindowFTC
import ColdStartV13.OuterTableColumns

/-! The compact j=0 receiver. The position and Hessian reads may be the
literal initial chart fields: their only momentum argument is the true
original Gaussian seed mark. We take its derivative, not an externally
assigned zero error. -/
namespace ColdStartV13.V0808TimeOriginalSeedPrefix
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Interval RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.ComparisonTableTree (Frame)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.RandomLengthDisintegration (pastKernel)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitLengthDensity (law)
open ColdStartV13.VisitPathComparisonScalar (timeAvg)
open ColdStartV13.VisitControllerWindowFTC (Window onPair)
open ColdStartV13.VisitEdropInitialConditionalMarks (floor sourceZ)
noncomputable section
variable {d grid h : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "Y" => ArraySpace (Total grid (h+1)+1) d
local notation "Ω" => (X×X)×(X×Y)
local notation "I" => Icc (0:ℝ) (1/2)

theorem actual (f : Frame grid q L X) (depth : ℕ) (ξ : ℝ) (hist : Fin 0→ℝ)
    (oRead : ℝ→ℝ→Ω→X) (position : ℝ→ℝ→ℝ→Ω→X)
    (hessian : ℝ→ℝ→ℝ→Ω→(X→L[ℝ]X)) :
    let Λ := pastKernel f depth ξ 0 hist
    letI : IsProbabilityMeasure Λ := by
      change IsProbabilityMeasure (pastKernel f depth ξ 0 hist)
      rw [VisitSharpSeed.zero_phase]
      infer_instance
    let P := VisitEdropInitialCompactPhase.source (p:=grid) (h:=h) Λ
    let Z := fun (s p : ℝ) (o : Ω)=>sourceZ Λ (floor p) (o.1.2,oRead s p o)
    let Fp := fun (t s p : ℝ)=>∫ o,inner ℝ (position t s p o) (Z s p o) ∂P
    let Kp := fun (t s p : ℝ)=>∫ o,inner ℝ (Z s p o) (hessian t s p o (Z s p o)) ∂P
    let F := fun t s=>∫ p,Fp t s p ∂bracketMeasure L
    let K := fun t s=>∫ p,Kp t s p ∂bracketMeasure L
    let E := fun t s=>∫ p,(deriv (fun r=>Fp r s p) t-s*Kp t s p) ∂bracketMeasure L
    let C₀ := F 0 0
    (∀ s t,F t s=0 ∧ K t s=0 ∧ E t s=0) ∧
    (∀ s t,F t s-C₀=∫ r in (0:ℝ)..t,s*K r s+E r s) ∧
    Integrable (onPair (fun t s=>s*K t s)) (Window (law d 0) (1/2)) ∧
    Integrable (onPair E) (Window (law d 0) (1/2)) ∧
    timeAvg (law d 0) (1/2) (fun t s=>|E t s|)=0 := by
  intro Λ P Z Fp Kp F K E C₀
  have h (s p t : ℝ) : Fp t s p=0 ∧ Kp t s p=0 ∧
      HasDerivAt (fun r=>Fp r s p) (s*Kp t s p) t :=
    (V0808TimeOriginalSeed.actual f depth ξ hist (oRead s p)
      (fun t=>position t s p) (fun t=>hessian t s p) s p).2 t
  have hz (s t : ℝ) : F t s=0 ∧ K t s=0 ∧ E t s=0 := by
    have hf (p : ℝ) : Fp t s p=0 := (h s p t).1
    have hk (p : ℝ) : Kp t s p=0 := (h s p t).2.1
    have he (p : ℝ) : deriv (fun r=>Fp r s p) t=s*Kp t s p := (h s p t).2.2.deriv
    exact ⟨by simp only [F,hf,integral_zero],by simp only [K,hk,integral_zero],
      by simp only [E,he,sub_self,integral_zero]⟩
  have hK : (fun t s=>s*K t s)=fun _ _ : ℝ=>(0:ℝ) := by
    funext t s
    rw [(hz s t).2.1,mul_zero]
  have hE : E=fun _ _ : ℝ=>(0:ℝ) := funext (fun t=>funext (fun s=>(hz s t).2.2))
  have hC : C₀=0 := (hz 0 0).1
  refine ⟨hz,?_,?_,?_,?_⟩
  · intro s t
    have hr : (fun r=>s*K r s+E r s)=0 := by
      funext r
      simp [(hz s r).2.1,(hz s r).2.2]
    rw [(hz s t).1,hC,hr]
    change (0:ℝ)-0=(∫ _ in (0:ℝ)..t,(0:ℝ))
    simp only [sub_zero,intervalIntegral.integral_zero]
  · rw [hK]
    exact integrable_zero (ℝ×ℝ) ℝ _
  · rw [hE]
    exact integrable_zero (ℝ×ℝ) ℝ _
  · unfold timeAvg
    simp [hE]

end
end ColdStartV13.V0808TimeOriginalSeedPrefix
#assert_standard_axioms ColdStartV13.V0808TimeOriginalSeedPrefix.actual
