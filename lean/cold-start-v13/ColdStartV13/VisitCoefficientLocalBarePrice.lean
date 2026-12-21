import ColdStartV13.VisitCoefficientLocalBareDirection
import ColdStartV13.VisitScheduledMarkTable

namespace ColdStartV13.VisitCoefficientLocalBarePrice
open Set Finset MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientMaterialLaw ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientNativeChartData ColdStartV13.VisitCoefficientNativeSpeeds
open ColdStartV13.VisitCoefficientQuietDirections ColdStartV13.VisitCoefficientBlockExtraction
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientSplitArray
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitProjectionWeights
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitLocalMomentumTableEnergy ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitController ColdStartV13.VisitGrid
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

open ColdStartV13.VisitCoefficientLocalBareDirection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem physical_motion_price (C : Data d) (x : X) (r : ℝ) (i : Clock C.p) (l : List (Clock C.p))
    (j : Fin (size C.p C.H)) (hj : ((physicalWeights C.p C.H).get j).1=nodePath i l)
    (ζ : Reduction C.p C.H) {s θ β p : ℝ} (hs : s∈Ioc (0:ℝ) (1/16)) (hθ : θ∈Icc (0:ℝ) 1)
    (μ : Measure X) (hp : 1≤p) (hβ : β^2=p/(1+p))
    (y : ArraySpace (Total C.p C.H+1) d) (f : X→Marks X→E) :
    let e := full β (localRetained ζ j s θ)
    let h := tangent β (localRetained ζ j s θ) (localDirection ζ j s)
    let T := chart C.frame r x i l j
    let M := marksCLM d
    let b := fun v=>f (center C.frame x i l v) (M (T v))
    let u := center C.frame x i l y
    let A := M (T y)
    let Z := z μ β (normalizedRead β e y)
    let _η := s*reduced C.p C.H ζ j
    ∀ (G : X→ℝ) (a c : ℝ),
      (∀ w,0≤G w) → (∀ k w,G (k • w)=k^2*G w) →
      (∀ v : Marks X, ‖fderiv ℝ (f u) A v‖≤c*Real.sqrt (a*(G v.fst+G v.snd))) →
      0≤a → DifferentiableAt ℝ b y → DifferentiableAt ℝ (f u) A →
      ‖fderiv ℝ b y (velocity μ β e h y)‖^2≤c^2*a*(2*s)^2*G Z := by
  intro e h T M b u A Z η G a c hG hHom hmark ha hb hf
  have h := actual_local_motion C x r i l j hj ζ hs hθ μ hp hβ y f hb hf
  rw [h]
  have h0 : G 0=0 := by simpa using hHom 0 Z
  have hmark' := hmark (WithLp.toLp 2 (0,η • Z))
  change ‖fderiv ℝ (f u) A (WithLp.toLp 2 (0,η • Z))‖≤
    c*Real.sqrt (a*(G 0+G (η • Z))) at hmark'
  rw [h0,zero_add,hHom η Z] at hmark'
  have hs' : s∈Icc (0:ℝ) (1/16) := ⟨hs.1.le,hs.2⟩
  have hβ' : 1/2≤β^2 := by rw [hβ]; apply (le_div_iff₀ (by linarith)).mpr; linarith
  have hη : η^2≤(2*s)^2 := (local_vectors (d:=d) C.p1 ζ j hs' hθ hβ').2.2.2.1
  calc
    _ ≤ (c*Real.sqrt (a*(η^2*G Z)))^2 := pow_le_pow_left₀ (norm_nonneg _) hmark' 2
    _ = c^2*a*η^2*G Z := by rw [mul_pow,Real.sq_sqrt (mul_nonneg ha (mul_nonneg (sq_nonneg η) (hG Z)))]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη (mul_nonneg (sq_nonneg _) ha)) (hG _)

#print axioms physical_motion_price
end
end ColdStartV13.VisitCoefficientLocalBarePrice
