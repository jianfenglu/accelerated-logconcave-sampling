import ColdStartV13.VisitCoefficientLocalBarePrice

namespace ColdStartV13.VisitCoefficientBareOutputMotion
open Set Finset MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientMaterialLaw ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientNativeChartData
open ColdStartV13.VisitCoefficientQuietDirections ColdStartV13.VisitCoefficientBlockExtraction
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientSplitArray
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientPhysicalChart
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitProjectionWeights
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitLocalMomentumTableEnergy ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitCoefficientLocalBareDirection ColdStartV13.VisitCoefficientLocalBarePrice
open scoped ContDiff
noncomputable section
variable {d : ℕ} {E I : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "X" => Space d

/-- Native coordinate motion cost of a genuinely jointly smooth
physical mark. An isometric zero-padding of the mark costs nothing;
the physical motion has already been restricted to the true G row. -/
theorem output_bound (C : Data d) (x : X) (r : ℝ) (i : Clock C.p) (l : List (Clock C.p))
    (j : Fin (size C.p C.H)) (hj : ((physicalWeights C.p C.H).get j).1=nodePath i l)
    (ζ : Reduction C.p C.H) {s θ β p : ℝ} (hs : s∈Ioc (0:ℝ) (1/16)) (hθ : θ∈Icc (0:ℝ) 1)
    (μ : Measure X) (hp : 1≤p) (hβ : β^2=p/(1+p))
    (f : X→Marks X→E) (hf : ContDiff ℝ 1 (fun z : X×Marks X=>f z.1 z.2))
    (Q : E→L[ℝ]V I) (hQ : ∀ w,‖Q w‖≤‖w‖) :
    let e := full β (localRetained ζ j s θ)
    let h := tangent β (localRetained ζ j s θ) (localDirection ζ j s)
    let T := chart C.frame r x i l j
    let M := marksCLM d
    let b := fun v=>f (center C.frame x i l v) (M (T v))
    let B := fun (k : I) v=>Q (b v) k
    (∀ k,ContDiff ℝ 1 (B k)) ∧
      ∀ (y : ArraySpace (Total C.p C.H+1) d) (G : X→ℝ) (a c : ℝ),
        let x' := center C.frame x i l y
        let A := M (T y)
        let Z := z μ β (normalizedRead β e y)
        (∀ w,0≤G w) → (∀ k w,G (k • w)=k^2*G w) →
        (∀ v : Marks X, ‖fderiv ℝ (f x') A v‖≤c*Real.sqrt (a*(G v.fst+G v.snd))) → 0≤a →
        (∑ k,(VisitCoefficientScheduledMaterial.motion μ β e h B k y)^2)≤c^2*a*(2*s)^2*G Z := by
  intro e h T M b B
  have hT := (VisitCoefficientNativeChartData.native C x r i l j hj ζ β s θ).1
  have hc : ContDiff ℝ 1 (center C.frame x i l) := (center_smooth C x i l).of_le (by simp)
  have hM := M.contDiff.comp (hT.of_le (show (1:WithTop ℕ∞)≤⊤ by simp))
  have hb : ContDiff ℝ 1 b := hf.comp (hc.prodMk hM)
  have hB (k : I) : ContDiff ℝ 1 (B k) := by
    let R : V I→L[ℝ]ℝ := EuclideanSpace.proj k
    change ContDiff ℝ 1 (R ∘ Q ∘ b)
    exact R.contDiff.comp (Q.contDiff.comp hb)
  refine ⟨hB,?_⟩
  intro y G a c x' A Z hG hHom hmark ha
  have hfa : ContDiff ℝ 1 (f x') := hf.comp (contDiff_const.prodMk contDiff_id)
  have hh := physical_motion_price C x r i l j hj ζ hs hθ μ hp hβ y f G a c hG hHom hmark ha
    (hb.differentiable one_ne_zero y) (hfa.differentiable one_ne_zero A)
  let v := velocity μ β e h y
  have hCoord (k : I) : VisitCoefficientScheduledMaterial.motion μ β e h B k y =
      (Q (fderiv ℝ b y v)) k := by
    change fderiv ℝ (B k) y v = _
    have h := ((EuclideanSpace.proj k).hasFDerivAt.comp y
      (Q.hasFDerivAt.comp y ((hb.differentiable one_ne_zero y).hasFDerivAt))).fderiv
    exact DFunLike.congr_fun h v
  simp_rw [hCoord]
  rw [←EuclideanSpace.real_norm_sq_eq]
  exact (pow_le_pow_left₀ (norm_nonneg _) (hQ _) 2).trans hh

#print axioms output_bound
end
end ColdStartV13.VisitCoefficientBareOutputMotion
