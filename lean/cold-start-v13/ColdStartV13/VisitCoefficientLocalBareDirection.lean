import ColdStartV13.VisitCoefficientScheduledMaterial
import ColdStartV13.VisitScheduledMarkTable

namespace ColdStartV13.VisitCoefficientLocalBareDirection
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

def marksCLM (d : ℕ) : V (Option Bool×Fin d)→L[ℝ] Marks (Space d) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space d)).symm.toContinuousLinearMap).comp
    ((projectBlock (ι:=Fin d) (some false)).prod (projectBlock (ι:=Fin d) (some true)))

theorem marksCLM_active (z : X) :
    marksCLM d (includeBlock (some true) z) = WithLp.toLp 2 (0,z) := by
  apply WithLp.ofLp_injective
  apply Prod.ext <;> ext i <;> simp [marksCLM,comp_apply,includeBlock_apply,projectBlock]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The full native material velocity moves only the current G row
once read in the frozen local fibre. The actual preceding center
is constant on that line, not artificially frozen before proving it. -/
theorem actual_local_motion (C : Data d) (x : X) (r : ℝ) (i : Clock C.p) (l : List (Clock C.p))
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
    let η := s*reduced C.p C.H ζ j
    DifferentiableAt ℝ b y → DifferentiableAt ℝ (f u) A →
      fderiv ℝ b y (velocity μ β e h y) =
        fderiv ℝ (f u) A (WithLp.toLp 2 (0,η • Z)) := by
  intro e h T M b u A Z η hb hf
  have hhβ : 1/2≤β^2 := by
    rw [hβ]
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  obtain ⟨_,_,_,_,_,hP,_⟩ := local_vectors (d:=d) C.p1 ζ j ⟨hs.1.le,hs.2⟩ hθ hhβ
  let v := lift h Z
  have hquiet : quiet j v := tangent_quiet ζ j β s θ Z
  have hT := (VisitCoefficientNativeChartData.native C x r i l j hj ζ β s θ).1
  have hDT : fderiv ℝ T y v=η • includeBlock (some true) Z := by
    rw [restricted C.frame r x i l j hj y v hquiet (hT.differentiable (by simp) y)]
    change (localP j).comp (lift h) Z=_
    rw [hP,smul_apply]
  have hM : M (fderiv ℝ T y v)=WithLp.toLp 2 (0,η • Z) := by
    rw [hDT,←map_smul,marksCLM_active]
  have hline : (fun t : ℝ=>b (y+t • v))=(fun t : ℝ=>f u (M (T (y+t • v)))) := by
    funext t
    change f (center C.frame x i l (y+t • v)) (M (T (y+t • v)))=_
    rw [translated C.frame x i l j hj y v hquiet]
  have hv : HasDerivAt (fun t : ℝ=>y+t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y
  have hb' := hb.hasFDerivAt
  have ht' := (hT.differentiable (by simp) y).hasFDerivAt
  have hm := M.hasFDerivAt.comp y ht'
  have hfm := hf.hasFDerivAt.comp y hm
  have hr : HasDerivAt (fun t : ℝ=>f u (M (T (y+t • v))))
      (fderiv ℝ (f u) A (M (fderiv ℝ T y v))) 0 := by
    have hfm' : HasFDerivAt (f u ∘ M ∘ T) ((fderiv ℝ (f u) A).comp (M.comp (fderiv ℝ T y))) (y+(0:ℝ) • v) := by simpa only [zero_smul,add_zero] using hfm
    change HasDerivAt ((f u ∘ M ∘ T) ∘ (fun t : ℝ=>y+t • v)) _ 0
    exact hfm'.comp_hasDerivAt 0 hv
  have hl : HasDerivAt (fun t : ℝ=>b (y+t • v)) (fderiv ℝ b y v) 0 := by
    have hb'' : HasFDerivAt b (fderiv ℝ b y) (y+(0:ℝ) • v) := by
      simpa only [zero_smul,add_zero] using hb'
    exact hb''.comp_hasDerivAt 0 hv
  rw [hline] at hl
  have heq := hl.unique hr
  rw [hM] at heq
  exact heq

#print axioms actual_local_motion
end
end ColdStartV13.VisitCoefficientLocalBareDirection
