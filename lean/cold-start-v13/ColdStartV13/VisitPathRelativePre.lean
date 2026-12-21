import ColdStartV13.VisitPathMaterialPair
namespace ColdStartV13.VisitPathRelativePre
open ColdStartV13.VisitEulerianDensityPair ColdStartV13.VisitMovingPairMaterial ColdStartV13.VisitPathMaterialPair
open ColdStartV13.VisitNativePairAdjoints ColdStartV13.VisitChartDivergence ColdStartV13.VisitRelativePairAdjoint
open ColdStartV13.VisitCovectorPairTransport (spaceRead)
open ColdStartV13.VisitJointPairAdjoint
noncomputable section
set_option maxHeartbeats 650000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem local_pre (L : ℝ×E→ℝ) (p q : E→ℝ) (B V : E→E) (u v y : ℝ→E) (t : ℝ) (wy : E)
    (hy : HasDerivAt y wy t) (hL : ContDiffAt ℝ 2 L (t,y t)) (hq : ContDiff ℝ 2 (Real.log ∘ q))
    (hu : HasDerivAt u (deriv u t) t) (hv : HasDerivAt v (deriv v t) t)
    (hm : ∀ a, HasDerivAt (fun s=>spaceRead L a (s,y s))
      (fderiv ℝ (fderiv ℝ (fun z=>-Real.log (q z))) (y t) a (V (y t)) -
        dir (slice L t) (fderiv ℝ B (y t) a) (y t) - dir (div V) a (y t) -
        fderiv ℝ (Real.log ∘ p) (y t) (fderiv ℝ V (y t) a)) t) :
    HasDerivAt (fun s=>test L u v (s,y s))
      (pre p q (slice L t) B V (u t) (deriv u t) (v t) (deriv v t) (y t)) t := by
  let l := Real.log ∘ q
  let J := fun z=> -l z
  have eJ : fderiv ℝ J = fun z=>-fderiv ℝ l z := funext (fun z=>
    ((hq.differentiable (by norm_num) z).hasFDerivAt.neg).fderiv)
  have ehess (a : E) : fderiv ℝ (fderiv ℝ J) (y t) a (V (y t)) =
      -fderiv ℝ (fderiv ℝ l) (y t) a (V (y t)) := by
    rw [eJ]; exact congrArg (fun T : E→L[ℝ]E→L[ℝ]ℝ=>T a (V (y t)))
      ((((hq.fderiv_right (m:=1) (by norm_num)).differentiable_one _).hasFDerivAt.neg).fderiv)
  have H := product L t y wy hy u v (deriv u t) (deriv v t) hL hu hv _ hm
  apply H.congr_deriv
  dsimp only [pre,purePart,reaction,extra]
  change _+_+(dir (slice L t) (v t) (y t))*(fderiv ℝ (fderiv ℝ J) (y t) (u t) (V (y t)) - _ - _ - _) +
    (dir (slice L t) (u t) (y t))*(fderiv ℝ (fderiv ℝ J) (y t) (v t) (V (y t)) - _ - _ - _) = _
  rw [ehess,ehess]
  dsimp [dir,l]; ring
end
end ColdStartV13.VisitPathRelativePre
#print axioms ColdStartV13.VisitPathRelativePre.local_pre
