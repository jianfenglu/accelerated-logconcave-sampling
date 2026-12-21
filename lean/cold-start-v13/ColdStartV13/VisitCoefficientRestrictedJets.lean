import ColdStartV13.VisitCoefficientMaterialAdjoint
import ColdStartV13.VisitCoefficientPhysicalPath
/-! The two projected fields are differentiated in their own directions.
No third derivative of the log likelihood enters the second term. -/
namespace ColdStartV13.VisitCoefficientRestrictedJets
open MeasureTheory Finset
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientMaterialLaw ColdStartV13.VisitCoefficientScoreMotion
open ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.ClockScheduledRetainedColumn
open Filter
open scoped Topology
noncomputable section
variable {m d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d

theorem first_jet (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hβ : β^2<1)
    (e h : Fin m→ℝ) (F : Y→ℝ) (hF : ContDiff ℝ 2 F) (y v : Y) :
    fderiv ℝ (fun x => fderiv ℝ F x (velocity μ β e h x)) y v =
      fderiv ℝ F y (lift h (Q μ β (normalizedRead β e y) ((lift e).adjoint v))) +
      fderiv ℝ (fderiv ℝ F) y v (lift h (z μ β (normalizedRead β e y))) := by
  have hd := fderiv_clm_apply ((hF.fderiv_right (m:=1) (by norm_num)).differentiable_one y)
    ((velocity_C2 μ hβ e h).differentiable (by norm_num) y)
  rw [hd]
  change fderiv ℝ F y (fderiv ℝ (velocity μ β e h) y v) + _ = _
  rw [show fderiv ℝ (velocity μ β e h) y v = _ from velocity_spatial_derivative μ hβ e h y v]
  rfl

theorem second_jet (μ : Measure X) (β : ℝ) (e h : Fin m→ℝ)
    (ho : (∑ i,e i*h i)=0) (N : Y→Y) (hN : Differentiable ℝ N) (y : Y) (v : X) :
    HasDerivAt (fun t : ℝ =>
      Q μ β (normalizedRead β e (y+t • lift h v)) ((lift e).adjoint (N (y+t • lift h v))))
      (Q μ β (normalizedRead β e y) ((lift e).adjoint (fderiv ℝ N y (lift h v)))) 0 := by
  simp_rw [orthogonal_Q_constant μ β e h ho]
  have hline : HasDerivAt (fun t : ℝ => y+t • lift h v) (lift h v) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (lift h v)).const_add y
  have hN' := (hN (y+0 • lift h v)).hasFDerivAt.comp_hasDerivAt 0 hline
  have h := (Q μ β (normalizedRead β e y)).hasFDerivAt.comp_hasDerivAt 0
    ((lift e).adjoint.hasFDerivAt.comp_hasDerivAt 0 hN')
  simpa only [zero_smul,add_zero,Function.comp_def] using h

/-- Holding fixed the earlier reads is deterministic: along the actual local
coefficient derivative, every retained coordinate other than the active G slot
is unchanged (including all earlier reads and all W slots). -/
theorem local_unmoved {p H : ℕ} (ζ : Reduction p H) (j : Fin (size p H)) (β s θ : ℝ)
    (i : Fin (Total p H)) (hi : i≠active j) (v : X)
    (t : ℝ) (y : ArraySpace (Total p H+1) d) (k : Fin d) :
    (y+t • lift (tangent β (localRetained ζ j s θ) (localDirection ζ j s)) v) (i.castSucc,k) =
      y (i.castSucc,k) := by
  change y (i.castSucc,k)+t*(tangent β (localRetained ζ j s θ) (localDirection ζ j s) i.castSucc*v k) = _
  simp [tangent, localDirection,hi]

/-- This also fixes an arbitrary (possibly nonlinear) center computed from
the earlier read array, not merely a linear coordinate projection. -/
theorem earlier_center {p H : ℕ} (ζ : Reduction p H) (j : Fin (size p H)) (β s θ : ℝ)
    {L T : Type*} (idx : L→Fin (Total p H)) (he : ∀ i,idx i≠active j)
    (center : (L→X)→T) (v : X) (t : ℝ) (y : ArraySpace (Total p H+1) d) :
    let read := fun (x : ArraySpace (Total p H+1) d) l =>
      WithLp.toLp 2 (fun k : Fin d => x ((idx l).castSucc,k))
    center (read (y+t • lift (tangent β (localRetained ζ j s θ) (localDirection ζ j s)) v)) =
      center (read y) := by
  intro read
  congr 1
  funext l
  ext k
  exact local_unmoved ζ j β s θ (idx l) (he l) v t y k
end
end ColdStartV13.VisitCoefficientRestrictedJets
#print axioms ColdStartV13.VisitCoefficientRestrictedJets.first_jet
#print axioms ColdStartV13.VisitCoefficientRestrictedJets.second_jet
#print axioms ColdStartV13.VisitCoefficientRestrictedJets.earlier_center
