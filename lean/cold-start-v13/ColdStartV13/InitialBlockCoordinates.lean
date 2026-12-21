import ColdStartV13.ComparisonTableBounds
import ColdStartV13.ComparisonPosteriorForce
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-! The source initial endpoint B_c (c=1/2), using the actual padded
Fejér root forces. Only a small first-derivative bound is needed for
global triangular coordinates and a nonsingular conditional Jacobian. -/
namespace ColdStartV13.InitialBlockCoordinates
open MeasureTheory Set InnerProductSpace
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame ColdStartV13.ComparisonTableBounds
open ColdStartV13.ComparisonImpulseGrowth ColdStartV13.ImplicitRowMap
open ColdStartV13.Quadrature ColdStartV13.QuadratureError ColdStartV13.VisitController
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients
open scoped ENNReal NNReal BigOperators ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p : ℕ} {q L : ℝ}

def rootCorrection (F : Frame p q L E) (z : E×E) : E :=
  (1/2:ℝ) • ∑ i : Clock p, fejer (gridN p) i • (F.force (rootRadius p i) (F.rootSolve z.1 z.2 i))

def initialBlock (F : Frame p q L E) (z : E×E) : E := z.2-rootCorrection F z

theorem fejer_clock_mass (hp : 1≤p) : ∑ i : Clock p, fejer (gridN p) i = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fejer (gridN p))]
  rw [← order_gridN p hp]
  exact weight_mass_one (gridN p) _

set_option maxHeartbeats 900000 in
theorem rootCorrection_lipschitz (F : Frame p q L E) (hp : 1≤p) :
    LipschitzWith (F.lip*(1-F.lip*F.rootBound)⁻¹) (rootCorrection F) := by
  let Linv := (1-F.lip*F.rootBound)⁻¹
  have hx : LipschitzWith 1 (Prod.fst : E×E→E) := (ColdStartV13.ComparisonMomentStep.projection_lipschitz E).1
  have hz : LipschitzWith 1 (Prod.snd : E×E→E) := (ColdStartV13.ComparisonMomentStep.projection_lipschitz E).2
  have hS : LipschitzWith (Linv*(1+1)) (fun u : E×E => F.rootSolve u.1 u.2) :=
    (solve_lipschitz (rootMatrix p) (fun i => F.force (rootRadius p i))
      F.root_force_lip F.root_row F.root_contract).comp (rootRight_lipschitz hx hz)
  have hF (i : Clock p) : LipschitzWith (F.lip*(Linv*(1+1)))
      (fun z : E×E => F.force (rootRadius p i) (F.rootSolve z.1 z.2 i)) := by
    change LipschitzWith (F.lip*(Linv*(1+1)))
      (F.force (rootRadius p i) ∘ (fun z => z i) ∘ fun u : E×E => F.rootSolve u.1 u.2)
    simpa only [one_mul] using (F.root_force_lip i).comp ((pi_eval_lipschitz i).comp hS)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [dist_eq_norm,dist_eq_norm]
  unfold rootCorrection
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2),← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)).trans ?_
  have hWeight (i : Clock p) : ‖fejer (gridN p) i‖ = fejer (gridN p) i :=
    Real.norm_of_nonneg (fejer_bounds (gridN p) i).1
  simp_rw [norm_smul,hWeight]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left ((hF i).norm_sub_le u v) ((fejer_bounds (gridN p) i).1))
  apply (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq
  rw [← Finset.sum_mul,fejer_clock_mass hp,one_mul]
  push_cast
  change (1/2:ℝ)*((F.lip:ℝ)*((Linv:ℝ)*(1+1))*‖u-v‖) = (F.lip:ℝ)*(Linv:ℝ)*‖u-v‖
  ring

theorem rootCorrection_contDiff (F : Frame p q L E) {n : ℕ∞ω}
    (hF : ∀ r : ℝ, 0 < r → r ≤ 1 → ContDiff ℝ n (F.force r)) (hn : n≠0) :
    ContDiff ℝ n (rootCorrection F) := by
  have hRight : ContDiff ℝ n (fun z : E×E => rootRight p z.1 z.2) := by
    apply contDiff_pi.mpr
    intro i
    exact contDiff_fst.add (contDiff_snd.const_smul _)
  have hQ := solve_contDiff (rootMatrix p) (fun i => F.force (rootRadius p i))
    F.root_force_lip (fun i => hF _ (rootRadius_bounds p i).1 (rootRadius_bounds p i).2)
    hn F.root_row F.root_contract
  have hRoot : ContDiff ℝ n (fun z : E×E => F.rootSolve z.1 z.2) := hQ.comp hRight
  unfold rootCorrection
  apply ContDiff.const_smul
  refine ContDiff.sum fun i _ => ?_
  exact ((hF _ (rootRadius_bounds p i).1 (rootRadius_bounds p i).2).comp
    (((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Clock p => E) i).contDiff).comp hRoot)).const_smul _

theorem initialBlock_contDiff (F : Frame p q L E) {n : ℕ∞ω}
    (hF : ∀ r : ℝ, 0 < r → r ≤ 1 → ContDiff ℝ n (F.force r)) (hn : n≠0) :
    ContDiff ℝ n (initialBlock F) := contDiff_snd.sub (rootCorrection_contDiff F hF hn)

section NearIdentity
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

def nearIdentityHomeomorph (W : B→B) {k : NNReal} (hLip : LipschitzWith k W) (hk : k<1) :
    B≃ₜ B := by
  let e : B ≃L[ℝ] B := ContinuousLinearEquiv.refl ℝ B
  have hA : ApproximatesLinearOn (fun z => z-W z) (e : B→L[ℝ] B) univ k := by
    intro x _ y _
    change ‖x-W x-(y-W y)-(x-y)‖ ≤ _
    rw [show x-W x-(y-W y)-(x-y) = -(W x-W y) by abel,norm_neg]
    exact hLip.norm_sub_le x y
  have hSmall : Subsingleton B ∨ k < ‖(e.symm : B→L[ℝ] B)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial B with h | h
    · exact Or.inl h
    · let : Nontrivial B := h
      apply Or.inr
      change k < ‖ContinuousLinearMap.id ℝ B‖₊⁻¹
      have h : ‖ContinuousLinearMap.id ℝ B‖₊ = 1 := by
        apply NNReal.eq
        exact ContinuousLinearMap.norm_id
      rwa [h,inv_one]
  exact hA.toHomeomorph (fun z => z-W z) hSmall

theorem nearIdentityHomeomorph_apply (W : B→B) {k : NNReal} (hLip : LipschitzWith k W) (hk : k<1)
    (x : B) :
    nearIdentityHomeomorph W hLip hk x = x-W x := rfl

end NearIdentity

def initialBlockJoint (F : Frame p q L E) : E×E → E×E :=
  fun z => (z.1,initialBlock F z)

def initialBlockJointHomeomorph (F : Frame p q L E) (hp : 1≤p)
    (hsmall : F.lip*(1-F.lip*F.rootBound)⁻¹ < 1) : (E×E)≃ₜ(E×E) :=
  nearIdentityHomeomorph (fun z => ((0:E),rootCorrection F z))
    ((LipschitzWith.const (0:E)).prodMk (rootCorrection_lipschitz F hp)) (by simpa using hsmall)

theorem initialBlockJointHomeomorph_apply (F : Frame p q L E) (hp : 1≤p)
    (hsmall : F.lip*(1-F.lip*F.rootBound)⁻¹ < 1) (z : E×E) :
    initialBlockJointHomeomorph F hp hsmall z = initialBlockJoint F z := by
  rw [initialBlockJointHomeomorph,nearIdentityHomeomorph_apply]
  exact Prod.ext (sub_zero z.1) rfl

def initialBlockFibreHomeomorph (F : Frame p q L E) (hp : 1≤p)
    (hsmall : F.lip*(1-F.lip*F.rootBound)⁻¹ < 1) (x : E) : E≃ₜ E :=
  nearIdentityHomeomorph (fun z => rootCorrection F (x,z))
    (((rootCorrection_lipschitz F hp).comp ((LipschitzWith.const x).prodMk LipschitzWith.id)).weaken
      (by simp)) hsmall

theorem initialBlockFibreHomeomorph_apply (F : Frame p q L E) (hp : 1≤p)
    (hsmall : F.lip*(1-F.lip*F.rootBound)⁻¹ < 1) (x z : E) :
    initialBlockFibreHomeomorph F hp hsmall x z = initialBlock F (x,z) := rfl

end
end ColdStartV13.InitialBlockCoordinates

