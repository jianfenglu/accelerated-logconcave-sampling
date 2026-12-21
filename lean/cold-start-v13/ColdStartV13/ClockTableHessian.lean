import ColdStartV13.ClockC11
import ColdStartV13.LocalZeroGainVelocityBounds
import ColdStartV13.GainHessianForce

/-! Genuine fixed-time zero-gain local map has globally Lipschitz
Jacobian. This uses the physical force Hessian bound and the actual
implicit row solution, not a smooth growth premise on its output. -/
namespace ColdStartV13.ClockTableHessian
open Set
open ColdStartV13.ClockC11 ColdStartV13.ImplicitRowMap
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainVelocityBounds
open ColdStartV13.GainHessianForce ColdStartV13.GainActualForwardClock
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitGrid
open ColdStartV13.GaussianSobolev (V)
open scoped ContDiff NNReal
noncomputable section
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

def diagForce (f : ι→E→E) (q : ι→E) (j : ι) : E := f j (q j)

def rowMatrixCLM (A : ι→ι→ℝ) : (ι→E)→L[ℝ](ι→E) :=
  ContinuousLinearMap.pi (fun i => ∑ j, A i j •
    ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : ι => E) j)

theorem diag_cap (f : ι→E→E) (hf : ∀ i,Cap (f i)) : Cap (diagForce f) := by
  refine cap_pi (fun i => f i ∘ (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : ι => E) i)) (fun i => ?_)
  exact (hf i).comp (of_linear _)

theorem feedback_cap (A : ι→ι→ℝ) (f : ι→E→E) (hf : ∀ i,Cap (f i)) :
    Cap (feedback A f) := by
  have he : feedback A f = (rowMatrixCLM A) ∘ diagForce f := by
    funext v i
    simp [feedback, rowMatrixCLM, diagForce, ContinuousLinearMap.proj_apply]
  rw [he]
  exact (of_linear _).comp (diag_cap f hf)

variable [CompleteSpace E]

set_option maxHeartbeats 1200000 in
theorem solve_cap (A : ι→ι→ℝ) (f : ι→E→E) {a L : NNReal}
    (hf : ∀ j,LipschitzWith a (f j)) (hsf : ∀ j,ContDiff ℝ 1 (f j)) (hfCap : ∀ j,Cap (f j))
    (hrow : ∀ i, ∑ j,|A i j|≤(L:ℝ)) (hsmall : a*L<1) :
    Cap (solve A f hf hrow hsmall) := by
  let S := solve A f hf hrow hsmall
  let R := residual A f
  have hR : Cap R := (of_linear (ContinuousLinearMap.id ℝ (ι→E))).sub (feedback_cap A f hfCap)
  have hS : Differentiable ℝ S := (solve_contDiff A f hf hsf one_ne_zero hrow hsmall).differentiable one_ne_zero
  let q : NNReal := (1-a*L)⁻¹
  have hLip : LipschitzWith q S := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm,dist_eq_norm]
    have hh : (a:ℝ)*(L:ℝ)<1 := by exact_mod_cast hsmall
    have h := solve_dist_bound A f hf hrow hsmall x y
    rw [div_eq_mul_inv] at h
    simpa only [q,NNReal.coe_inv,NNReal.coe_sub hsmall.le,NNReal.coe_one,NNReal.coe_mul,mul_comm] using h
  exact cap_inverse hR hS (residual_solve A f hf hrow hsmall) (solve_residual A f hf hrow hsmall) hLip

section Table
variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
variable {p : ℕ} {q L r : ℝ}

omit [CompleteSpace B] in
theorem right_fibre_cap (x : B) :
    Cap (fun z : B×B => localRight p q L r x z.1 z.2) := by
  apply cap_pi
  intro i
  let A : (B×B)→L[ℝ]B :=
    (r*tAt p (q^2) i) • ContinuousLinearMap.fst ℝ B B +
      (r*θAt p (q^2) L i) • ContinuousLinearMap.snd ℝ B B
  have he : (fun z : B×B => localRight p q L r x z.1 z.2 i) = fun z => x + A z := by
    funext z
    simp [localRight,A,add_assoc]
  rw [he]
  exact of_affine A x

theorem actualForce_cap (F : Frame p q L B) (hr : 0<r) (hr1 : r≤1) (x : B)
    (hF : ∀ t : ℝ,0<t → t≤1 → ContDiff ℝ 1 (F.force t))
    (hCap : ∀ t : ℝ,0<t → t≤1 → Cap (F.force t)) :
    Cap (fun z : B×B => fun j => actualForce F hr hr1 (x,z) j) := by
  let f := fun j : Cube p => F.force (r*scale p (q^2) L j)
  have hR (i : Cube p) : 0<r*scale p (q^2) L i ∧ r*scale p (q^2) L i≤1 := by
    have h := scale_bounds (p:=p) (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor i
    exact ⟨mul_pos hr h.1,(mul_le_of_le_one_right hr.le h.2).trans hr1⟩
  have hFc (i : Cube p) : Cap (f i) := hCap _ (hR i).1 (hR i).2
  have hS := solve_cap (localMatrix p q L r) f (F.local_force_lip hr hr1)
    (fun j => hF _ (hR j).1 (hR j).2) hFc (F.local_row r hr hr1) F.local_contract
  exact (diag_cap f hFc).comp (hS.comp (right_fibre_cap (p:=p) (q:=q) (L:=L) (r:=r) x))

theorem clock_phi_hessian_uniform (F : Frame p q L B) (hr : 0<r) (hr1 : r≤1) (x : B)
    (hF : ∀ t : ℝ,0<t → t≤1 → ContDiff ℝ 1 (F.force t))
    (hCap : ∀ t : ℝ,0<t → t≤1 → Cap (F.force t)) (u : ℝ) :
    Cap (fun z => phi0 F hr hr1 u (x,z)) := by
  let A := readout (E:=B) p q L r u
  let Q := fun z : B×B => fun j => actualForce F hr hr1 (x,z) j
  have he : (fun z => phi0 F hr hr1 u (x,z)) =
      (ContinuousLinearMap.id ℝ (B×B)) + A ∘ Q := by
    funext z
    rw [phi0_eq]
    change _ = z+A (Q z)
    rw [readout_eq]
    rfl
  rw [he]
  exact (of_linear _).add ((of_linear _).comp (actualForce_cap F hr hr1 x hF hCap))

end Table

section Concrete
variable {i : Type} [Fintype i] [DecidableEq i]
variable {p : ℕ} {q L r : ℝ}

set_option maxHeartbeats 600000 in
omit [DecidableEq i] in
theorem actual_physical_force_smooth {U : V i→ℝ} {κ a : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hU : ContDiff ℝ 1 U)
    (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V i) (hmode : ∀ x,U x₀≤U x)
    (t : ℝ) (ht : 0<t) (n : ℕ) :
    ContDiff ℝ (n:WithTop ℕ∞) (meanForce (gibbs (scaledPotential U a)) (scaledPotential U a) t) := by
  let H := scaledPotential U a
  let f : ℝ × V i→V i := Function.uncurry (meanForce (gibbs H) H)
  have hm : ContDiffOn ℝ (n:WithTop ℕ∞) f (Ioi (0:ℝ) ×ˢ (univ : Set (V i))) :=
    actual_meanForce_joint_smooth (E:=V i) hk ha hU hsc hLip x₀ hmode n
  let g : V i→ℝ×V i := fun z => (t,z)
  have hg : ContDiff ℝ (n:WithTop ℕ∞) g := contDiff_const.prodMk contDiff_id
  have hmap : MapsTo g univ (Ioi (0:ℝ) ×ˢ (univ : Set (V i))) :=
    fun z _ => ⟨ht,mem_univ z⟩
  change ContDiff ℝ (n:WithTop ℕ∞) (f ∘ g)
  exact contDiffOn_univ.mp (hm.comp hg.contDiffOn hmap)

set_option maxHeartbeats 1300000 in
omit [DecidableEq i] in
theorem actual_physical_clock_phi_cap {U : V i→ℝ} {κ a : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hU : ContDiff ℝ 1 U)
    (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V i) (hmode : ∀ x,U x₀≤U x)
    (F : Frame p q L (V i)) (hForce : ∀ t,F.force t = meanForce (gibbs (scaledPotential U a)) (scaledPotential U a) t)
    (hr : 0<r) (hr1 : r≤1) (x : V i) (u : ℝ) :
    Cap (fun z => phi0 F hr hr1 u (x,z)) := by
  have hF₂ (t : ℝ) (ht : 0<t) : ContDiff ℝ 2 (F.force t) := by
    rw [hForce]
    exact actual_physical_force_smooth hk ha hU hsc hLip x₀ hmode t ht 2
  apply clock_phi_hessian_uniform F hr hr1 x (fun t ht _ => (hF₂ t ht).of_le (by norm_num)) _ u
  intro t ht ht1
  let D : NNReal := ⟨8*a/t,by positivity⟩
  apply of_hessian (hF₂ t ht) (F.force_lip ht ht1) (K:=D)
  intro y
  rw [hForce]
  exact v13_force_hessian_norm hk ha ht ht1 hU hsc hLip x₀ hmode y

end Concrete
end
end ColdStartV13.ClockTableHessian
