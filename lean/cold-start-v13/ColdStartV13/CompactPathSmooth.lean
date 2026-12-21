import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Finite-order compact path lifting for the genuine variable-width force

A pointwise smooth map on a proper normed domain lifts to smooth
postcomposition on compact continuous paths. The first derivative
uses a uniform mean-value remainder, not a power-series assumption
on the width. Higher orders follow by lifting the genuine derivative.
-/
namespace ColdStartV13.CompactPathSmooth

open Set Filter Metric ContinuousLinearMap
open scoped Topology ContDiff

noncomputable section

universe u
variable {Ω : Type*} {E F : Type u} [TopologicalSpace Ω] [CompactSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise application of a continuous path of bounded operators. -/
def operate (D : C(Ω,E→L[ℝ]F)) (Y : C(Ω,E)) : C(Ω,F) :=
  ⟨fun u=>D u (Y u),D.continuous.clm_apply Y.continuous⟩

private theorem operate_norm (D : C(Ω,E→L[ℝ]F)) (Y : C(Ω,E)) :
    ‖operate D Y‖≤‖D‖ * ‖Y‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).2 (fun u=>?_ )
  exact ((D u).le_opNorm (Y u)).trans
    (mul_le_mul (D.norm_coe_le_norm u) (Y.norm_coe_le_norm u) (norm_nonneg (Y u)) (norm_nonneg D))

/-- Fixed bounded linear action in the input path. -/
def operateInput (D : C(Ω,E→L[ℝ]F)) : C(Ω,E)→L[ℝ]C(Ω,F) :=
  LinearMap.mkContinuous
    { toFun := operate D
      map_add' := fun Y Z=>ContinuousMap.ext fun u=>(D u).map_add (Y u) (Z u)
      map_smul' := fun c Y=>ContinuousMap.ext fun u=>(D u).map_smul c (Y u) }
    ‖D‖ (operate_norm D)

/-- The derivative operator itself depends boundedly and linearly on
the entire operator path. This is what makes the smooth induction
apply to the actual Fréchet derivatives. -/
def operateCLM : C(Ω,E→L[ℝ]F)→L[ℝ](C(Ω,E)→L[ℝ]C(Ω,F)) :=
  LinearMap.mkContinuous
    { toFun := fun D : C(Ω,E→L[ℝ]F)=>operateInput D
      map_add' := fun _ _=>ContinuousLinearMap.ext (fun Y=>ContinuousMap.ext (fun u=>rfl))
      map_smul' := fun _ _=>ContinuousLinearMap.ext (fun Y=>ContinuousMap.ext (fun u=>rfl)) }
    1 (fun D=>by
      rw [one_mul]
      change ‖operateInput D‖≤‖D‖
      exact opNorm_le_bound (operateInput D) (norm_nonneg D) (operate_norm D))

variable [ProperSpace E]

/-- Uniform Fréchet differentiation in the compact path supremum
norm. The derivative is the actual pointwise derivative path. -/
theorem postcomp_hasFDerivAt (g : C(E,F)) (hg : ContDiff ℝ 1 g) (Y : C(Ω,E)) :
    let D : C(E,E→L[ℝ]F) := ⟨fderiv ℝ g,hg.continuous_fderiv (by simp)⟩
    HasFDerivAt (fun Z : C(Ω,E)=>g.comp Z) (operateCLM (D.comp Y)) Y := by
  intro D
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  let K : Set E := closedBall 0 (‖Y‖+1)
  have hUni := (isCompact_closedBall (0:E) (‖Y‖+1)).uniformContinuousOn_of_continuous
    D.continuous.continuousOn
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp hUni ε hε
  let a := min δ 1
  have ha : 0<a := lt_min hδ zero_lt_one
  have he : ∀ Y' : C(Ω,E), Y'∈ball 0 a → ‖Y'‖<a := by
    intro Y' hY
    simpa [Metric.mem_ball,dist_eq_norm] using hY
  filter_upwards [Metric.ball_mem_nhds (0:C(Ω,E)) ha] with Z hZ
  have hZ' : ‖Z‖<a := he Z hZ
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun u=>?_
  let y := Y u
  let v := Z u
  let S : Set E := ball y a
  have hy : y∈S := mem_ball_self ha
  have hv : y+v∈S := by
    change dist (y+v) y<a
    simpa [dist_eq_norm,add_sub_cancel_left] using (Z.norm_coe_le_norm u).trans_lt hZ'
  have hyK : y∈K := by
    change dist y 0≤‖Y‖+1
    rw [dist_zero_right]
    exact (Y.norm_coe_le_norm u).trans (by linarith)
  have hSK : S ⊆ K := by
    intro x hx
    change dist x 0≤‖Y‖+1
    have hx' : ‖x-y‖<a := by simpa [S,dist_eq_norm] using hx
    have hxy : ‖x-y‖≤1 := hx'.le.trans (min_le_right _ _)
    rw [dist_zero_right,← sub_add_cancel x y]
    exact (norm_add_le _ _).trans ((add_le_add hxy (Y.norm_coe_le_norm u)).trans_eq (add_comm _ _))
  have hB (x : E) (hx : x∈S) : ‖fderiv ℝ g x-fderiv ℝ g y‖≤ε := by
    have hx' : dist x y<a := hx
    change ‖D x-D y‖≤ε
    rw [← dist_eq_norm]
    exact (h x (hSK hx) y hyK (hx'.trans_le (min_le_left _ _))).le
  have hF := (convex_ball y a).norm_image_sub_le_of_norm_fderiv_le'
    (φ:=fderiv ℝ g y) (fun x _=>hg.differentiable_one x) hB hy hv
  simp only [ContinuousMap.sub_apply,ContinuousMap.comp_apply,ContinuousMap.add_apply]
  change ‖g (y+v)-g y-fderiv ℝ g y v‖≤ε*‖Z‖
  rw [add_sub_cancel_left] at hF
  exact hF.trans (mul_le_mul_of_nonneg_left (Z.norm_coe_le_norm u) hε.le)

/-- All finite-order derivatives of the actual compact path
substitution, without analyticity or growth at infinity. -/
theorem postcomp_contDiff (n : ℕ) (g : C(E,F)) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun Y : C(Ω,E)=>g.comp Y) := by
  induction n generalizing F with
  | zero => exact contDiff_zero.mpr (ContinuousMap.continuous_postcomp g)
  | succ n ih =>
    have h1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    let D : C(E,E→L[ℝ]F) := ⟨fderiv ℝ g,h1.continuous_fderiv (by simp)⟩
    have hd : ContDiff ℝ n D := hg.fderiv_right (by push_cast; exact le_rfl)
    have hCD : ContDiff ℝ n (fun Y : C(Ω,E)=>D.comp Y) := ih D hd
    let K := operateCLM (Ω:=Ω) (E:=E) (F:=F)
    have hK : ContDiff ℝ n (K ∘ fun Y : C(Ω,E)=>D.comp Y) := K.contDiff.comp hCD
    have hout : ContDiff ℝ (n+1) (fun Y : C(Ω,E)=>g.comp Y) :=
      contDiff_succ_iff_hasFDerivAt.mpr ⟨K ∘ (fun Y=>D.comp Y),hK,
        fun Y=>postcomp_hasFDerivAt g h1 Y⟩
    exact_mod_cast hout

#print axioms postcomp_hasFDerivAt
#print axioms postcomp_contDiff
end
end ColdStartV13.CompactPathSmooth

