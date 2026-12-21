import ColdStartV13.InitialBlockCoordinates
import ColdStartV13.StandardAxiomAudit

/-! Direct cold-entrance root displacement, obtained from the literal
fixed-point equation and the signed row's absolute mass. -/
namespace ColdStartV13.V0106SeedRootGeometry
open Set Finset ColdStartV13.InitialBlockCoordinates ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableTree.Frame ColdStartV13.Quadrature ColdStartV13.QuadratureError
open ColdStartV13.VisitController ColdStartV13.VisitGrid
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {p : ℕ} {q L : ℝ}

theorem displacement (F : Frame p q L E) (hp : 1≤p)
    (hpar : (F.lip:ℝ)*F.rootBound≤7/8)
    {s : ℝ} (hs : 0≤s) (horigin : ∀i,‖F.force (rootRadius p i) 0‖≤2*(F.lip:ℝ)*s)
    (x z : E) :
    ‖rootCorrection F (x,z)‖ ≤ 8*(F.lip:ℝ)*(‖x‖+‖z‖+2*s) := by
  let a : ℝ := F.lip
  let b : ℝ := F.rootBound
  let R := F.rootSolve x z
  let T := ‖R‖
  let g := a*T+2*a*s
  have ha : 0≤a := F.lip.coe_nonneg
  have hb : 0≤b := F.rootBound.coe_nonneg
  have ht : 0≤T := norm_nonneg _
  have hg : 0≤g := by dsimp [g]; positivity
  have hforce (i : Clock p) : ‖F.force (rootRadius p i) (R i)‖≤g := by
    have h₁ := norm_le_norm_sub_add (F.force (rootRadius p i) (R i)) (F.force (rootRadius p i) 0)
    have h₂ := (F.root_force_lip i).norm_sub_le (R i) 0
    rw [sub_zero] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (norm_le_pi_norm R i) ha
    change _≤a*T+2*a*s
    linarith only [h₁,h₂,h₃,horigin i]
  have hR : T≤‖x‖+‖z‖+b*g := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    change ‖F.rootSolve x z i‖≤_
    rw [rootSolve_eq]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · apply (norm_add_le _ _).trans
      apply add_le_add_right
      rw [norm_smul,Real.norm_eq_abs]
      have hnode := node_mem_unitInterval ((2^p)^2) i.val
      rw [abs_of_nonneg (by linarith only [hnode.1])]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith only [hnode.2])
    · apply (norm_sum_le _ _).trans
      simp_rw [norm_smul,Real.norm_eq_abs]
      calc
        _≤∑j : Clock p, |rootMatrix p i j| * g :=
          sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (hforce j) (abs_nonneg _)
        _≤_ := by rw [←sum_mul];exact mul_le_mul_of_nonneg_right (F.root_row i) hg
  have hT : T≤8*(‖x‖+‖z‖)+14*s := by
    change T≤‖x‖+‖z‖+b*(a*T+2*a*s) at hR
    have H : a*b≤7/8 := hpar
    nlinarith only [hR,mul_le_mul_of_nonneg_right H ht,mul_le_mul_of_nonneg_right H hs]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) fun i _=>
    mul_le_mul_of_nonneg_left (hforce i) ((fejer_bounds (gridN p) i).1)
  rw [←Finset.sum_mul,fejer_clock_mass hp,one_mul] at hsum
  have hnorm := norm_sum_le (s:=Finset.univ)
    (f:=fun i:Clock p=>fejer (gridN p) i • F.force (rootRadius p i) (R i))
  simp_rw [norm_smul,Real.norm_of_nonneg ((fejer_bounds _ _).1)] at hnorm
  unfold rootCorrection
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
  have H := mul_le_mul_of_nonneg_left hT ha
  have nx := mul_nonneg ha (norm_nonneg x)
  have nz := mul_nonneg ha (norm_nonneg z)
  change 1/2*‖∑i:Clock p,fejer (gridN p) i • F.force (rootRadius p i) (R i)‖≤8*a*(‖x‖+‖z‖+2*s)
  dsimp only [g] at hsum
  nlinarith only [hnorm.trans hsum,H,nx,nz,mul_nonneg ha hs]

end
end ColdStartV13.V0106SeedRootGeometry
#assert_standard_axioms ColdStartV13.V0106SeedRootGeometry.displacement
