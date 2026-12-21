import ColdStartV13.HeatMomentJoint
import ColdStartV13.FisherHeatPointwise

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology Laplacian ENNReal
open ColdStartV13.HeatMomentJoint ColdStartV13.HeatEquation
open ColdStartV13.FisherHeatPointwise ColdStartV13.FisherSpatialCalculus
open ColdStartV13.RelativeDeBruijn ColdStartV13.HeatCommutation
open ColdStartV13.GaussianConvolution

namespace ColdStartV13.GainHeatCommutation

noncomputable section

def dir {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X→ℝ) (v x : X) : ℝ := fderiv ℝ F x v

private theorem directional_contDiffOn_open
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} (hS : IsOpen S) {n : ℕ} {F : X→ℝ}
    (hF : ContDiffOn ℝ ((n:WithTop ℕ∞)+1) F S) (v : X) :
    ContDiffOn ℝ (n:WithTop ℕ∞) (dir F v) S := by
  have hD := hF.fderivWithin hS.uniqueDiffOn (m:=(n:WithTop ℕ∞)) (le_refl _)
  apply ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffOn hD).congr
  intro q hq
  have h := ((hF q hq).contDiffAt (hS.mem_nhds hq)).differentiableAt (by simp)
  rw [dir,Function.comp_apply,fderivWithin_eq_fderiv (hS.uniqueDiffOn q hq) h]
  rfl

private theorem directional_comm_at
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : X→ℝ} {q : X}
    (hF : ContDiffAt ℝ 2 F q) (u v : X) :
    dir (dir F u) v q = dir (dir F v) u q := by
  have hD := (hF.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have hU := ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp q hD.hasFDerivAt).fderiv
  have hV := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp q hD.hasFDerivAt).fderiv
  change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ u) ∘ fderiv ℝ F) q v =
    fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ F) q u
  rw [hU,hV]
  exact (hF.isSymmSndFDerivAt (by norm_num)).eq v u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def posDomain : Set (ℝ×E) := Ioi 0 ×ˢ univ

omit [NormedSpace ℝ E] in
private theorem posDomain_open : IsOpen (posDomain (E:=E)) :=
  isOpen_Ioi.prod isOpen_univ

private theorem smooth_dir_center
    {n : ℕ} {F : ℝ×E→ℝ} {r : ℝ} (hr : 0 < r)
    (hF : ContDiffOn ℝ (n:WithTop ℕ∞) F posDomain) :
    ContDiff ℝ (n:WithTop ℕ∞) (fun y => F (r,y)) := by
  have hmap : MapsTo (fun y : E => (r,y)) univ posDomain := fun _ _ => ⟨hr,mem_univ _⟩
  have h := hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmap
  exact contDiffOn_univ.mp h

private theorem dir_slice_center
    {F : ℝ×E→ℝ} {r : ℝ} (hr : 0 < r) (hF : ContDiffOn ℝ 1 F posDomain) (y v : E) :
    dir (fun z => F (r,z)) v y = dir F (0,v) (r,y) := by
  have hq : (r,y) ∈ posDomain := ⟨hr,mem_univ _⟩
  have hD := ((hF _ hq).contDiffAt (posDomain_open.mem_nhds hq)).differentiableAt one_ne_zero
  have h := (hD.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜:=ℝ) r y)).fderiv
  exact congrArg (fun L : E→L[ℝ]ℝ => L v) h

private theorem dir_slice_radius
    {F : ℝ×E→ℝ} {r : ℝ} (hr : 0 < r) (hF : ContDiffOn ℝ 1 F posDomain) (y : E) :
    HasDerivAt (fun b => F (b,y)) (dir F (1,0) (r,y)) r := by
  have hq : (r,y) ∈ posDomain := ⟨hr,mem_univ _⟩
  have hD := ((hF _ hq).contDiffAt (posDomain_open.mem_nhds hq)).differentiableAt one_ne_zero
  exact hD.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r y))

private theorem pos_dir_comm
    {F : ℝ×E→ℝ} (hF : ContDiffOn ℝ 2 F posDomain) (u v : ℝ×E) (q : ℝ×E)
    (hq : q ∈ posDomain) :
    dir (dir F u) v q = dir (dir F v) u q :=
  directional_comm_at ((hF _ hq).contDiffAt (posDomain_open.mem_nhds hq)) u v

set_option maxHeartbeats 900000 in
/-- Commute one radius and two center differentiations of a jointly C³
scalar field on the open positive-radius domain. -/
theorem Hessian_radius_commute {F : ℝ×E→ℝ} (hF : ContDiffOn ℝ 3 F posDomain)
    {r : ℝ} (hr : 0 < r) (y u v : E) :
    HasDerivAt
      (fun b => dir (dir (fun z => F (b,z)) u) v y)
      (dir (dir (fun z => dir F (1,0) (r,z)) u) v y) r := by
  let c : ℝ×E := (1,0)
  let p : ℝ×E := (0,u)
  let q : ℝ×E := (0,v)
  let z : ℝ×E := (r,y)
  have hz : z ∈ posDomain := ⟨hr,mem_univ _⟩
  have hD (a : ℝ×E) : ContDiffOn ℝ 2 (dir F a) posDomain :=
    directional_contDiffOn_open posDomain_open (n:=2) (by convert hF using 1; norm_num) a
  have hDD (a b : ℝ×E) : ContDiffOn ℝ 1 (dir (dir F a) b) posDomain :=
    directional_contDiffOn_open posDomain_open (n:=1) (by convert hD a using 1; norm_num) b
  have h₁ := dir_slice_radius hr (hDD p q) y
  have hEq (s : ℝ) (hs : 0 < s) (a b : E) :
      dir (dir (fun z => F (s,z)) a) b y =
        dir (dir F (0,a)) (0,b) (s,y) := by
    have h := dir_slice_center hs ((hD (0,a)).of_le (by norm_num)) y b
    rw [← h]
    congr 2
    funext z
    exact dir_slice_center hs (hF.of_le (by norm_num)) z a
  have hMany (a : ℝ×E) :
      dir (dir (fun z => dir F a (r,z)) u) v y =
        dir (dir (dir F a) p) q z := by
    have h := dir_slice_center hr (hDD a p) y v
    rw [← h]
    congr 2
    funext x
    exact dir_slice_center hr ((hD a).of_le (by norm_num)) x u
  have he : (fun s => dir (dir (fun z => F (s,z)) u) v y) =ᶠ[𝓝 r]
      (fun s => dir (dir F p) q (s,y)) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact hEq s hs u v
  refine (h₁.congr_of_eventuallyEq he).congr_deriv ?_
  rw [hMany c]
  change dir (dir (dir F p) q) c z =
    dir (dir (dir F c) p) q z
  rw [pos_dir_comm (hD p) q c z hz]
  have he' : dir (dir F p) c =ᶠ[𝓝 z] dir (dir F c) p := by
    filter_upwards [posDomain_open.mem_nhds hz] with x hx
    exact pos_dir_comm (hF.of_le (by norm_num)) p c x hx
  exact congrArg (fun L : (ℝ×E)→L[ℝ]ℝ => L q) he'.fderiv_eq

end
end ColdStartV13.GainHeatCommutation
