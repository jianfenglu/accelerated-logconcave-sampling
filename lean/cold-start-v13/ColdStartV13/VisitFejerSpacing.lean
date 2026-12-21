import ColdStartV13.VisitFejerSineMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
namespace ColdStartV13.VisitFejerSpacing
open Set MeasureTheory Real
open scoped Interval
open ColdStartV13.Quadrature
noncomputable section
set_option maxHeartbeats 750000
theorem node0 (p : ℕ) : node p 0=0 := by simp [node,angle]
theorem node_last {p : ℕ} (hp : 0<p) : node p p=1 := by
  have h : (p:ℝ)≠0 := by exact_mod_cast hp.ne'
  have he : angle p p=π := by unfold angle; field_simp
  rw [node,he,cos_pi]; norm_num
theorem ordered {p i j : ℕ} (hp : 0<p) (hij : i≤j) (hj : j≤p) : node p i≤node p j := by
  have hr : (0:ℝ)<p := by exact_mod_cast hp
  have hi0 : 0≤angle p i := by unfold angle; positivity
  have hjπ : angle p j≤π := by
    unfold angle
    exact (div_le_iff₀ hr).mpr (by nlinarith [mul_le_mul_of_nonneg_right (show (j:ℝ)≤p by exact_mod_cast hj) Real.pi_pos.le])
  have hij' : angle p i≤angle p j := by
    unfold angle; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) Real.pi_pos.le) hr.le
  have hcos := Real.strictAntiOn_cos.antitoneOn
    (show angle p i∈Icc (0:ℝ) π from ⟨hi0,hij'.trans hjπ⟩)
    (show angle p j∈Icc (0:ℝ) π from ⟨hi0.trans hij',hjπ⟩) hij'
  unfold node; linarith

theorem gap {p : ℕ} (hp : 0<p) (i : ℕ) :
    |node p (i+1)-node p i|≤π/(2*p) := by
  let a := angle p i
  let b := angle p (i+1)
  have hπ : (0:ℝ)<p := by exact_mod_cast hp
  have hdiff : b-a=π/p := by dsimp [a,b,angle]; push_cast; ring
  have hh := abs_cos_sub_cos_le b a
  rw [hdiff,abs_of_nonneg (by positivity : 0≤π/(p:ℝ))] at hh
  change |(1-cos b)/2-(1-cos a)/2|≤_
  rw [show (1-cos b)/2-(1-cos a)/2=-(cos b-cos a)/2 from by ring,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
  exact hh.trans_eq (by ring)

theorem sampled_spacing {p : ℕ} (hp : 0<p) (i : ℕ) :
    |node p (i+1)-node p i-((π/(2*p))*sin (angle p (i+1)))|≤π^2/(4*(p:ℝ)^2) := by
  let a := angle p i
  let b := angle p (i+1)
  let δ := π/(p:ℝ)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hdiff : b-a=δ := by dsimp [a,b,angle,δ]; push_cast; ring
  have hab : a≤b := by linarith
  let F := fun x : ℝ=>(sin x-sin b)/2
  have hF : Continuous F := (continuous_sin.sub continuous_const).div_const _
  have hI : (∫ x in a..b,F x)=node p (i+1)-node p i-(π/(2*p))*sin b := by
    have he : F=(fun x=>sin x/2)-(fun _=>sin b/2) := by funext x; dsimp [F]; ring
    rw [he]
    change (∫x in a..b,sin x/2-sin b/2)=_
    rw [intervalIntegral.integral_sub (continuous_sin.div_const (2:ℝ) |>.intervalIntegrable _ _)
      (intervalIntegrable_const (c:=sin b/2)),intervalIntegral.integral_div,integral_sin,intervalIntegral.integral_const,
      smul_eq_mul,hdiff]
    change (cos a-cos b)/2-δ*(sin b/2)=(1-cos b)/2-(1-cos a)/2-(π/(2*p))*sin b
    dsimp [δ]; ring
  have he : (∫ x in a..b,(b-x)/2)=δ^2/4 := by
    let J := fun x : ℝ=>-(b-x)^2/4
    have hJ (x : ℝ) : HasDerivAt J ((b-x)/2) x := by
      convert ((((hasDerivAt_id' x).const_sub b).pow 2).neg).div_const (4:ℝ) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hJ x) ((by fun_prop : Continuous (fun x : ℝ=>(b-x)/2)).intervalIntegrable _ _)]
    dsimp [J]; rw [sub_self,hdiff]; ring
  rw [← hI,show π^2/(4*(p:ℝ)^2)=δ^2/4 from by dsimp [δ]; ring,← he]
  have hn : |∫x in a..b,F x|≤∫x in a..b,‖F x‖ := by simpa only [Real.norm_eq_abs] using (intervalIntegral.norm_integral_le_integral_norm (f:=F) (μ:=volume) hab)
  refine hn.trans ?_
  exact intervalIntegral.integral_mono_on hab (hF.norm.intervalIntegrable a b)
    ((by fun_prop : Continuous (fun x : ℝ=>(b-x)/2)).intervalIntegrable _ _) (fun x hx=>by
      dsimp [F]
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      have H := abs_sin_sub_sin_le x b
      rw [abs_of_nonpos (sub_nonpos.mpr hx.2),neg_sub] at H
      exact div_le_div_of_nonneg_right H (by norm_num))
end
end ColdStartV13.VisitFejerSpacing
#print axioms ColdStartV13.VisitFejerSpacing.sampled_spacing
