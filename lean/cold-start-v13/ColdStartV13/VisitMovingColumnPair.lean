import ColdStartV13.VisitEulerianDensityPair
import ColdStartV13.VisitCovectorPairTransport
namespace ColdStartV13.VisitMovingColumnPair
open Set Filter MeasureTheory
open ColdStartV13.VisitCovectorPairTransport ColdStartV13.VisitEulerianDensityPair
noncomputable section
variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxHeartbeats 550000

def read (L : ℝ×E→ℝ) (a : E) (s : ℝ) (x : E) := spaceRead L a (s,x)
def pair [Fintype K] (L : ℝ×E→ℝ) (e : K→E) (col : ℝ→K→E) (z : ℝ×E) :=
  ∑ i,read L (e i) z.1 z.2 * read L (col z.1 i) z.1 z.2

theorem moving_dir (L : ℝ×E→ℝ) (s : ℝ) (x w : E) (col : ℝ→E) (dcol : E)
    (hL : ContDiffAt ℝ 2 L (s,x)) (hcol : HasDerivAt col dcol s) (M : ℝ)
    (hM : HasDerivAt (fun t=>read L (col s) t (tangent s x w t)) M s) :
    HasDerivAt (fun t=>read L (col t) t (tangent s x w t)) (M+read L dcol s x) s := by
  let y := tangent s x w
  have hy : HasDerivAt y w s := by
    change HasDerivAt (fun t=>x+(t-s) • w) w s
    simpa using (((hasDerivAt_id s).sub_const s).smul_const w).const_add x
  have hys : y s=x := by simp [y,tangent]
  have hd := ((hL.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  let A := fun t => fderiv ℝ L (t,y t)
  let D := fderiv ℝ (fderiv ℝ L) (s,x) (1,w)
  have ha : HasDerivAt A D s := by
    have hd' : HasFDerivAt (fderiv ℝ L) (fderiv ℝ (fderiv ℝ L) (s,x)) (s,y s) := hys ▸ hd
    exact hd'.comp_hasDerivAt s ((hasDerivAt_id s).prodMk hy)
  have hvec := (hasDerivAt_const s (0:ℝ)).prodMk hcol
  have e : D (0,col s) = M := by simpa using (ha.clm_apply (hasDerivAt_const s ((0:ℝ),col s))).unique hM
  have h := ha.clm_apply hvec
  apply h.congr_deriv
  change D (0,col s) + A s (0,dcol) = _
  rw [e]
  change _ + fderiv ℝ L (s,y s) (0,dcol) = _
  rw [hys]; rfl

theorem pair_derivative [Fintype K] (L : ℝ×E→ℝ) (s : ℝ) (x w : E) (e : K→E)
    (col : ℝ→K→E) (dcol : K→E) (hL : ContDiffAt ℝ 2 L (s,x))
    (hcol : ∀ i,HasDerivAt (fun t=>col t i) (dcol i) s)
    (M : E→ℝ) (hM : ∀ a, HasDerivAt (fun t=>read L a t (tangent s x w t)) (M a) s) :
    HasDerivAt (fun t=>pair L e col (t,tangent s x w t))
      (∑ i, (read L (e i) s x*read L (dcol i) s x +
        read L (col s i) s x*M (e i) + read L (e i) s x*M (col s i))) s := by
  classical
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ =>
    (hM (e i)).mul (moving_dir L s x w (fun t=>col t i) (dcol i) hL (hcol i) (M (col s i)) (hM _)))
  apply h.congr_deriv
  apply Finset.sum_congr rfl
  intro i _
  simp only [tangent,sub_self,zero_smul,add_zero]
  ring

theorem joint_diff [Fintype K] (L : ℝ×E→ℝ) (s : ℝ) (x : E) (e : K→E)
    (col : ℝ→K→E) (hL : ContDiffAt ℝ 2 L (s,x))
    (hcol : ∀ i,DifferentiableAt ℝ (fun t=>col t i) s) :
    DifferentiableAt ℝ (pair L e col) (s,x) := by
  have hd := (hL.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  apply DifferentiableAt.fun_sum
  intro i _
  have hu : DifferentiableAt ℝ (fun z : ℝ×E => read L (e i) z.1 z.2) (s,x) :=
    hd.clm_apply (differentiableAt_const _)
  have hv : DifferentiableAt ℝ (fun z : ℝ×E => (0,col z.1 i) : ℝ×E→ℝ×E) (s,x) :=
    differentiableAt_const _ |>.prodMk ((hcol i).comp (s,x) (g:=fun t => col t i) (f:=Prod.fst) differentiableAt_fst)
  exact hu.mul (hd.clm_apply hv)
end
end ColdStartV13.VisitMovingColumnPair
#print axioms ColdStartV13.VisitMovingColumnPair.pair_derivative
