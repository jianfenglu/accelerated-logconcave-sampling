import ColdStartV13.VisitGaussianOffTreeEndG
import ColdStartV13.VisitController
import ColdStartV13.QuadratureExact

open private ColdStartV13.QuadratureTensor.gridWeight ColdStartV13.QuadratureTensor.kernel_read from ColdStartV13.QuadratureTensor

namespace ColdStartV13.VisitGaussianOffTreeReturnIdentity
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.VisitController (outputWeight order_gridN gridN)
open ColdStartV13.VisitGaussianOffTreeSolve ColdStartV13.VisitGaussianOffTreeEndG
open ColdStartV13.Quadrature ColdStartV13.QuadratureExact ColdStartV13.QuadratureTail ColdStartV13.VisitCoefficients
open ColdStartV13.QuadratureTensor (gridRead)
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

private theorem cardinal {n : ℕ} (hn : 0 < n) (i k : Fin (n+1)) :
    readRow n (fun j => mode j (node n k)) i = if i = k then 1 else 0 := by
  have e (j : ℕ) : mode j (node n k) = Real.cos ((j : ℝ)*angle n k) := by
    rw [mode,node,show 1-2*((1-Real.cos (angle n k))/2)=Real.cos (angle n k) by ring,
      Polynomial.Chebyshev.T_real_cos]
    norm_cast
  rw [show (fun j=>mode j (node n k))=(fun j : ℕ=>Real.cos ((j:ℝ)*angle n k)) from funext e]
  change ColdStartV13.QuadratureTensor.gridWeight n (fun j : ℕ=>Real.cos ((j:ℝ)*angle n k)) i = _
  simpa only [Fin.val_inj] using ColdStartV13.QuadratureTensor.kernel_read hn (i:ℕ) (k:ℕ) (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ k.isLt)

private theorem datum_integral (p : ℕ) (hp : 1 ≤ p) (i : Clock p) :
    readRow ((2^p)^2) (moments (fun _=>1) 1) i = outputWeight p i := by
  let n := gridN p
  let m : ℕ := (2^p)^2
  have hm : order n = m := order_gridN p hp
  have hmpos : 0 < m := by dsimp only [m]; positivity
  have mw (j : ℕ) (hj : j ∈ range (m+1)) :
      moments (fun _=>1) 1 j =
        ∑ k ∈ range (m+1), clenshawCurtis n k * Real.cos ((j:ℝ)*angle m k) := by
    simp only [moments,one_mul]
    change (∫ x in (0:ℝ)..1,(Polynomial.Chebyshev.T ℝ (j:ℤ)).eval (1-2*x)) = _
    rw [integrate_shifted_cosine,←hm]
    exact (cosineMoment_exact_clenshawCurtis (show j≤order n+1 by
      rw [hm]; exact (Nat.le_of_lt_succ (mem_range.mp hj)).trans (Nat.le_succ _))).symm
  change datumWeight m (moments (fun _=>1) 1) i = clenshawCurtis n i
  unfold datumWeight
  have hw : (∑ j ∈ range (m+1), moments (fun _=>1) 1 j *
      ((2*endpointFactor m j/(m:ℝ))*(endpointFactor m i*Real.cos ((j:ℝ)*angle m i)))) =
      ∑ j ∈ range (m+1), (∑ k ∈ range (m+1), clenshawCurtis n k * Real.cos ((j:ℝ)*angle m k)) *
      ((2*endpointFactor m j/(m:ℝ))*(endpointFactor m i*Real.cos ((j:ℝ)*angle m i))) :=
    sum_congr rfl (fun j hj=>congrArg (· * _) (mw j hj))
  rw [hw]
  simp_rw [sum_mul]
  rw [sum_comm]
  simp_rw [mul_assoc,←mul_sum]
  have H(k : ℕ)(hk:k∈range (m+1)):
      (∑ j ∈ range (m+1), Real.cos ((j:ℝ)*angle m k) *
        ((2*endpointFactor m j/(m:ℝ))*(endpointFactor m i*Real.cos ((j:ℝ)*angle m i)))) =
        if (i:ℕ)=k then 1 else 0 :=
    ColdStartV13.QuadratureTensor.kernel_read hmpos i k (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ (mem_range.mp hk))
  calc
    _ = ∑ k ∈ range (m+1),clenshawCurtis n k*(if (i:ℕ)=k then 1 else 0) :=
      sum_congr rfl (fun k hk=>congrArg (clenshawCurtis n k * ·) (H k hk))
    _ = _ := by
      have hi : (i:ℕ)∈range (m+1) := mem_range.mpr i.isLt
      simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,hi,ite_true]

private def zeroIndex {p : ℕ} (i : Clock p) : Cube p :=
  (i,0,(outIndex i).2.2)

private theorem zeroForce (C : Data d) {r R δ : ℝ} (h : Valid C r R δ)
    (x : E) (z : E×E) (i : Clock C.p) :
    forceFit C h x z (zeroIndex i) = C.frame.force r x := by
  have hp : 1 ≤ C.p := C.p1
  have hv : tAt C.p R (zeroIndex i)=0 := by
    change time C.p R (node (2^C.p) 0)=0
    simpa [node,angle] using time_zero C.p R
  have hz : θAt C.p R C.L (zeroIndex i)=0 := (out_coords hp i R C.L).2
  have hs : scale C.p R C.L (zeroIndex i)=1 := by rw [scale,hv,hz]; norm_num [radial]
  have hc : ∀ j,coefficient C.p r δ R C.L (zeroIndex i) j=0 := by
    intro j
    simp [coefficient,hv,hz]
  have ha : fit C h x z (zeroIndex i)=x := by
    rw [fit_eq]
    simp [rhs,hv,hz,hc]
  simp only [forceFit,nodeForce,hs,mul_one,ha]

set_option maxHeartbeats 300000 in
/-- The exact end-spare identity of §4–5 for the original arbitrary
off-tree geometry. No exact-ODE surrogate is used for the child forces. -/
theorem fitted (C : Data d) {r R δ : ℝ} (h : Valid C r R δ) (x : E) (z : E×E) :
    fitG C h x z =
      z.2+δ • (C.frame.force r x-
        ∑ i : Clock C.p,outputWeight C.p i • forceFit C h x z (outIndex i)) := by
  let p := C.p
  let m : ℕ := 2^p
  let mid : Axis p := (outIndex (0:Clock p)).2.2
  have hp : 1 ≤ p := C.p1
  have hm : 0 < m := by dsimp only [m]; positivity
  have h0 (v : Axis p) : readRow m (fun j=>mode j 0) v=if v=(0:Axis p) then 1 else 0 := by
    have eh : node m (0:Axis p) = 0 := by simp [node,angle]
    simpa only [eh] using cardinal hm v 0
  have h1 (v : Axis p) : readRow m (fun j=>mode j 1) v=if v=(Fin.last m:Axis p) then 1 else 0 := by
    have eh : node m (Fin.last m : Axis p)=1 := last_node p
    simpa only [eh] using cardinal hm v (Fin.last m)
  have hmid (v : Axis p) : readRow m (fun j=>mode j (1/2)) v=if v=mid then 1 else 0 := by
    have eh : node m mid=1/2 := mid_node hp
    simpa only [eh] using cardinal hm v mid
  have hh : ∑ i : Clock p,outputWeight p i=1 := by
    change (∑ i : Clock p,clenshawCurtis (gridN p) i)=1
    rw [Fin.sum_univ_eq_sum_range]
    simpa only [←order_gridN p hp,clenshawCurtis] using weight_mass_one (gridN p) ((order (gridN p):ℝ)^2-1)
  have hid (i : Clock p) : (i,Fin.last m,mid) = outIndex i := rfl
  have hzid (i : Clock p) : (i,0,mid) = zeroIndex i := rfl
  let F := forceFit C h x z
  let T(b : Axis p)(j : Cube p) :=
    outputWeight p j.1 * (if j.2.1=b then 1 else 0) * (if j.2.2=mid then 1 else 0)
  have row (j : Cube p) :
      thetaG p r δ R C.L 1 (1/2) j = δ*(T 0 j-T (Fin.last m) j) := by
    simp only [thetaG,zRow,sub_self,smul_zero,add_zero,gRow,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    change δ *
      (tensor p (readRow (m^2) (moments (fun _=>1) 1)) (readRow m (fun j=>mode j 0))
          (readRow m (fun j=>mode j (1/2))) j -
        tensor p (readRow (m^2) (moments (fun _=>1) 1)) (readRow m (fun j=>mode j 1))
          (readRow m (fun j=>mode j (1/2))) j) = _
    have di : readRow (m^2) (moments (fun _=>1) 1) j.1 = outputWeight p j.1 :=
      datum_integral p hp j.1
    simp only [tensor,T,di,h0,h1,hmid]
  classical
  have sums (b : Axis p) :
      (∑ j,T b j • F j)=∑ i : Clock p,outputWeight p i • F (i,b,mid) := by
    simp [T,Fintype.sum_prod_type,mul_ite,ite_smul]
  have S₀ : (∑ i : Clock p,outputWeight p i • F (i,0,mid)) = C.frame.force r x := by
    simp only [hzid,F,zeroForce,←Finset.sum_smul,hh,one_smul]
  have S₁ : (∑ i : Clock p,outputWeight p i • F (i,Fin.last m,mid)) =
      ∑ i : Clock C.p,outputWeight C.p i • forceFit C h x z (outIndex i) := by
    simp only [hid,F,p]
  unfold fitG
  change z.2+(∑j,thetaG p r δ R C.L 1 (1/2) j • F j)=_
  simp only [row,mul_smul,←Finset.smul_sum,sub_smul,Finset.sum_sub_distrib,sums,S₀,S₁]

end
end ColdStartV13.VisitGaussianOffTreeReturnIdentity
#print axioms ColdStartV13.VisitGaussianOffTreeReturnIdentity.fitted
