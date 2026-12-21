import ColdStartV13.VisitCoefficientPhysicalPath
import ColdStartV13.VisitTerminalPaddedFrame
import ColdStartV13.StandardAxiomAudit
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-! Along the real physical clock the body coefficients are linear in
length. Their actual spare-completed terminal axes satisfy absolute
derivative bounds, uniformly in the number of rows. -/
namespace ColdStartV13.V0903ClockRemainderAxes
open Real InnerProductSpace WithLp Set
open ColdStartV13.VisitTerminalPaddedFrame (C act ncol gs init sp ax rho)
open ColdStartV13.VisitCoefficientPhysicalPath (mass full tangent tangent_deriv tangent_mass)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
noncomputable section
variable {m:ℕ}

set_option backward.isDefEq.respectTransparency false in
theorem jet (a:Fin m→ℝ)(i:Fin m){s:ℝ}(hs:s∈Icc (0:ℝ) (1/16))(hA:mass a≤2):
    let η:=fun t:ℝ=>fun k=>t*a k
    let e:=fun t=>act (η t)
    let n:=fun t=>ncol (η t) i
    HasDerivAt e (deriv e s) s ∧ HasDerivAt n (deriv n s) s ∧
      ‖deriv e s‖≤2 ∧ ‖deriv n s‖≤5 ∧ mass (η s)≤1/128:=by
  intro η e n
  have pos:0≤mass a:=Finset.sum_nonneg (fun j _=>sq_nonneg _)
  have mb:mass (η s)=s^2*mass a:=by simp only [η,mass,mul_pow,←Finset.mul_sum]
  have mm:mass (η s)≤1/128:=by
    rw [mb]
    have q:=mul_le_mul_of_nonneg_left hA (sq_nonneg s)
    nlinarith only [q,mul_nonneg (sub_nonneg.mpr hs.2) (add_nonneg hs.1 (by norm_num : (0:ℝ)≤1/16))]
  let h:=tangent 1 (η s) a
  let A:Option (Fin (m+1))→ℝ:=fun k=>k.elim 0 h
  have tm:mass h≤4:=(tangent_mass 1 _ _ (by linarith only [mm])).trans (by linarith only [hA])
  have ef (t:ℝ)(j:Fin (m+1)):spareCompletion (η t) j=full 1 (η t) j:=by
    induction j using Fin.lastCases with
    | last=>simp [spareCompletion,full,mass]
    | cast i=>simp [spareCompletion,full]
  have dc:HasDerivAt (fun t j=>(e t) j) A s:=by
    apply hasDerivAt_pi.2
    intro j
    cases j with
    | none=>exact hasDerivAt_const _ _
    | some j=>
      change HasDerivAt (fun t=>spareCompletion (η t) j) (h j) s
      simp_rw [ef]
      exact tangent_deriv a (fun k=>by simpa only [η,one_mul] using (hasDerivAt_id' s).mul_const (a k))
        (by linarith only [mm]) j
  have de:HasDerivAt e (toLp 2 A) s:=by
    let E:=fun _ : Option (Fin (m+1))=>ℝ
    have tmp:=(PiLp.hasFDerivAt_toLp (𝕜:=ℝ) (E:=E) 2 (e s).ofLp).comp_hasDerivAt s dc
    convert tmp using 1 <;> rfl
  have en:‖deriv e s‖≤2:=by
    rw [de.deriv]
    have he:‖(toLp 2 A:C m)‖^2=mass h:=by
      rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_option]
      change (0:ℝ)^2+∑j,(h j)^2=_
      rw [zero_pow (by decide : (2:ℕ)≠0),zero_add];rfl
    nlinarith only [he,tm,norm_nonneg (toLp 2 A:C m)]
  have di:HasDerivAt (fun t=>η t i) (a i) s:=by
    simpa only [η,one_mul] using (hasDerivAt_id' s).mul_const (a i)
  have dn:=((di.smul (de.add_const (gs m))).sub_const (init i))
  have ds:HasDerivAt n (a i • (e s+gs m)+η s i • (toLp 2 A)) s:=by
    convert dn using 1 <;> first | rfl | abel
  have eu:‖e s‖=1:=by
    have u:=VisitTerminalPaddedFrame.unit (η s) mm
    rw [real_inner_self_eq_norm_sq] at u
    nlinarith only [u,norm_nonneg (e s)]
  have gu:‖gs m‖=1:=by simp [gs,ax,EuclideanSpace.single]
  have ai:|a i|≤2:=by
    have hi: (a i)^2≤mass a:=Finset.single_le_sum (f:=fun j=>(a j)^2)
      (fun _ _=>sq_nonneg _) (Finset.mem_univ i)
    nlinarith only [hi,hA,sq_abs (a i),abs_nonneg (a i)]
  refine ⟨by rw [de.deriv];exact de,by rw [ds.deriv];exact ds,en,?_,mm⟩
  rw [ds.deriv]
  have ea:‖(toLp 2 A:C m)‖≤2:=by rwa [de.deriv] at en
  have nt:=norm_add_le (a i • (e s+gs m)) (η s i • (toLp 2 A:C m))
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs] at nt
  have sz:|η s i|≤1/8:=by
    change |s*a i|≤1/8
    rw [abs_mul,abs_of_nonneg hs.1]
    exact (mul_le_mul hs.2 ai (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have bb:‖e s+gs m‖≤2:=(norm_add_le _ _).trans (by rw [eu,gu];norm_num)
  have p₁:=mul_le_mul ai bb (norm_nonneg _) (by norm_num)
  have p₂:=mul_le_mul sz ea (norm_nonneg _) (by norm_num)
  linarith only [nt,p₁,p₂]

end
end ColdStartV13.V0903ClockRemainderAxes
#assert_standard_axioms ColdStartV13.V0903ClockRemainderAxes.jet
