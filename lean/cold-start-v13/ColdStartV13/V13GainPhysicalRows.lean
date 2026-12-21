import ColdStartV13.RegSpaceGainBlockRows
import ColdStartV13.RegSpaceGainAffineBudget
import ColdStartV13.ImplicitRowGainKernel
import ColdStartV13.ImplicitRowContinuumScale

/-!
# True physical posterior gain-center row bound for H=aI

Uses the actual finite signed gain-leg kernel, all physical
(x/r,Z) input blocks, and the exact d=x+r·gᵀZ affine budget.
This is the continuum spatial center derivative estimate, not
the subsequent Gaussian Sobolev parameter-product induction.
-/

namespace ColdStartV13.V13GainPhysicalRows

open Finset Set MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.GibbsCurvature ColdStartV13.ImplicitRowTaylor
open ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.ImplicitRowPhysicalScale ColdStartV13.ImplicitRowContinuumScale
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.ImplicitRowKernelBlocks ColdStartV13.ImplicitRowVolterra
open ColdStartV13.ImplicitRowPathOrderTerms ColdStartV13.ImplicitRowKernelExact
open ColdStartV13.ImplicitRowGainKernel ColdStartV13.RegSpaceGainAffineBudget
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.RegSpaceVolterraEuclidean
open ColdStartV13.RegSpaceGainBlockRows
open scoped ContDiff

noncomputable section

universe u
variable {J ι : Type u} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
abbrev GainInput := V (Option J×ι)

set_option maxHeartbeats 1400000 in
/-- The exact physical coefficient cap of the true continuum
center displacement, with every physical input block retained.
The signed kernel and basepoint are unchanged by normalization. -/
theorem actual_gain_center_physical_budget {U : V ι→ℝ} {κ : ℝ} {a : NNReal} {R h : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hR : 0<R) (hh : 0<h)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hdU : Differentiable ℝ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x)
    (r : C(UnitInterval,ℝ)) (hr : ∀ t,h≤r t) (hr1 : ∀ t,r t≤1)
    (g : J→C(UnitInterval,ℝ)) (hg : ∀ t,energy (fun j=>g j t)≤1)
    (A : J→ℝ→ℝ) (hA : ∀ j,IntegrableOn (A j) (Icc 0 1) volume)
    (Y d Q : GainInput (J:=J) (ι:=ι)→C(UnitInterval,V ι))
    (hY : ContDiff ℝ ω Y) (hd : ContDiff ℝ ω d) (hQ : ContDiff ℝ ω Q)
    (hEq : ∀ y,Y y-d y=gainOperator (fun j=>-(R^2) • g j) A hA (Q y))
    (hFQ : ∀ y t,extend (Q y) t=posteriorForce (scaledPotential U a)
      (extend r t) (extend (Y y) t))
    (hAff : ∀ y t,extend (d y) t=scalarRead (gainAffineCoefficients R
      (fun j=>g j (projIcc (0:ℝ) 1 zero_le_one t))) y)
    (out : Option J) (x : GainInput (J:=J) (ι:=ι)) {L : ℝ} (hL : 0≤L) (hα : (a:ℝ)*L≤1/8)
    (hMass : (∑ j,‖-(R^2) • g j‖ * ∫ t in Icc (0:ℝ) 1,|A j t|)≤L)
    {k : ℕ} (hk' : 0<k) :
    ((a:ℝ)*L)*(8*(2*R))^k*h/h^k ∈ budgetSet
      (rowTensor (fun y t=>includeBlock out (extend (Y y) t))
        (fun y t=>includeBlock out (extend (d y) t)) x k)
      (fun _ w=>Real.sqrt (energy w)) := by
  let b := 2*R
  have hb : 0<b := by dsimp [b]; positivity
  let T := fun v : GainInput (J:=J) (ι:=ι)=>x+(h/b) • v
  have hT : ContDiff ℝ ω T := by unfold T; fun_prop
  let Yn := fun v=>h⁻¹ • Y (T v)
  let dn := fun v=>h⁻¹ • d (T v)
  let Qn := fun v=>h⁻¹ • Q (T v)
  let w := fun j=>-(R^2) • g j
  let P := gainOperator (E:=V ι) w A hA
  let Pl := gainOperator (E:=GainInput (J:=J) (ι:=ι)) w A hA
  let K := gainKernel w A
  let G := fun (t : ℝ) j=>g j (projIcc (0:ℝ) 1 zero_le_one t)
  let η := fun (t : ℝ) j=>gainAffineCoefficients R (G t) j/b
  let z := fun t=>h⁻¹ • scalarRead (gainAffineCoefficients R (G t)) x
  have hYn : ContDiff ℝ ω Yn := (hY.comp hT).const_smul _
  have hdn : ContDiff ℝ ω dn := (hd.comp hT).const_smul _
  have hQn : ContDiff ℝ ω Qn := (hQ.comp hT).const_smul _
  have hEqn (y : GainInput (J:=J) (ι:=ι)) : Yn y-dn y=P (Qn y) := by
    have hE := congrArg (fun v : C(UnitInterval,V ι)=>h⁻¹ • v) (hEq (T y))
    calc
      _ = h⁻¹ • (Y (T y)-d (T y)) := (smul_sub h⁻¹ _ _).symm
      _ = h⁻¹ • P (Q (T y)) := hE
      _ = _ := (P.map_smul h⁻¹ _).symm
  have hFQn (y : GainInput (J:=J) (ι:=ι)) (t : ℝ) :
      extend (Qn y) t=normalizedPathForce U a h r t (extend (Yn y) t) := by
    change h⁻¹ • extend (Q (T y)) t =
      h⁻¹ • posteriorForce (scaledPotential U a) (extend r t)
        (h • (h⁻¹ • extend (Y (T y)) t))
    rw [smul_smul,mul_inv_cancel₀ hh.ne',one_smul,hFQ]
  have hη (t : ℝ) : energy (η t)≤1 :=
    gainAffine_scaled_energy R (G t) hR (hg (projIcc (0:ℝ) 1 zero_le_one t))
  have hD (t : ℝ) : scalarRead (ι:=ι) (η t) =
      b⁻¹ • scalarRead (gainAffineCoefficients R (G t)) := by
    ext1 y
    apply PiLp.ext
    intro q
    change scalarRead (η t) y q = (b⁻¹ • scalarRead (gainAffineCoefficients R (G t)) y) q
    rw [PiLp.smul_apply,smul_eq_mul,scalarRead_apply,scalarRead_apply,mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp [η]
    ring
  have hAffn (y : GainInput (J:=J) (ι:=ι)) (t : ℝ) :
      extend (dn y) t=affineRead (η t) (z t) y := by
    change h⁻¹ • extend (d (x+(h/b) • y)) t=scalarRead (η t) y+z t
    have he : h⁻¹*(h/b)=b⁻¹ := by field_simp
    rw [hAff,hD,map_add,map_smul]
    dsimp [z,G]
    rw [smul_add,smul_smul,he]
    simp only [smul_apply]
    abel
  have hUnit := normalized_actual_posterior_gain_block_rows out hk ha hh hsc hdU hLip x₀ hmode
    r hr hr1 K (gainKernel_integrable w A hA) P (gainOperator_kernel w A hA)
    Pl (gainOperator_kernel w A hA) Yn dn Qn hYn hdn hQn hEqn hFQn
    η z hη hAffn 0 hL hα (fun i=>(gainKernel_row_mass w A hA i).trans hMass) hk'
  let Yp := fun y t=>includeBlock out (extend (Y y) t)
  let dp := fun y t=>includeBlock out (extend (d y) t)
  have hYp (j : ℝ) : ContDiff ℝ ω (fun y=>Yp y j) := by
    have hP := (mapPath (includeBlock (ι:=ι) out)).contDiff.comp hY
    exact extendFamily_contDiff _ hP j
  have hdp (j : ℝ) : ContDiff ℝ ω (fun y=>dp y j) := by
    have hP := (mapPath (includeBlock (ι:=ι) out)).contDiff.comp hd
    exact extendFamily_contDiff _ hP j
  have heY : (fun y t=>includeBlock out (extend (Yn y) t)) = unitRows Yp x h b := by
    funext y t
    exact (includeBlock out).map_smul _ _
  have hed : (fun y t=>includeBlock out (extend (dn y) t)) = unitRows dp x h b := by
    funext y t
    exact (includeBlock out).map_smul _ _
  rw [heY,hed] at hUnit
  exact physical_continuum_row_budget_of_unit Yp dp x hh hb hYp hdp _ k hUnit

end
end ColdStartV13.V13GainPhysicalRows
