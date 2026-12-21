import ColdStartV13.RegSpaceGainBlockRows
import ColdStartV13.V13SignedAngularComposedReadoutBudget
import ColdStartV13.ImplicitRowUniformIntegral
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

namespace ColdStartV13.SignedAngularActualReadoutPrice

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
open ColdStartV13.SignedAngularComposedReadoutBudget ColdStartV13.ImplicitRowUniformIntegral
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowNormalizedBlocks
open ColdStartV13.RegSpaceEuclideanCaps ColdStartV13.ImplicitRowIntegralTensor
open ColdStartV13.ImplicitRowFinitePrimitive ColdStartV13.ImplicitRowAffineExpansion ColdStartV13.ImplicitRowStars
open ColdStartV13.ImplicitRowLinearSplit ColdStartV13.ImplicitRowAffinePush ColdStartV13.ImplicitRowAffineStars
open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open scoped ContDiff

noncomputable section

universe u
variable {J ι : Type u} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
abbrev GainInput := V (Option J×ι)

set_option maxHeartbeats 2200000 in
/-- The exact physical coefficient cap of the true continuum
center displacement, with every physical input block retained.
The signed kernel and basepoint are unchanged by normalization. -/
theorem actual_gain_readout_physical_budget {U : V ι→ℝ} {κ : ℝ} {a : NNReal} {R h : ℝ}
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
    (a:ℝ)*(64*(2*R))^k*h/h^k ∈ budgetSet
      (rowTensor (fun y t=>includeBlock out (extend (Q y) t))
        (fun _ _=>0) x k)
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
  let In:=includeBlock (ι:=ι) out
  let Yp:=fun y j=>In (extend (Yn y) j)
  let dp:=fun y j=>In (extend (dn y) j)
  let Qp:=fun y j=>In (extend (Qn y) j)
  have hy (j:ℝ):ContDiff ℝ ω (fun y=>Yp y j):=
    extendFamily_contDiff _ ((mapPath In).contDiff.comp hYn) j
  let D:=fun j:ℝ=>In.comp (scalarRead (ι:=ι) (η j))
  let Z:=fun j=>In (z j)
  have hDn(j:ℝ):‖D j‖≤1:=lifted_scalarRead_norm_le out (η j) (hη j)
  have hdp:dp=(fun y j=>D j y+Z j):=by
    funext y j
    change In (extend (dn y) j)=_
    rw [hAffn]
    exact congrFun (lifted_affineRead_eq out (η j) (z j)) y
  let f:=normalizedPathForce U a h r
  let fL:=fun j=>liftForce out (f j)
  let F:=scaledPotential U a
  have ha':(0:ℝ)<a:=ha
  have hLF:=ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz hdU a hLip
  have hdF:Differentiable ℝ F:=
    hdU.comp (show Differentiable ℝ (fun x:V ι=>Real.sqrt (a:ℝ)•x) by fun_prop)
  have hF:ContDiff ℝ 1 F:=contDiff_one_iff_fderiv.mpr ⟨hdF,hLF.continuous⟩
  have hInt:=scaled_integrable ha'
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hdU.continuous x₀ hmode)
  have hrlo(j:ℝ):h≤extend r j:=hr (projIcc (0:ℝ) 1 zero_le_one j)
  have hrhi(j:ℝ):extend r j≤1:=hr1 (projIcc (0:ℝ) 1 zero_le_one j)
  have hfc (j:ℝ):ContDiff ℝ ω (f j):=by
    have hp:=posteriorForce_contDiff F ha hF hLF hInt (hh.trans_le (hrlo j))
    let S:V ι→L[ℝ]V ι:=h • ContinuousLinearMap.id ℝ (V ι)
    exact (hp.comp S.contDiff).const_smul h⁻¹
  have hfL(j:ℝ):ContDiff ℝ ω (fL j):=liftForce_contDiff out _ (hfc j)
  have hFor(j:ℝ)(n:ℕ)(hn:0<n):
      allSplits (coeffTensor (fJet fL Yp 0 j n)) ((a:ℝ)*(2:ℝ)^n) ∧
      allTests (coeffTensor (fJet fL Yp 0 j n)) (fun _ w=>Real.sqrt (energy w))
        ((a:ℝ)*(2:ℝ)^n):=by
    have hc:=normalized_posteriorForce_euclidean_caps hk ha hh (hrlo j) (hrhi j)
      hsc hdU hLip x₀ hmode (extend (Yn 0) j) hn
    apply liftForce_euclidean_controls out (f j) (hfc j) _ n (by positivity)
    · change allSplits (coeffTensor (jet (f j) (projectBlock out (includeBlock out (extend (Yn 0) j))) n)) _
      rw [project_includeBlock]
      exact hc.1
    · change allTests (coeffTensor (jet (f j) (projectBlock out (includeBlock out (extend (Yn 0) j))) n)) _ _
      rw [project_includeBlock]
      exact hc.2
  let c:=fun n:ℕ=>((a:ℝ)*L)*(8:ℝ)^n
  have hUnit (n:ℕ)(hn:0<n):c n∈budgetSet (rowTensor Yp dp 0 n) (fun _ w=>Real.sqrt (energy w)):=
    normalized_actual_posterior_gain_block_rows out hk ha hh hsc hdU hLip x₀ hmode
      r hr hr1 K (gainKernel_integrable w A hA) P (gainOperator_kernel w A hA)
      Pl (gainOperator_kernel w A hA) Yn dn Qn hYn hdn hQn hEqn hFQn
      η z hη hAffn 0 hL hα (fun i=>(gainKernel_row_mass w A hA i).trans hMass) hn
  have hUnit' (n:ℕ)(hn:0<n):
      c n∈budgetSet (rowTensor Yp (fun y j=>D j y+Z j) 0 n) (fun _ w=>Real.sqrt (energy w)):=by
    rw [←hdp]
    exact hUnit n hn
  have hc(n:ℕ):c n≤(8:ℝ)^n:=
    mul_le_of_le_one_left (by positivity) (hα.trans (by norm_num))
  have hdc(j:ℝ):ContDiff ℝ ω (fun y=>D j y+Z j):=(D j).contDiff.add contDiff_const
  have hNL(j:ℝ):
      allSplits (coeffTensor (jet (fun y=>Qp y j) 0 k)) ((a:ℝ)*64^k) ∧
      allTests (coeffTensor (jet (fun y=>Qp y j) 0 k)) (fun _ w=>Real.sqrt (energy w)) ((a:ℝ)*64^k):=by
    have h:=uniform_readout_budget fL Yp (fun y j=>D j y+Z j) hy hdc 0 ha'.le j hfL hFor
      (affine_row_split D Z hDn 0)
      (fun j n hn=>affine_jet_higher_zero (D j) (Z j) 0 n hn)
      (affine_row_push_energy D Z hDn 0) c hk'
      (fun n hn _=>hUnit' n hn) (fun n _ _=>hc n)
    have he:(fun y=>Qp y j)=(fun y=>fL j (Yp y j)):=by
      funext y
      change In (extend (Qn y) j)=In (f j (projectBlock out (In (extend (Yn y) j))))
      rw [project_includeBlock,hFQn]
    rwa [he]
  let Qm:=fun y j=>In (extend (Q y) j)
  let qm:=fun (_:GainInput (J:=J) (ι:=ι)) (_:ℝ)=>(0:GainInput (J:=J) (ι:=ι))
  have hQm(j:ℝ):ContDiff ℝ ω (fun y=>Qm y j):=
    extendFamily_contDiff _ ((mapPath In).contDiff.comp hQ) j
  have heQ:Qp=unitRows Qm x h b:=by
    funext y j
    exact In.map_smul _ _
  let C := h*b^k/h^k
  have hC : 0≤C:=by dsimp [C]; positivity
  have h1 : C*(h⁻¹*(h/b)^k)=1:=by
    dsimp [C]
    rw [div_pow]
    field_simp
  have hC' : C*((a:ℝ)*64^k)=(a:ℝ)*(64*(2*R))^k*h/h^k:=by
    dsimp [C,b]
    rw [mul_pow (64:ℝ) (2*R)]
    ring
  refine ⟨hC' ▸ mul_nonneg hC (by positivity),fun j=>?_⟩
  have hg:=hNL j
  have hg':allSplits (rowTensor (unitRows Qm x h b) (unitRows qm x h b) 0 k j) ((a:ℝ)*64^k) ∧
      allTests (rowTensor (unitRows Qm x h b) (unitRows qm x h b) 0 k j)
        (fun _ w=>Real.sqrt (energy w)) ((a:ℝ)*64^k):=by
    rw [←heQ]
    simpa only [rowTensor,unitRows,qm,smul_zero,sub_zero] using hg
  have hg'' := scaled_controls hg'.1 hg'.2 hC
  rw [continuum_unit_row_tensor_eq Qm qm x h b hQm (fun _=>contDiff_const) k j,hC'] at hg''
  simpa only [←mul_assoc,h1,one_mul] using hg''

end
end ColdStartV13.SignedAngularActualReadoutPrice
#print axioms ColdStartV13.SignedAngularActualReadoutPrice.actual_gain_readout_physical_budget

