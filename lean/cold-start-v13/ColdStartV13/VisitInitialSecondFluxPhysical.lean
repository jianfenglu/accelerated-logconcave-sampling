import ColdStartV13.VisitInitialDoubleFlux
import ColdStartV13.VisitSpatialFluxEnergy
namespace ColdStartV13.VisitInitialSecondFluxPhysical
open MeasureTheory ProbabilityTheory Set Filter Finset InnerProductSpace
open ColdStartV13.VisitInitialMovingDivergence ColdStartV13.VisitInitialObservationPotential
open ColdStartV13.VisitInitialDivergenceTower ColdStartV13.VisitInitialLieForce ColdStartV13.VisitInitialDoubleFlux
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.CurvatureBridge ColdStartV13.GaussianConvolution
open ColdStartV13.ForceMixing ColdStartV13.GainActualForwardClock ColdStartV13.VisitSpatialFluxEnergy ColdStartV13.VisitObservationBochner
open private ColdStartV13.VisitInitialDoubleFlux.kernel_dir ColdStartV13.VisitInitialDoubleFlux.di_slice from ColdStartV13.VisitInitialDoubleFlux
open private ColdStartV13.VisitInitialDivergenceTower.kernel_smooth ColdStartV13.VisitInitialDivergenceTower.domain_open from ColdStartV13.VisitInitialDivergenceTower
open private ColdStartV13.GaussianSobolev.partial_swap from ColdStartV13.GaussianSobolev
open private ColdStartV13.VisitSpatialFluxEnergy.entry_smooth from ColdStartV13.VisitSpatialFluxEnergy
open private ColdStartV13.VisitInitialObservationPotential.potential_smooth from ColdStartV13.VisitInitialObservationPotential
open ColdStartV13.GaussianObservation
open scoped Topology ContDiff NNReal
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "P" => ℝ×E

/-- The physical flux is exactly one quarter of the tested spatial
divergence plus three quarters gain times the squared Jacobian row.
All evaluations are at the same observation, not independent copies. -/
theorem actual_flux_physical {U:E→ℝ} {κ:ℝ} {a:ℝ≥0}
    (hk:1≤κ) (ha:0<a) (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (X:E) (k i:ι) (v:ℝ) (hv:(v/2)^2<1) (hne:v≠0) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F
    let b := drift F X
    let g := v/2
    let s := Real.sqrt (1-g^2)
    let W := obsPotential (gibbs F) X 1 g s
    let A := fun (k i:ι)=>entry (f s) X g (basisDir k) (fun _:Fin 1=>i)
    let q := WeightedRowBochner.divergence W (fun j=>entry (f s) X g (basisDir k) (Fin.cons j (fun _:Fin 1=>i)))
    let B := fun z:E=>∑ j,A j i z*A k j z
    (fun z:E=>advance b (kernel f X k) 1 i (v,z))=fun z=> (1/4:ℝ)*q z+(3*g/4)*B z := by
  intro F f b g s W A q B
  have hs : 0<s := Real.sqrt_pos.mpr (sub_pos.mpr hv)
  have hF : ContDiff ℝ 1 F := hU.comp (show ContDiff ℝ 1 (fun z:E=>Real.sqrt (a:ℝ) • z) by fun_prop)
  have hZ := scaled_integrable (show 0<(a:ℝ) from ha)
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure (gibbs F) := gibbs_probability hZ
  have hL := GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip a
  have hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ:Set E)) :=
    contDiffOn_infty.2 (fun m=>actual_meanForce_joint_smooth hk (show 0<(a:ℝ) from ha) hU hsc hLip x₀ hmode m)
  have hfs : ContDiff ℝ ∞ (f s) := contDiff_iff_contDiffAt.2 (fun y=>
    (hf.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds (show (s,y)∈Ioi (0:ℝ) ×ˢ (univ:Set E) from ⟨hs,trivial⟩))).comp y
      (contDiffAt_const.prodMk contDiffAt_id))
  let Φ := smoothedPotential (gibbs F) s
  have hφ : ContDiff ℝ 2 Φ := smoothedPotential_contDiff _ hs
  have heF (j:ι) : (fun y:E=>f s y j)=partialD j Φ := by
    funext y
    have h := (hφ.differentiable (by norm_num) y).hasGradientAt.hasFDerivAt.fderiv
    rw [show partialD j Φ y=fderiv ℝ Φ y (basisDir j) from rfl,h,toDual_apply_apply]
    change meanForce (gibbs F) F s y j=inner ℝ (gradient Φ y) (basisDir j)
    rw [←meanForce_eq_gradient_smoothed hF hL hZ hs];simp [basisDir,EuclideanSpace.inner_single_right]
  have hcoord (j l:ι) (y:E) : partialD j (fun w:E=>f s w l) y=fderiv ℝ (f s) y (basisDir j) l := by
    let T:=EuclideanSpace.proj (𝕜:=ℝ) l
    have h:=T.hasFDerivAt.comp y ((hfs.differentiable (by simp) y).hasFDerivAt)
    exact congrArg (fun D:E→L[ℝ]ℝ=>D (basisDir j)) h.fderiv
  have sym (j l:ι) (y:E) : fderiv ℝ (f s) y (basisDir j) l=fderiv ℝ (f s) y (basisDir l) j := by
    rw [←hcoord,←hcoord,heF,heF];exact ColdStartV13.GaussianSobolev.partial_swap hφ j l y
  have hA (j l:ι) (z:E) : kernel f X j l (v,z)= A j l z/2 := by
    change _ = inner ℝ (basisDir j) (iteratedFDeriv ℝ 1 (f s) (X+g • z) (fun _:Fin 1=>basisDir l))/2
    rw [iteratedFDeriv_one_apply];simp [basisDir,EuclideanSpace.inner_single_left,kernel,pars,s,g]
  have hsym (j l:ι) (z:E) : kernel f X j l (v,z)=kernel f X l j (v,z) := congrArg (·/2) (sym l j (X+g • z))
  let V := fun (j:ι)=>entry (f s) X g (basisDir k) (Fin.cons j (fun _:Fin 1=>i))
  have hV (j:ι) : (fun z:E=>secondK f X k i j (v,z))=fun z=>(1/2:ℝ)*V j z := by
    funext z
    have hswap := hfs.contDiffAt.isSymmSndFDerivAt (by simp) (basisDir i) (basisDir j) (x:=X+g • z)
    change (fderiv ℝ (fderiv ℝ (f s)) (X+g • z) (basisDir i) (basisDir j)) k/2= (1/2:ℝ)*inner ℝ (basisDir k) _
    rw [hswap,iteratedFDeriv_two_apply];simp [basisDir,EuclideanSpace.inner_single_left];ring
  have hW : (fun z:E=>VisitInitialObservationPotential.potential F X (v,z))=W := by
    funext z;simp [W,obsPotential,VisitInitialObservationPotential.potential,g,s,shiftedCenter]
  funext z
  let p:P:=(v,z)
  have hp:p∈domain:=hv
  have H:=actual_second_flux hk ha hU hsc hLip x₀ hmode X k i p hp hne
  let S:=fun j=>di j (VisitInitialObservationPotential.potential F X)
  have hS (j:ι): S j p=partialD j W z := by
    rw [show S j p=partialD j (fun w:E=>VisitInitialObservationPotential.potential F X (v,w)) z from
      ColdStartV13.VisitInitialDoubleFlux.di_slice _ p ((ColdStartV13.VisitInitialObservationPotential.potential_smooth hZ X p hp 1).differentiableAt one_ne_zero) j,hW]
  have hO:=ColdStartV13.VisitInitialDivergenceTower.domain_open (ι:=ι)
  have hdk (j:ι):DifferentiableAt ℝ (secondK f X k i j) p := by
    have hK := (ColdStartV13.VisitInitialDivergenceTower.kernel_smooth X k j hf).contDiffAt (hO.mem_nhds hp)
    have hd : DifferentiableAt ℝ (di i (kernel f X k j)) p := (ContinuousLinearMap.apply ℝ ℝ ((0,basisDir i):P)).differentiableAt.comp p
      ((hK.fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero)
    have hg:DifferentiableAt ℝ (fun z:P=>z.1/2) p := by fun_prop
    have hgn:p.1/2≠0:=div_ne_zero hne (by norm_num)
    have h : DifferentiableAt ℝ (fun z:P=>di i (kernel f X k j) z/(z.1/2)) p := by
      simpa only [div_eq_mul_inv] using hd.fun_mul (hg.fun_inv (show p.1/2≠0 from hgn))
    apply h.congr_of_eventuallyEq
    filter_upwards [hO.mem_nhds hp,hg.continuousAt.eventually_ne hgn] with u hu hn
    rw [ColdStartV13.VisitInitialDoubleFlux.kernel_dir f X u i j k hf hu,mul_div_cancel_left₀ _ hn]
  have had : adj S (secondK f X k i) p=(1/2:ℝ)*q z := by
    unfold adj q WeightedRowBochner.divergence
    rw [Finset.mul_sum]
    apply sum_congr rfl;intro j _
    have hds:=ColdStartV13.VisitInitialDoubleFlux.di_slice (secondK f X k i j) p (hdk j) j
    change di j (secondK f X k i j) p=partialD j (fun w:E=>secondK f X k i j (v,w)) z at hds
    rw [hV] at hds
    have hdV := (ColdStartV13.VisitSpatialFluxEnergy.entry_smooth hfs X g (basisDir k) (Fin.cons j (fun _:Fin 1=>i))).differentiable (by norm_num) z
    have hdV' : partialD j (fun w:E=>(1/2:ℝ)*V j w) z=(1/2:ℝ)*partialD j (V j) z :=
      congrArg (fun L:E→L[ℝ]ℝ=>L (basisDir j)) (hdV.hasFDerivAt.const_mul (1/2:ℝ)).fderiv
    change S j p*secondK f X k i j p-di j (secondK f X k i j) p=(1/2:ℝ)*(partialD j W z*V j z-partialD j (V j) z)
    rw [hS,hds,hdV',show secondK f X k i j p=(1/2:ℝ)*V j z from congrFun (hV j) z];ring
  have hB : (∑ j,kernel f X j i p*kernel f X k j p) = (1/4:ℝ)*B z := by
    rw [Finset.mul_sum]
    apply sum_congr rfl;intro j _
    change kernel f X j i (v,z)*kernel f X k j (v,z)=_
    rw [hA,hA];ring
  have hB' : (∑ j,kernel f X i j p*kernel f X k j p) = (1/4:ℝ)*B z := by
    convert hB using 1
    exact sum_congr rfl (fun j _=>congrArg (·*kernel f X k j p) (hsym i j z))
  change advance b (kernel f X k) 1 i p=(1/2:ℝ)*adj S (secondK f X k i) p+
    g*(2*(∑ j,kernel f X j i p*kernel f X k j p)+∑ j,kernel f X i j p*kernel f X k j p) at H
  rw [H,had,hB,hB'];ring

end
end ColdStartV13.VisitInitialSecondFluxPhysical
#print axioms ColdStartV13.VisitInitialSecondFluxPhysical.actual_flux_physical

