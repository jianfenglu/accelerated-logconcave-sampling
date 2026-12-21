import ColdStartV13.ClockScheduledDataCore
import ColdStartV13.FisherHeatPointwise
import ColdStartV13.GibbsCurvature
import ColdStartV13.HeatFlowVelocity
import ColdStartV13.SmoothGibbsCurvature
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialNativeInverseCore
import ColdStartV13.VisitChartDivergence
import ColdStartV13.VisitFreshPhysicalSplit
import ColdStartV13.VisitFreshThirdCalculus
import ColdStartV13.VisitInitialPhysicalCotangent
import ColdStartV13.VisitStackActualRootPrice
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Native V08.08 physical prerequisites: one exact af root inverse,
its norm-tested fixed-observed path, its original continuous-time
multiplier and the original translated heat potential. The subtheorem
bodies are unchanged exact leaves, with no alternate chart or added premise. -/


/-! Exact original initial translated Gibbs potential and Hessian, with
only the pressure geometry's literal prior (no pressure theorem imports). -/
namespace ColdStartV13.V0808InitialNativePrior
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.GibbsCurvature
noncomputable section
variable {d : ℕ}

def prior (C : Data d) : Measure (Space d) := gibbs (scaledPotential C.U C.a)

instance prior_probability (C : Data d) : IsProbabilityMeasure (prior C) :=
  gibbs_probability (scaled_integrable C.pars.1 (gibbs_integrable_of_mode
    (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode))

end
end ColdStartV13.V0808InitialNativePrior


/-! Continuous initial-time Hessian from the very heat reference of
the reduced time pair-column, with exact PSD and a upper bounds.
The auxiliary radius is sqrt(1-t²), not a sampled length. -/
namespace ColdStartV13.V0808InitialNativeHessian
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.V0808InitialNativePrior (prior)
open ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.HeatFlowVelocity ColdStartV13.FisherHeatPointwise
open ColdStartV13.GaussianConvolution

noncomputable section
variable {d : ℕ}
local notation "X" => Space d

private theorem gradient_clm (F:X→ℝ) (hF:ContDiff ℝ 2 F) (x:X):
    let H:=fderiv ℝ (gradient F) x
    H.IsSymmetric ∧ ∀u v,inner ℝ (H u) v=fderiv ℝ (fderiv ℝ F) x u v:=by
  intro H
  let R:StrongDual ℝ X→L[ℝ]X := (toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hH:H=R.comp (fderiv ℝ (fderiv ℝ F) x):=
    (R.hasFDerivAt.comp x ((hF.fderiv_right (m:=1) (by norm_num)).differentiable_one x).hasFDerivAt).fderiv
  have hA(u v:X):inner ℝ (H u) v=fderiv ℝ (fderiv ℝ F) x u v:=by
    rw [hH,ContinuousLinearMap.comp_apply]
    exact toDual_symm_apply
  refine ⟨?_,hA⟩
  intro u v
  change inner ℝ (H u) v=inner ℝ u (H v)
  calc
    inner ℝ (H u) v = fderiv ℝ (fderiv ℝ F) x u v := hA u v
    _ = fderiv ℝ (fderiv ℝ F) x v u := hF.contDiffAt.isSymmSndFDerivAt (by norm_num) u v
    _ = inner ℝ u (H v) := (hA v u).symm.trans (real_inner_comm _ _)

def hess (P : Measure X) (r : ℝ) (x u v : X) :=
  -fderiv ℝ (fderiv ℝ (logDensity P r)) x u v

def matrix (C : Data d) (t : ℝ) (x : X) : X→L[ℝ]X :=
  fderiv ℝ (gradient (heatPotential (prior C) (1-t^2))) x

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (x : X) :
    let H := matrix C t x
    H.IsSymmetric ∧
      (∀u v,inner ℝ u (H v)=hess (prior C) (1-t^2) x u v) ∧
      (∀v,0 ≤ inner ℝ v (H v) ∧ inner ℝ v (H v) ≤ C.a*‖v‖^2) := by
  intro H
  let δ := 1-t^2
  let r := Real.sqrt δ
  have hδ : 0<δ := by
    dsimp only [δ]
    nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hr : 0<r := Real.sqrt_pos.2 hδ
  have hr₁ : r≤1 := Real.sqrt_le_one.2 (sub_le_self _ (sq_nonneg t))
  let V := heatPotential (prior C) δ
  have hv : V=smoothedPotential (prior C) r := heatPotential_eq_smoothed _ hδ
  have hc : ContDiff ℝ 2 V := by
    rw [hv]
    exact smoothedPotential_contDiff (prior C) hr
  have hG := gradient_clm V hc x
  change H.IsSymmetric ∧ _ at hG
  refine ⟨hG.1,?_,?_⟩
  · intro u v
    have hEq : inner ℝ u (H v)=fderiv ℝ (fderiv ℝ V) x u v :=
      ((hG.1 u v).symm).trans (hG.2 u v)
    refine hEq.trans ?_
    have hD : fderiv ℝ V=-(fderiv ℝ (logDensity (prior C) δ)) := by
      funext y
      change fderiv ℝ (-(logDensity (prior C) δ)) y=_
      exact fderiv_neg
    change fderiv ℝ (fderiv ℝ V) x u v= -fderiv ℝ (fderiv ℝ (logDensity (prior C) δ)) x u v
    simp only [hD,fderiv_neg,neg_apply]
  · intro v
    have hp := (v13_normalized_posterior_curvature C.hk C.pars.1 hr hr₁ C.hsc
      (C.hU.differentiable one_ne_zero) C.hlip C.x₀ C.hmode).2.1 x v
    have hk' : 0<C.κ := by linarith [C.hk]
    have hP : inner ℝ v (H v)=
        fderiv ℝ (fderiv ℝ (smoothedPotential (prior C) r)) x v v := by
      rw [←hv,real_inner_comm]
      exact hG.2 v v
    rw [hP]
    have hnon : 0≤C.a/(C.κ+C.a)*‖v‖^2 :=
      mul_nonneg (div_nonneg C.pars.1.le (add_nonneg hk'.le C.pars.1.le)) (sq_nonneg _)
    exact ⟨hnon.trans hp.1,hp.2⟩

end
end ColdStartV13.V0808InitialNativeHessian

/-! The exact fixed-old-array heat potential and transported Hessian.
Here w is the original retained active root; the only position shift is
the written t*w and the heat variance is 1-t². -/
namespace ColdStartV13.V0808InitialNativeSideHeat
open Set MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.V0808InitialNativePrior (prior prior_probability)
open ColdStartV13.HeatFlowVelocity (heatPotential)
open ColdStartV13.FisherHeatPointwise (logDensity_contDiff logDensity)
open ColdStartV13.HeatEquation (density density_integrable_volume gaussian_density_contDiff_pos)
open ColdStartV13.VisitFreshThirdCalculus (second_chain)
open ColdStartV13.V0808InitialNativeHessian (hess)

noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def potential (C : Data d) (t : ℝ) (w x : X) :=
  heatPotential (prior C) (1-t^2) (x+t • w)

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (w : X) :
    ContDiff ℝ 2 (potential C t w) ∧
    ∀ x u v,fderiv ℝ (fderiv ℝ (potential C t w)) x u v =
      hess (prior C) (1-t^2) (x+t • w) u v := by
  let V := heatPotential (prior C) (1-t^2)
  let E := fun x : X=>x+t • w
  let : IsProbabilityMeasure (prior C) := prior_probability C
  have hp : 0<1-t^2 := by nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hV : ContDiff ℝ 2 V := (logDensity_contDiff (prior C) hp 2).neg
  have hE : ContDiff ℝ 2 E := contDiff_id.add contDiff_const
  refine ⟨hV.comp hE,?_⟩
  intro x u v
  have hE' : fderiv ℝ E=fun _=>ContinuousLinearMap.id ℝ X := by
    funext y
    exact ((hasFDerivAt_id y).add_const (t • w)).fderiv
  have hf : fderiv ℝ V=-(fderiv ℝ (logDensity (prior C) (1-t^2))) := by
    funext y
    exact fderiv_neg
  change fderiv ℝ (fderiv ℝ (V ∘ E)) x u v=_
  rw [second_chain hV hE,hE', (hasFDerivAt_const (ContinuousLinearMap.id ℝ X) x).fderiv]
  simp only [id_apply,zero_apply,map_zero,add_zero,hf,fderiv_neg,neg_apply,hess,E]

theorem matrix (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (w x u v : X) :
    fderiv ℝ (fderiv ℝ (potential C t w)) x u v=
      inner ℝ u (V0808InitialNativeHessian.matrix C t (x+t • w) v) :=
  ((actual C ht w).2 x u v).trans
    ((V0808InitialNativeHessian.actual C ht (x+t • w)).2.1 u v).symm

theorem curvature (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (w x v : X) :
    0≤fderiv ℝ (fderiv ℝ (potential C t w)) x v v ∧
      fderiv ℝ (fderiv ℝ (potential C t w)) x v v≤C.a*‖v‖^2 := by
  rw [matrix C ht w x v v]
  exact (V0808InitialNativeHessian.actual C ht (x+t • w)).2.2 v

theorem reference (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (w : X) :
    Integrable (fun x=>Real.exp (-potential C t w x)) volume := by
  let : IsProbabilityMeasure (prior C) := prior_probability C
  have hp : 0<1-t^2 := by nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hi := (measurePreserving_add_right (volume : Measure X) (t • w)).integrable_comp_of_integrable
    (density_integrable_volume (prior C) hp)
  have he (x : X) : Real.exp (-potential C t w x)=density (prior C) (1-t^2) (x+t • w) := by
    change Real.exp (-(-Real.log (density (prior C) (1-t^2) (x+t • w))))=_
    rw [neg_neg,Real.exp_log ((gaussian_density_contDiff_pos (prior C) hp).2 _)]
  rw [show (fun x : X=>Real.exp (-potential C t w x))=
    density (prior C) (1-t^2) ∘ (fun x : X=>x+t • w) from funext he]
  exact hi

end
end ColdStartV13.V0808InitialNativeSideHeat

#assert_standard_axioms ColdStartV13.V0808InitialNativeHessian.actual
#assert_standard_axioms ColdStartV13.V0808InitialNativeSideHeat.actual
#assert_standard_axioms ColdStartV13.V0808InitialNativeSideHeat.curvature

/-! The exact inverse path at a held observed root: no other history
coordinate is moved. This is the path differentiating the root-only
tested inverse matrix in the native initial mixed term. -/
namespace ColdStartV13.V0808InitialNativeInversePath
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.V0808InitialNativeInverseCore (jac lift_right liftMap liftMap_apply norm_liftMap)
open ColdStartV13.VisitChartDivergence (pointwise_inverse)
open ColdStartV13.VisitFreshPhysicalSplit (twoBlock twoBlock_norm)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X
local notation "W" => ColdStartV13.GaussianSobolev.V (Bool×Fin d)

/-- On the vertical physical block, the very lifted derivative used
by the retained array adjoint equals the native inverse root row. -/
theorem lift_vertical (D : X→X≃X)
    (hD : Differentiable ℝ (fun y : X×X=>D y.1 y.2))
    (hi : Differentiable ℝ (fun y : X×X=>(D y.1).symm y.2)) (x z v : X) :
    liftMap (fun y : X×X=>D y.1 y.2) (x,z) (0,v)=
      (0,fderiv ℝ (D x).symm (D x z) v) := by
  let ψ := fun y : X×X=>D y.1 y.2
  have hD' : Differentiable ℝ (D x) :=
    hD.comp ((contDiff_const.prodMk contDiff_id : ContDiff ℝ 1 (fun a : X=>(x,a))).differentiable_one)
  have hi' : Differentiable ℝ (D x).symm :=
    hi.comp ((contDiff_const.prodMk contDiff_id : ContDiff ℝ 1 (fun a : X=>(x,a))).differentiable_one)
  have hJac : jac ψ (x,z)=fderiv ℝ (D x) z := by
    have h := ((hD (x,z)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right (𝕜:=ℝ) x z)).fderiv
    exact h.symm
  have hInv := VisitChartDivergence.pointwise_inverse (D x) hD' hi' z
  let J := fderiv ℝ (D x) z
  let I := fderiv ℝ (D x).symm (D x z)
  let G : (X→L[ℝ]X)ˣ := ⟨J,I,hInv.1,hInv.2⟩
  have hR : Ring.inverse (jac ψ (x,z))=I := by
    rw [hJac]
    exact Ring.inverse_unit G
  rw [liftMap_apply]
  change (0,Ring.inverse (jac ψ (x,z)) (v-(fderiv ℝ ψ (x,z)) (0,0)))=
    (0,I v)
  rw [hR,show ((0,0):X×X)=0 from rfl,map_zero,sub_zero]

def pair (D : X→X≃X) : S≃S where
  toFun y := (y.1,D y.1 y.2)
  invFun y := (y.1,(D y.1).symm y.2)
  left_inv y := Prod.ext rfl ((D y.1).symm_apply_apply y.2)
  right_inv y := Prod.ext rfl ((D y.1).apply_symm_apply y.2)

theorem inverse (D : X→X≃X)
    (hS : Differentiable ℝ (fun y : S=>D y.1 y.2))
    (hI : Differentiable ℝ (fun y : S=>(D y.1).symm y.2))
    (x z : X) (hJ : (jac (fun y : S=>D y.1 y.2) (x,z)).det≠0) :
    fderiv ℝ (pair D).symm (x,D x z)=liftMap (fun y : S=>D y.1 y.2) (x,z) := by
  let E := pair D
  let ψ : S→X := fun y=>D y.1 y.2
  let p : S := (x,z)
  have hE : Differentiable ℝ E := differentiable_fst.prodMk hS
  have hiE : Differentiable ℝ E.symm := differentiable_fst.prodMk hI
  have hD : fderiv ℝ E p=(fst ℝ X X).prod (fderiv ℝ ψ p) :=
    ((fst ℝ X X).hasFDerivAt.prodMk (hS p).hasFDerivAt).fderiv
  apply ContinuousLinearMap.ext
  intro v
  have hv : fderiv ℝ E p (liftMap ψ p v)=v := by
    rw [hD]
    refine Prod.ext rfl ?_
    change fderiv ℝ ψ p (liftMap ψ p v)=v.2
    rw [liftMap_apply]
    exact lift_right ψ p v hJ
  have he := DFunLike.congr_fun (pointwise_inverse E hE hiE p).2 (liftMap ψ p v)
  change fderiv ℝ E.symm (E p) (fderiv ℝ E p (liftMap ψ p v))=liftMap ψ p v at he
  rwa [hv] at he

theorem weighted_path (D : X→X≃X)
    (hS : Differentiable ℝ (fun y : S=>D y.1 y.2))
    (hI : Differentiable ℝ (fun y : S=>(D y.1).symm y.2))
    (hChart : ∀z : S,0<(jac (fun y : S=>D y.1 y.2) z).det ∧
      ‖Ring.inverse (jac (fun y : S=>D y.1 y.2) z)‖≤2 ∧ ‖fderiv ℝ (fun y : S=>D y.1 y.2) z‖≤3)
    (x w : X) :
    let β : X→W := fun y=>twoBlock (y,(D y).symm w)
    DifferentiableAt ℝ β x ∧ ‖fderiv ℝ β x‖≤16 := by
  intro β
  let E := pair D
  let p : S := (x,(D x).symm w)
  have hI' : Differentiable ℝ E.symm := differentiable_fst.prodMk hI
  have hJ := hChart p
  have h := inverse D hS hI x ((D x).symm w) hJ.1.ne'
  rw [Equiv.apply_symm_apply] at h
  have hN : ‖fderiv ℝ E.symm (x,w)‖≤8 :=
    h.symm ▸ norm_liftMap (fun y : S=>D y.1 y.2) p hJ.2.2 hJ.2.1
  let ins : X→S := fun y=>(y,w)
  have hins : HasFDerivAt ins (inl ℝ X X) x := hasFDerivAt_prodMk_left (𝕜:=ℝ) x w
  have hF : HasFDerivAt β (twoBlock.comp ((fderiv ℝ E.symm (x,w)).comp (inl ℝ X X))) x :=
    twoBlock.hasFDerivAt.comp x ((hI' (x,w)).hasFDerivAt.comp x hins)
  refine ⟨hF.differentiableAt,?_⟩
  rw [hF.fderiv]
  refine (opNorm_comp_le _ _).trans ?_
  have hC : ‖(fderiv ℝ E.symm (x,w)).comp (inl ℝ X X)‖≤8 :=
    (opNorm_comp_le _ _).trans ((mul_le_mul hN (norm_inl_le_one ℝ X X) (norm_nonneg _) (by norm_num)).trans_eq (mul_one _))
  exact (mul_le_mul twoBlock_norm hC (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

#print axioms inverse
#print axioms weighted_path
end
end ColdStartV13.V0808InitialNativeInversePath

#assert_standard_axioms ColdStartV13.V0808InitialNativeInversePath.lift_vertical
#assert_standard_axioms ColdStartV13.V0808InitialNativeInversePath.weighted_path

/-! Native initial mixed multiplier at a fixed retained root coordinate.
It is the vertical derivative of the actual inverse momentum chart, with
the manuscript's length factor. Smoothness and the bounded multiplier
are derived from the real collocation chart, not imposed in Regular. -/
namespace ColdStartV13.V0808InitialNativeMultiplier
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.VisitInitialPhysicalCotangent (initial_is_b)
open ColdStartV13.V0808InitialNativeInversePath (lift_vertical)
open ColdStartV13.V0808InitialNativeInverseCore (liftMap norm_liftMap)
open ColdStartV13.V0808InitialNativeInverseCore (initial_control)
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.ScheduledComparisonLaw
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X
local notation "Op" => X→L[ℝ]X

def multiplier (D : X→X≃X) (s : ℝ) (w : X) (x : X) : Op :=
  s • (fderiv ℝ (fun y : S=>(D y.1).symm y.2) (x,w)).comp (inr ℝ X X)

theorem linear_read (D : X→X≃X) (hI : ContDiff ℝ 3 (fun y : S=>(D y.1).symm y.2))
    (s : ℝ) (x w v : X) :
    multiplier D s w x v=s • fderiv ℝ (D x).symm w v := by
  let G : S→X := fun y=>(D y.1).symm y.2
  have hG : DifferentiableAt ℝ G (x,w) := hI.differentiable (by norm_num) _
  have h := (hG.hasFDerivAt.comp w (hasFDerivAt_prodMk_right (𝕜:=ℝ) x w)).fderiv
  change fderiv ℝ (D x).symm w=(fderiv ℝ G (x,w)).comp (inr ℝ X X) at h
  exact congrArg (fun K : Op=>s • K v) h.symm

theorem smooth (D : X→X≃X) (s : ℝ) (w : X)
    (hI : ContDiff ℝ 3 (fun y : S=>(D y.1).symm y.2)) :
    ContDiff ℝ 2 (multiplier D s w) := by
  let G : S→X := fun y=>(D y.1).symm y.2
  let Q : (S→L[ℝ]X)→L[ℝ]Op := s • (compL ℝ X S X).flip (inr ℝ X X)
  let A : X→S := fun x=>(x,w)
  have hA : ContDiff ℝ 2 A := contDiff_id.prodMk contDiff_const
  have hG : ContDiff ℝ 2 (fderiv ℝ G) := hI.fderiv_right (m:=2) (by norm_num)
  exact Q.contDiff.comp (hG.comp hA)

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) :
    ∃ D : X→X≃X, (∀x z,D x z=B C.frame t x z) ∧
      ContDiff ℝ 3 (fun y : S=>D y.1 y.2) ∧
      ContDiff ℝ 3 (fun y : S=>(D y.1).symm y.2) ∧
      ∀ s∈Icc (0:ℝ) (1/16),∀ w : X,
        ContDiff ℝ 2 (multiplier D s w) ∧
        (∀x,‖multiplier D s w x‖≤1) ∧
        ∀ x v : X,multiplier D s w x v=
          s • (liftMap (fun y : S=>D y.1 y.2) (x,(D x).symm w) (0,v)).2 := by
  have hA : 90≤C.A := by have := C.hA; omega
  have hv : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  obtain ⟨D,hD,_,hS,hI,_,_⟩ := actual_initial_momentum_diffeomorphism_three_price
    (depth:=0) hA C.k16 (show C.k=2^C.s from rfl) C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode (2*t) hv
  have hB (x z : X) : D x z=B C.frame t x z :=
    (hD x z).trans (initial_is_b C.frame C.p1 t x z)
  let θ (x : X) : X≃ᵐX :=
    ⟨D x,((hS.continuous.comp (continuous_const.prodMk continuous_id)).measurable),
      ((hI.continuous.comp (continuous_const.prodMk continuous_id)).measurable)⟩
  obtain ⟨_,hChart⟩ := initial_control hA C.k16 (show C.k=2^C.s from rfl) C.cut C.hk C.hsc C.hU
    C.hlip C.x₀ C.hmode (2*t) hv θ hD
  refine ⟨D,hB,hS,hI,?_⟩
  intro s hs w
  let ψ : S→X := fun y=>D y.1 y.2
  have hRead (x v : X) : multiplier D s w x v=
      s • (liftMap ψ (x,(D x).symm w) (0,v)).2 := by
    have h := lift_vertical D (hS.differentiable (by norm_num)) (hI.differentiable (by norm_num))
      x ((D x).symm w) v
    rw [Equiv.apply_symm_apply] at h
    rw [linear_read D hI s x w v,h]
  have hn (x : X) : ‖multiplier D s w x‖≤1 := by
    apply opNorm_le_bound _ zero_le_one
    intro v
    have h := hChart (x,(D x).symm w)
    have hL := norm_liftMap ψ (x,(D x).symm w) h.2.2 h.2.1
    rw [hRead x v,norm_smul,Real.norm_of_nonneg hs.1]
    calc
      _ ≤ s * ‖liftMap ψ (x,(D x).symm w) (0,v)‖ :=
        mul_le_mul_of_nonneg_left (norm_snd_le _) hs.1
      _ ≤ s * (8 * ‖v‖) := by
        apply mul_le_mul_of_nonneg_left _ hs.1
        have h' := ((liftMap ψ (x,(D x).symm w)).le_opNorm (0,v)).trans
          (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
        simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg v)] using h'
      _ = (s*8) * ‖v‖ := by ring
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (by linarith only [hs.2]) (norm_nonneg v)
  exact ⟨smooth D s w hI,hn,hRead⟩

#print axioms linear_read
#print axioms smooth
#print axioms actual
end
end ColdStartV13.V0808InitialNativeMultiplier

#assert_standard_axioms ColdStartV13.V0808InitialNativeMultiplier.actual
namespace ColdStartV13.V0808InitialNativePhysicalGeometry
export ColdStartV13.V0808InitialNativeSideHeat (curvature)
export ColdStartV13.V0808InitialNativeInversePath (weighted_path)
export ColdStartV13.V0808InitialNativeMultiplier (actual)
end ColdStartV13.V0808InitialNativePhysicalGeometry

#assert_standard_axioms ColdStartV13.V0808InitialNativePhysicalGeometry.curvature
#assert_standard_axioms ColdStartV13.V0808InitialNativePhysicalGeometry.weighted_path
#assert_standard_axioms ColdStartV13.V0808InitialNativePhysicalGeometry.actual
