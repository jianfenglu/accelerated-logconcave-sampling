import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitChartContinuity
import ColdStartV13.V0808DirectPiolaCore
import ColdStartV13.V0808InitialNativePositionSplit
import ColdStartV13.V0808InitialNativePositionGauge
import ColdStartV13.ClockJacobi
import ColdStartV13.GainFieldLipschitz
import ColdStartV13.VisitCoefficientConcreteInitial
import ColdStartV13.VisitFreshPhysicalSplit
import ColdStartV13.VisitCoefficientFreshRefresh
import ColdStartV13.VisitCoefficientBlockExtraction

/-! Bundled native gauge/Piola identification, independent of FreshPullback and FreshJointScore. -/

/-! The physical held-position carry is the original Piola inverse
lift's second component. No separate inverse chart or determinant
hypothesis is introduced. -/
namespace ColdStartV13.V0808InitialNativeCarryPiola
open MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitChartContinuity (det_inverse)
open ColdStartV13.VisitChartDivergence (pointwise_inverse)
open ColdStartV13.V0808InitialNativePositionSplit (carry lag)
open ColdStartV13.V0808InitialNativePositionGauge (gauge)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

private def pair (D : X→X≃X) : (X×X)≃(X×X) where
  toFun y := (y.1,D y.1 y.2)
  invFun y := (y.1,(D y.1).symm y.2)
  left_inv y := Prod.ext rfl ((D y.1).symm_apply_apply y.2)
  right_inv y := Prod.ext rfl ((D y.1).apply_symm_apply y.2)

theorem actual (D : X→X≃X)
    (hD : Differentiable ℝ (fun y : X×X=>D y.1 y.2))
    (hI : Differentiable ℝ (fun y : X×X=>(D y.1).symm y.2))
    (x z v : X) :
    let J := (fderiv ℝ (fun y : X×X=>D y.1 y.2) (x,z)).comp (inr ℝ X X)
    let s := fderiv ℝ (fun y : X×X=>D y.1 y.2) (x,z) (v,0)
    carry D x z v=Ring.inverse J (0-s) := by
  intro J s
  let E := pair D
  let ψ := fun y : X×X=>D y.1 y.2
  let u := fun y : X×X=>(D y.1).symm y.2
  have hE : Differentiable ℝ E := differentiable_fst.prodMk hD
  have hEi : Differentiable ℝ E.symm := differentiable_fst.prodMk hI
  have hF : fderiv ℝ E (x,z)=(fst ℝ X X).prod (fderiv ℝ ψ (x,z)) :=
    ((fst ℝ X X).hasFDerivAt.prodMk (hD (x,z)).hasFDerivAt).fderiv
  have hB : fderiv ℝ E.symm (x,D x z)=(fst ℝ X X).prod (fderiv ℝ u (x,D x z)) :=
    ((fst ℝ X X).hasFDerivAt.prodMk (hI (x,D x z)).hasFDerivAt).fderiv
  have hr := DFunLike.congr_fun (pointwise_inverse E hE hEi (x,z)).1 (v,0)
  change fderiv ℝ E (x,z) (fderiv ℝ E.symm (x,D x z) (v,0))=(v,0) at hr
  rw [hF,hB] at hr
  have ha : fderiv ℝ ψ (x,z) (v,carry D x z v)=0 := congrArg Prod.snd hr
  have hsum : (v,carry D x z v)=((v,0):X×X)+(0,carry D x z v) := by
    apply Prod.ext <;> simp
  rw [hsum,map_add] at ha
  have hJa : J (carry D x z v)=0-s := by
    change s+J (carry D x z v)=0 at ha
    rw [zero_sub]
    exact eq_neg_of_add_eq_zero_right ha
  have hrow : J=fderiv ℝ (D x) z := by
    have h := ((hD (x,z)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right (𝕜:=ℝ) x z)).fderiv
    exact h.symm
  have hpair : Differentiable ℝ (fun a : X=>(x,a)) := by
    intro a
    exact (hasFDerivAt_prodMk_right (𝕜:=ℝ) x a).differentiableAt
  have hf : Differentiable ℝ (D x) := hD.comp hpair
  have hi : Differentiable ℝ (D x).symm := hI.comp hpair
  have hn : J.det≠0 := by rw [hrow]; exact (det_inverse hf hi z).1
  let L := (J.toLinearMap.equivOfDetNeZero hn).toContinuousLinearEquiv
  let e : (X→L[ℝ]X)ˣ := ⟨L,L.symm,by
      apply ContinuousLinearMap.ext
      intro a
      exact L.apply_symm_apply a,by
      apply ContinuousLinearMap.ext
      intro a
      exact L.symm_apply_apply a⟩
  have he : (↑e : X→L[ℝ]X)=J := rfl
  have hL : Ring.inverse J=(L.symm : X→L[ℝ]X) := by rw [←he,Ring.inverse_unit]; rfl
  rw [hL,←hJa]
  exact (L.symm_apply_apply _).symm

end
end ColdStartV13.V0808InitialNativeCarryPiola

#assert_standard_axioms ColdStartV13.V0808InitialNativeCarryPiola.actual
#print axioms ColdStartV13.V0808InitialNativeCarryPiola.actual

/-! Direct differentiation of the already verified original gauge in the
physical held direction. The derivative of the new root is literally zero;
thus no pullback probability or auxiliary fresh observation is introduced. -/
namespace ColdStartV13.V0808InitialGaugeHeldDirection
open Set MeasureTheory ProbabilityTheory Real InnerProductSpace ContinuousLinearMap
open scoped Gradient RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.V0808InitialNativePositionGauge (gauge)
open ColdStartV13.V0808DirectPiolaCore (lift jac jac_eq_fibre lift_right divergence_lift)
open ColdStartV13.GibbsCurvature (gibbs gibbs_probability)
open ColdStartV13.ForceMixing (meanForce meanForce_eq_gradient_smoothed)
open ColdStartV13.GaussianConvolution (smoothedPotential smoothedPotential_contDiff)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => (X×X)
local notation "Op" => (X→L[ℝ]X)

/-- The derivative in the literal fixed-output position direction, with the
root divergence on the original old Gaussian coordinate. -/
theorem actual {W : X→ℝ} (hW : ContDiff ℝ 1 W)
    {K : NNReal} (hK : LipschitzWith K (gradient W))
    (hZ : Integrable (fun y=>Real.exp (-W y)) (volume : Measure X))
    (ψ : S→X) (hψ : ContDiff ℝ 2 ψ) (hPos : ∀ y,0<(jac ψ y).det)
    {t : ℝ} (ht : 0<1-t^2) (x z v : X) :
    let P := gibbs W
    let b := Real.sqrt (1-t^2)
    let w := fun a=>(lift ψ (x,a) (v,0)).2
    fderiv ℝ (gauge P ψ t) (x,z) (v,w z) =
      inner ℝ (meanForce P W b (x+t • ψ (x,z))-meanForce P W 1 x) v -
      inner ℝ z (w z) + LinearMap.trace ℝ X (fderiv ℝ w z).toLinearMap := by
  intro P b w
  let : IsProbabilityMeasure P := gibbs_probability hZ
  let S₀ : S := (x,z)
  let v₀ : S := (v,0)
  let a : S := (v,w z)
  let J := jac ψ
  let dψ := fderiv ℝ ψ S₀
  let U := ((J S₀).toLinearMap.equivOfDetNeZero (hPos S₀).ne').toContinuousLinearEquiv
  let e : Opˣ := ⟨U,U.symm,
    by apply ContinuousLinearMap.ext; intro u; exact U.apply_symm_apply u,
    by apply ContinuousLinearMap.ext; intro u; exact U.symm_apply_apply u⟩
  have he : (↑e : Op)=J S₀ := rfl
  have hInv : Ring.inverse (J S₀)=(U.symm : Op) := by rw [←he,Ring.inverse_unit]; rfl
  have hψ' : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hDa : dψ a=0 := by
    have ha : a=lift ψ S₀ v₀ := Prod.ext rfl rfl
    rw [ha]
    exact lift_right ψ S₀ v₀ (hPos S₀).ne'
  have hJ : Differentiable ℝ J :=
    ((hψ.fderiv_right (m:=1) (by norm_num)).differentiable_one).clm_comp
      (differentiable_const (c:=inr ℝ X X))
  have hb : 0<b := Real.sqrt_pos.mpr ht
  let F := smoothedPotential P b
  let F₀ := smoothedPotential P 1
  let y := x+t • ψ S₀
  let lg := fun q : S=>Real.log (J q).det
  have hF := (smoothedPotential_contDiff P hb).differentiable (by norm_num)
  have hF₀ := (smoothedPotential_contDiff P zero_lt_one).differentiable (by norm_num)
  have hlg : DifferentiableAt ℝ lg S₀ := by
    change DifferentiableAt ℝ (Real.log ∘ (fun A : Op=>A.det) ∘ J) S₀
    exact (Real.differentiableAt_log (hPos S₀).ne').comp S₀
      ((ColdStartV13.ClockJacobi.det_differentiable (E:=X) (J S₀)).comp S₀ (hJ S₀))
  have hga : gauge P ψ t=fun q : S=>(1/2:ℝ)*(‖ψ q‖^2-‖q.2‖^2)+
      F (q.1+t • ψ q)-F₀ q.1-lg q := by
    funext q
    unfold V0808InitialNativePositionGauge.gauge
    simp only [←jac_eq_fibre ψ hψ' q,abs_of_pos (hPos q)]
    rfl
  have hdψ : HasFDerivAt ψ dψ S₀ := (hψ' S₀).hasFDerivAt
  have hx : HasFDerivAt (fun q : S=>q.1) (fst ℝ X X) S₀ := (fst ℝ X X).hasFDerivAt
  have hz : HasFDerivAt (fun q : S=>q.2) (snd ℝ X X) S₀ := (snd ℝ X X).hasFDerivAt
  have hc : HasFDerivAt (fun q : S=>q.1+t • ψ q) (fst ℝ X X+t • dψ) S₀ :=
    hx.add (hdψ.const_smul t)
  have hU := ((((hdψ.norm_sq.sub hz.norm_sq).const_smul (1/2:ℝ)).add
      ((hF y).hasFDerivAt.comp S₀ hc)).sub ((hF₀ x).hasFDerivAt.comp S₀ hx)).sub hlg.hasFDerivAt
  have hh := DFunLike.congr_fun hU.fderiv a
  change fderiv ℝ (fun q : S=>(1/2:ℝ)*(‖ψ q‖^2-‖q.2‖^2)+
    F (q.1+t • ψ q)-F₀ q.1-lg q) S₀ a=_ at hh
  rw [←hga] at hh
  change fderiv ℝ (gauge P ψ t) S₀ a =
    (1/2:ℝ)*((2:ℕ) • inner ℝ (ψ S₀) (dψ a)-(2:ℕ) • inner ℝ z (w z))+
      fderiv ℝ F y (v+t • dψ a)-fderiv ℝ F₀ x v-fderiv ℝ lg S₀ a at hh
  simp only [two_smul,hDa,inner_zero_right,smul_zero,add_zero,zero_sub] at hh
  have hlog := ColdStartV13.ClockJacobi.logDet_fderiv_apply (hJ S₀).hasFDerivAt U
    (show J S₀=(U : Op) from rfl) (hPos S₀) a
  change fderiv ℝ lg S₀ a=LinearMap.trace ℝ X
    (((U.symm : Op).comp (fderiv ℝ J S₀ a)).toLinearMap) at hlog
  rw [←hInv] at hlog
  have hdiv : fderiv ℝ w z=-(Ring.inverse (J S₀)).comp (fderiv ℝ J S₀ a) :=
    divergence_lift ψ hψ (fun q=>(hPos q).ne') S₀ v₀
  have htr : LinearMap.trace ℝ X (fderiv ℝ w z).toLinearMap=-(fderiv ℝ lg S₀ a) := by
    rw [hdiv,hlog]
    exact (LinearMap.trace ℝ X).map_neg _
  have hNew : fderiv ℝ F y v=inner ℝ (meanForce P W b y) v := by
    rw [meanForce_eq_gradient_smoothed hW hK hZ hb y]
    exact inner_gradient_left.symm
  have hOld : fderiv ℝ F₀ x v=inner ℝ (meanForce P W 1 x) v := by
    rw [meanForce_eq_gradient_smoothed hW hK hZ zero_lt_one x]
    exact inner_gradient_left.symm
  change fderiv ℝ (gauge P ψ t) S₀ a=inner ℝ (meanForce P W b y-meanForce P W 1 x) v-
    inner ℝ z (w z)+LinearMap.trace ℝ X (fderiv ℝ w z).toLinearMap
  rw [hh,htr,hNew,hOld,inner_sub_left]
  ring

end
end ColdStartV13.V0808InitialGaugeHeldDirection
#assert_standard_axioms ColdStartV13.V0808InitialGaugeHeldDirection.actual
#print axioms ColdStartV13.V0808InitialGaugeHeldDirection.actual

/-! Literal old-root divergence of the already verified position lag.
No fresh pullback, RN chart, observational surrogate, or extra bound. -/
namespace ColdStartV13.V0808InitialHeldFalseDivergence
open Set MeasureTheory ProbabilityTheory Real InnerProductSpace ContinuousLinearMap
open scoped Gradient RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.GibbsCurvature (gibbs scaledPotential scaled_integrable gibbs_integrable_of_mode)
open ColdStartV13.V0808DirectPiolaCore (lift jac jac_eq_fibre)
open ColdStartV13.ForceMixing (meanForce)
open ColdStartV13.V0808InitialNativePositionSplit (lag carry)
open ColdStartV13.V0808InitialNativePositionGauge (gauge)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (D : X→X≃X) (hD : ContDiff ℝ 3 (fun q : X×X=>D q.1 q.2))
    (hI : Differentiable ℝ (fun q : X×X=>(D q.1).symm q.2))
    (θ : X→X≃ᵐX) (hEq : ∀x z,D x z=θ x z)
    (hdet : ∀x z,0<(fderiv ℝ (θ x) z).det) (s : ℝ) (x z zβ v : X) :
    let W := scaledPotential C.U C.a
    let P := gibbs W
    let b := sqrt (1-t^2)
    let Q := meanForce P W b (x+t • D x z)
    let Q₀ := meanForce P W 1 x
    let w := fun a=>carry D x a v
    inner ℝ (lag P D t s (x,(z,zβ))) v =
       inner ℝ (Q-Q₀) v - inner ℝ z (w z)
       + LinearMap.trace ℝ X (fderiv ℝ w z).toLinearMap + s*inner ℝ zβ (w z) := by
  intro W P b Q Q₀ w
  let ψ := fun q : X×X=>D q.1 q.2
  have hd : Differentiable ℝ ψ := hD.differentiable (by norm_num)
  have hPos (q : X×X) : 0<(jac ψ q).det := by
    have he : (fun u=>D q.1 u)=⇑(θ q.1) := funext (hEq q.1)
    rw [jac_eq_fibre ψ hd q]
    change 0<(fderiv ℝ (fun u=>D q.1 u) q.2).det
    rw [he]
    exact hdet q.1 q.2
  have hb : 0<1-t^2 := by
    nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  let A := sqrt C.a • ContinuousLinearMap.id ℝ X
  have hW : ContDiff ℝ 1 W := C.hU.comp A.contDiff
  have hWL := ColdStartV13.GainFieldLipschitz.lipschitz_scaled_gradient
    (C.hU.differentiable one_ne_zero) C.hlip (NNReal.mk _ C.pars.1.le)
  have hZ := scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode)
  have hw : (fun a : X=>(lift ψ (x,a) (v,0)).2)=w := by
    funext a
    exact (V0808InitialNativeCarryPiola.actual D hd hI x a v).symm
  have hg := V0808InitialGaugeHeldDirection.actual hW hWL hZ ψ (hD.of_le (by norm_num)) hPos hb x z v
  let w₀ := fun a : X=>(lift ψ (x,a) (v,0)).2
  change fderiv ℝ (gauge P ψ t) (x,z) (v,w₀ z)=
    inner ℝ (Q-Q₀) v-inner ℝ z (w₀ z)+LinearMap.trace ℝ X (fderiv ℝ w₀ z).toLinearMap at hg
  rw [show w₀=w from hw] at hg
  have hz : inner ℝ (lag P D t s (x,(z,zβ))) v=
      fderiv ℝ (gauge P ψ t) (x,z) (v,w z)+s*inner ℝ zβ (w z) := by
    rw [lag,toDual_symm_apply]; rfl
  rw [hz,hg]

end
end ColdStartV13.V0808InitialHeldFalseDivergence
#assert_standard_axioms ColdStartV13.V0808InitialHeldFalseDivergence.actual
#print axioms ColdStartV13.V0808InitialHeldFalseDivergence.actual

/-! The true zero-block inverse projected onto the tape gives the carried
position direction, on the fitted root and original selected matrix. -/
namespace ColdStartV13.V0808InitialThinCarryMatrix
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitFreshPhysicalSplit
open ColdStartV13.V0808DirectPiolaCore
open ColdStartV13.V0808DirectPiolaMatrix (split tape inverse_effect)
open ColdStartV13.VisitScheduledPhysicalScore
open ColdStartV13.VisitScoreBlockCoordinates
open ColdStartV13.VisitInverseScoreBanks
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.V0808InitialNativePositionSplit (carry)
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "W" => V (Bool×Fin d)
local notation "Y" => X×X
theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (D : X→X≃X) (hd : Differentiable ℝ (fun q : Y=>D q.1 q.2))
    (hi : Differentiable ℝ (fun q : Y=>(D q.1).symm q.2)) (hB : ∀x z,D x z=B C.frame t x z)
    (x z : X) (i : Fin d) :
    tape (VisitCoefficientConcreteInitial.matrix C t) (false,i) x z=carry D x z (basisDir i) := by
  let ψ := fun y : Y=>D y.1 y.2
  have hA : 90≤C.A := by have := C.hA; omega
  let P := includeBlock true ∘ VisitInitialPhysicalMarks.read C.frame t false
  obtain ⟨e,he,hde,hdi⟩ := (scheduled_initial_physical_score hA C.k16 rfl C.cut C.hk
    C.hU C.hsc C.hlip C.x₀ C.hmode ht 0).1
  change ∀w,e w=w+P w at he
  have hP : Differentiable ℝ P := by
    have hh : P=⇑e-id := by funext w;change P w=e w-w;rw [he];abel
    rw [hh];exact (hde.differentiable (by simp)).sub differentiable_id
  have hchart (y : Y) : e (twoBlock y)=twoBlock (y.1,ψ y) := by
    rw [he]
    have hh : VisitInitialPhysicalMarks.read C.frame t false (twoBlock y)=ψ y-y.2 := by
      simp only [VisitInitialPhysicalMarks.read,twoBlock_fst,twoBlock_snd,ψ,hB,B]
    change twoBlock y+includeBlock true (VisitInitialPhysicalMarks.read C.frame t false (twoBlock y))=_
    rw [hh,map_sub]
    change includeBlock false y.1+includeBlock true y.2+(_-_) = includeBlock false y.1+includeBlock true (ψ y)
    abel
  have hj (y : Y) : (jac ψ y).det≠0 := by
    rw [jac_eq_fibre ψ hd y]
    have hι : Differentiable ℝ (fun a : X=>(y.1,a)) :=
      (contDiff_const.prodMk contDiff_id : ContDiff ℝ 1 (fun a : X=>(y.1,a))).differentiable_one
    exact (VisitChartContinuity.det_inverse (C:=D y.1) (hd.comp hι) (hi.comp hι) y.2).1
  have hraw := inverse_effect P hP e he (hde.differentiable (by simp)) (hdi.differentiable (by simp))
    ψ hd hj hchart (x,z) (basisDir (false,i))
  have hφ : (VisitCoefficientConcreteInitial.matrix C t (twoBlock (x,z))).adjoint (basisDir (false,i))=
        E₀ (fderiv ℝ P) (twoBlock (x,z)) (basisDir (false,i)) := by
    simp [VisitCoefficientConcreteInitial.matrix,physicalN,C_one,P]
  have hv : split (basisDir (false,i))=(basisDir i,0) := by
    simp [split,projectBlock_basis]
  simp only [hv] at hraw
  have hc := V0808InitialNativeCarryPiola.actual D hd hi x z (basisDir i)
  change carry D x z (basisDir i)=(lift ψ (x,z) (basisDir i,0)).2 at hc
  change projectBlock true ((VisitCoefficientConcreteInitial.matrix C t (twoBlock (x,z))).adjoint (basisDir (false,i)))=_
  rw [hφ,hraw,map_sub,twoBlock_snd,projectBlock_basis]
  simpa using hc.symm

end
end ColdStartV13.V0808InitialThinCarryMatrix
#assert_standard_axioms ColdStartV13.V0808InitialThinCarryMatrix.actual
#print axioms ColdStartV13.V0808InitialThinCarryMatrix.actual

/-! Literal false root coefficient paid by the manuscript. This is
definitionally its native gaussianScore and tape with Bool.false, without
importing post-price packages merely to name those functions. -/
namespace ColdStartV13.V0808InitialThinFalsePrice
open Set Finset MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitCoefficientFreshRefresh (port port_adj port_iso)
open ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitCoefficientBlockExtraction (initialP)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitFreshPhysicalSplit (twoBlock)
open ColdStartV13.VisitInitialLagMarkedEnergy (mark)
open ColdStartV13.VisitInitialOutputMarkedEnergy (Fout B)
open ColdStartV13.GibbsCurvature (gibbs scaledPotential)
open ColdStartV13.ForceMixing (meanForce)
open ColdStartV13.ComparisonTableBounds (scheduled_row_inputs)
open ColdStartV13.V0808InitialNativePositionSplit (lag carry)
open ColdStartV13.V0808DirectPiolaCompression (gauss tape compressed)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "W" => V (Bool×Fin d)
def paid (C : Data d) (t s : ℝ) (x z zβ : X) : X :=
  let F := VisitCoefficientConcreteInitial.matrix C t
  WithLp.toLp 2 (fun i : Fin d =>
    (mark C.frame t x z .position) i -
      gauss F (initialP C.p C.H d) (false,i) (twoBlock (x,z)) (includeBlock true z) +
      s*inner ℝ zβ (tape F (false,i) x z))

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (D : X→X≃X) (hd : ContDiff ℝ 3 (fun q : X×X=>D q.1 q.2))
    (hi : Differentiable ℝ (fun q : X×X=>(D q.1).symm q.2)) (hB : ∀x z,D x z=B C.frame t x z)
    (θ : X→X≃ᵐX) (hEq : ∀x z,D x z=θ x z)
    (hdet : ∀x z,0<(fderiv ℝ (θ x) z).det) (s : ℝ) (x z zβ : X) :
    lag (gibbs (scaledPotential C.U C.a)) D t s (x,(z,zβ))=paid C t s x z zβ := by
  let P := gibbs (scaledPotential C.U C.a)
  let W₀ := scaledPotential C.U C.a
  let F := VisitCoefficientConcreteInitial.matrix C t
  let b := sqrt (1-t^2)
  let Q := meanForce P W₀ b (x+t • D x z)
  let Q₀ := meanForce P W₀ 1 x
  have hA : 90≤C.A := by have := C.hA; omega
  have hforce (r : ℝ) : C.frame.force r=meanForce P W₀ r := by
    unfold Data.frame ScheduledComparisonLaw.posteriorFrame ColdStartV13.ComparisonTableBounds.scheduledFrame
    generalize scheduled_row_inputs hA C.k16 rfl C.cut = h₁
    rcases h₁ with ⟨_,_,_,_,_,_,_⟩
    rfl
  have hQ : Fout C.frame t x z=Q := by simp only [Fout,hforce,←hB,Q,b]
  have hQ₀ : C.frame.force 1 x=Q₀ := congrFun (hforce 1) x
  ext i
  let v := basisDir i
  let w := fun a=>carry D x a v
  have hT : tape F (false,i) x=w := funext (fun a=>
    V0808InitialThinCarryMatrix.actual C ht D (hd.differentiable (by norm_num)) hi hB x a i)
  have hga := compressed C F ((VisitCoefficientConcreteInitial.native C ht).1.of_le (by simp)) (false,i) x z
  rw [hT] at hga
  have hU := V0808InitialHeldFalseDivergence.actual C ht D hd hi θ hEq hdet s x z zβ v
  change inner ℝ (lag P D t s (x,(z,zβ))) v=inner ℝ (Q-Q₀) v-inner ℝ z (w z)+
    LinearMap.trace ℝ X (fderiv ℝ w z).toLinearMap+s*inner ℝ zβ (w z) at hU
  have hcoord (y : X) : inner ℝ y v=y i := by simp [v,basisDir,EuclideanSpace.inner_single_right]
  rw [hcoord,hcoord] at hU
  change (lag P D t s (x,(z,zβ))) i=
    (mark C.frame t x z .position) i-gauss F (initialP C.p C.H d) (false,i)
      (twoBlock (x,z)) (includeBlock true z)+s*inner ℝ zβ (tape F (false,i) x z)
  rw [hT,hga,hU]
  change _=(Fout C.frame t x z-C.frame.force 1 x) i-(_-_)+_
  rw [hQ,hQ₀]
  ring

end
end ColdStartV13.V0808InitialThinFalsePrice
#assert_standard_axioms ColdStartV13.V0808InitialThinFalsePrice.actual
#print axioms ColdStartV13.V0808InitialThinFalsePrice.actual
