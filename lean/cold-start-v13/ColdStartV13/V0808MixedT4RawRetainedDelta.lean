import ColdStartV13.V0808MixedT4RawDeltaSquare
import ColdStartV13.V0808MixedT4RawScalarTape
import ColdStartV13.V0808OldPositionFisher

/-! The literal qualitative delta is unchanged by the exact spare
translation. Its native retained NΔ coefficient therefore inherits
the already proved square on the same ambient law. -/
namespace ColdStartV13.V0808MixedT4RawRetainedDelta
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped MeasureTheory Gradient
open ColdStartV13.VisitArrayConditioning (Space lift lift_apply)
open ColdStartV13.VisitSparePhysical (basis basis_adjoint)
open ColdStartV13.VisitReducedInitialRow (paddedRows)
open ColdStartV13.VisitNativeTraceRead (atom peek peek_atom)
open ColdStartV13.VisitLiteralTimeVelocity (fitted)
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.HeatEquation (density gaussian_density_contDiff_pos)
open ColdStartV13.HeatNoiseScore (logDensityScore)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideHaar (face face_meas restore leftInv rootLift)
open ColdStartV13.V0808MixedHeldCanonicalToFace (heatRef)
open ColdStartV13.V0808MixedT4RawDeltaSquare (fitRead refRead delta)
open ColdStartV13.V0808MixedT4RawScalarTape (Ret High originalHigh transfer_face)
open private root_argument from ColdStartV13.V0808MixedT4RawUpperFourth
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Op" => X→L[ℝ]X

theorem reference_point (D : Inputs d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (y : D.Ambient) :
    refRead D t y= -logDensityScore D.reference (1-t^2) (y.1+t • D.rootMap.adjoint y.2) := by
  let r := 1-t^2
  let P := D.reference
  let : IsProbabilityMeasure P := D.reference_probability
  let a := (face D.spare y).1
  let x := (face D.spare y).2.1
  let c := t • D.rootMap.adjoint a
  let F := fun z : X=>Real.log (density P r z)
  have hr : 0<r := by
    unfold r
    nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  obtain ⟨hD,hPos⟩ := gaussian_density_contDiff_pos P hr
  have hF : ContDiff ℝ 1 F := (hD.of_le (by norm_num)).log (fun z=>(hPos z).ne')
  have hDer : fderiv ℝ (fun z=> -F (z+c)) x= -(fderiv ℝ F (x+c)) := by
    let T : X→X := fun u=>u+c
    have hTr : HasFDerivAt T (ContinuousLinearMap.id ℝ X) x :=
      (hasFDerivAt_id x).add_const c
    have hComp := (((hF.differentiable (by norm_num) (T x)).hasFDerivAt.comp x hTr).neg).fderiv
    change fderiv ℝ (fun u=> -F (T u)) x =
      -((fderiv ℝ F (T x)).comp (ContinuousLinearMap.id ℝ X)) at hComp
    rw [ContinuousLinearMap.comp_id] at hComp
    exact hComp
  have hArg : x+c=y.1+t • D.rootMap.adjoint y.2 := root_argument D t y
  change (toDual ℝ X).symm (fderiv ℝ (fun z=> -F (z+c)) x)=
    -(toDual ℝ X).symm (fderiv ℝ F (y.1+t • D.rootMap.adjoint y.2))
  rw [hDer,hArg,map_neg]

theorem delta_literal (D : Inputs d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (E : D.Ambient≃D.Ambient) (y : D.Ambient) :
    delta D E t y = -(fitRead D E t y) -
      gradient (FisherHeatPointwise.logDensity (V0808OldPositionFisher.prior D.C) (1-t^2))
        (y.1+t • D.rootMap.adjoint y.2) := by
  calc
    _ = -(fitRead D E t y)+(-logDensityScore D.reference (1-t^2)
        (y.1+t • D.rootMap.adjoint y.2)) :=
      congrArg (fun z=> -(fitRead D E t y)+z) (reference_point D ht y)
    _ = _ := (sub_eq_add_neg _ _).symm

theorem spare_invariant (D : Inputs d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (y : D.Ambient) (o : X) :
    delta D E t (y+atom D.spare o)=delta D E t y := by
  let i := D.root
  let j := D.spare
  have hn : 0<D.count := by simp [Inputs.count,paddedRows]
  have hij : i≠j := fun h=>Nat.ne_of_lt hn (congrArg Fin.val h)
  obtain ⟨_,hT⟩ := V0808InitialPhysicalSpareFixed.actual i j hij
    (fun x z=>VisitRootMomentumInverse.initialMomentumAt D.C.frame D.C.p1 ((2*t,x),z)) E he
  have hInv : E.symm (y+atom j o)=E.symm y+atom j o := by
    apply E.injective
    rw [Equiv.apply_symm_apply,hT,Equiv.apply_symm_apply]
  have hRoot : D.rootMap.adjoint (atom j o).2=0 := by
    ext k
    change (lift (basis i)).adjoint (lift (basis j) o) k=0
    rw [basis_adjoint,lift_apply]
    simp [basis,hij]
  have hRoot' (z : D.Ambient) : D.rootMap.adjoint (z+atom j o).2=D.rootMap.adjoint z.2 := by
    change D.rootMap.adjoint (z.2+(atom j o).2)=_
    rw [map_add,hRoot,add_zero]
  have hPos (z : D.Ambient) : (z+atom j o).1=z.1 := add_zero _
  have hFit : fitRead D E t (y+atom j o)=fitRead D E t y := by
    change fitted D.C.frame D.C.p1 t (E.symm (y+atom j o)).1
      (D.rootMap.adjoint (E.symm (y+atom j o)).2)=
        fitted D.C.frame D.C.p1 t (E.symm y).1 (D.rootMap.adjoint (E.symm y).2)
    rw [hInv,hPos,hRoot']
  have hRef : refRead D t (y+atom j o)=refRead D t y := by
    rw [reference_point D ht,reference_point D ht,hPos,hRoot']
  unfold delta
  rw [hFit,hRef]

def coeff (D : Inputs d) (E : D.Ambient≃D.Ambient) (t : ℝ) (N : Ret D→Op) (r : Ret D) : X :=
  N r (delta D E t (r.1,r.2))

theorem coeff_read (D : Inputs d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (y : D.Ambient) (N : Ret D→Op) :
    let r : Ret D := ((face D.spare y).2.1,(face D.spare y).1)
    coeff D E t N r=N r (delta D E t y) := by
  intro r
  let o := (face D.spare y).2.2
  have hRest : restore D.spare (r.2,(r.1,o))=y := leftInv D.spare y
  have hAtom : ((r.1,r.2):D.Ambient)+atom D.spare o=y := by
    rw [←hRest]
    apply Prod.ext
    · exact add_zero _
    · rfl
  have hΔ : delta D E t y=delta D E t (r.1,r.2) := by
    rw [←hAtom,spare_invariant D ht E he]
  unfold coeff
  rw [hΔ]

theorem coefficient_sq (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hv : 10≤v)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (rv : D.Factor E v)
    (N : Ret D→Op) (hNc : Continuous N) (hN : ∀ r,‖N r‖≤1) :
    Continuous (coeff D E t N) ∧
      Integrable (fun z : High D=>‖coeff D E t N z.1‖^2) (originalHigh D rv) := by
  have hD := V0808MixedT4RawDeltaSquare.actual D hξ hpaths ht hv E he rv
  have hC : Continuous (coeff D E t N) := hNc.clm_apply hD.1
  let F := fun z : D.Erased×(X×X)=>‖coeff D E t N (z.2.1,z.1)‖^2
  have hF : Measurable F :=
    (hC.measurable.comp (measurable_snd.fst.prodMk measurable_fst)).norm.pow_const 2
  have hI : Integrable (F ∘ face D.spare) (D.fullLaw E v) := by
    refine hD.2.mono' (hF.comp (face_meas D.spare)).aestronglyMeasurable ?_
    filter_upwards with y
    let r : Ret D := ((face D.spare y).2.1,(face D.spare y).1)
    change ‖‖coeff D E t N r‖^2‖≤‖delta D E t y‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _),coeff_read D ht E he y N]
    have h := ((N r).le_opNorm (delta D E t y)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hN r))
    exact pow_le_pow_left₀ (norm_nonneg _) h _
  exact ⟨hC,transfer_face D rv F hF hI⟩

end
end ColdStartV13.V0808MixedT4RawRetainedDelta
#assert_standard_axioms ColdStartV13.V0808MixedT4RawRetainedDelta.delta_literal
#assert_standard_axioms ColdStartV13.V0808MixedT4RawRetainedDelta.coefficient_sq
