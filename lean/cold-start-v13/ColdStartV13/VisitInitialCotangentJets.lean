import ColdStartV13.VisitInitialRawMarkDerivative
import ColdStartV13.VisitInitialPositionCotangent
import ColdStartV13.VisitMovingChartControls
import ColdStartV13.VisitRawLogPrice

namespace ColdStartV13.VisitInitialCotangentJets
open MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitJetPolyPrice ColdStartV13.VisitNativePairAdjoints
open ColdStartV13.VisitTranslatedPolyIntegral ColdStartV13.VisitMovingChartControls
open ColdStartV13.VisitAmbientGainPDE ColdStartV13.VisitInitialRawMarkDerivative
open ColdStartV13.VisitInitialPositionCotangent ColdStartV13.VisitActualPhaseMomentumL2
open ColdStartV13.VisitActualNativeMomentumEnergy ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitNativeAncestralDensity
open scoped ContDiff NNReal RealInnerProductSpace
noncomputable section
variable {E G I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem jet_linear (A : E→L[ℝ]G) : Jet A := by
  refine ⟨A.contDiff,grows_lip A.lipschitzWith,?_⟩
  exact bounded ‖A‖ (norm_nonneg _) (fun x=>by rw [A.fderiv])

private theorem jet_const (a : G) : Jet (fun _ : E=>a) := by
  refine ⟨contDiff_const,bounded ‖a‖ (norm_nonneg _) (fun _=>le_rfl),?_⟩
  exact bounded 0 le_rfl (fun x=>by simp)

private theorem jet_add {u v : E→G} (hu : Jet u) (hv : Jet v) : Jet (fun x=>u x+v x) := by
  refine ⟨hu.smooth.add hv.smooth,mono (poly_add hu.val hv.val) (fun x=>norm_add_le _ _),?_⟩
  apply mono (poly_add hu.grad hv.grad)
  intro x
  rw [show fderiv ℝ (fun y=>u y+v y) x=fderiv ℝ u x+fderiv ℝ v x from
    ((hu.smooth.differentiable_one x).hasFDerivAt.add (hv.smooth.differentiable_one x).hasFDerivAt).fderiv]
  exact norm_add_le _ _

private theorem jet_neg {u : E→G} (hu : Jet u) : Jet (fun x=>-u x) := by
  have h := hu.linear_after (-ContinuousLinearMap.id ℝ G)
  change Jet (fun x=>-u x) at h
  exact h

/-- Window-wide polynomial cutoff price of the precise inverse cotangent;
both uniform caps are properties of the original chart controls. -/
theorem correction_jet [FiniteDimensional ℝ E] {C : I→E≃E} {V : I→E→E}
    (hC : Controls C V) (i : I) (v : E) : Jet (correction (C i) v) := by
  obtain ⟨a,ha⟩ := hC.dI
  obtain ⟨b,hb⟩ := hC.ddI
  obtain ⟨L,hL⟩ := hC.bilip
  have hj : Jet (fderiv ℝ (C i).symm) :=
    Jet.of_bounded _ ((hC.invsm i).fderiv_right (m:=1) (by norm_num)) a b (ha i) (hb i)
  have hf := hj.comp_lip (hL i).1 ((hC.sm i).of_le (by norm_num))
  have he : Jet (held (C i) v) := hf.linear_after (ContinuousLinearMap.apply ℝ E v)
  have hEq : correction (C i) v = (fun x=>v + -held (C i) v x) :=
    funext (fun x=>(sub_eq_add_neg v (held (C i) v x)))
  rw [hEq]
  exact jet_add (jet_const v) (jet_neg he)

variable {d m : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => State d m

/-- Recover the normalized original z directly from the true raw
log-density differentiated in a nonzero input column. At the spare,
β b_j is exactly rβ. This is the original z, not a second-phase score. -/
theorem raw_mark_read (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y)
    {p : ℝ} (hp : 0<precisionGain p) (b : Fin m→ℝ) (j : Fin m) (hb : b j≠0)
    (y : S) (v : X) :
    ⟪rawZ k p b y,v⟫_ℝ =
    (precisionGain p*b j)⁻¹ *
      (fderiv ℝ (Real.log ∘ raw k b) y (0,lift (basis j) v)+
        ⟪y.2,lift (basis j) v⟫_ℝ) := by
  rw [input_spatial k hk hkP b y.1 y.2 (lift (basis j) v)]
  let u := fun z : X=>mid k (y.1,z)
  let T := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  have hK : ContDiff ℝ 2 (mid k) := (hk.log (fun z=>(hkP z).ne')).comp T.contDiff
  have hD : Differentiable ℝ u :=
    (hK.differentiable (by norm_num)).comp
      ((contDiff_const.prodMk contDiff_id : ContDiff ℝ 1 (fun z : X=>(y.1,z))).differentiable_one)
  have hE := ((hD ((lift b).adjoint y.2)).hasFDerivAt.comp y.2
    (lift b).adjoint.hasFDerivAt).fderiv
  change fderiv ℝ (fun Z=>mid k (y.1,(lift b).adjoint Z)) y.2 =
    (fderiv ℝ u ((lift b).adjoint y.2)).comp (lift b).adjoint at hE
  rw [hE,ContinuousLinearMap.comp_apply,raw_read_dir,map_smul,smul_eq_mul]
  change (toDual ℝ X (rawZ k p b y)) v =
    (precisionGain p*b j)⁻¹*(b j*fderiv ℝ u ((lift b).adjoint y.2) v -
      ⟪y.2,lift (basis j) v⟫_ℝ+⟪y.2,lift (basis j) v⟫_ℝ)
  rw [rawZ,vec,(toDual ℝ X).apply_symm_apply]
  change (precisionGain p)⁻¹ * fderiv ℝ u ((lift b).adjoint y.2) v = _
  field_simp [hp.ne',hb]
  ring

/-- Cutoff price for the true raw mark obtained from the true raw C²
log-density jet, as supplied by VisitRawLogPrice.ratio_jet on this density.
No independent moment or Hessian price is added. -/
theorem raw_mark_jet (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y)
    {p : ℝ} (hp : 0<precisionGain p) (b : Fin m→ℝ) (j : Fin m) (hb : b j≠0)
    (hf : Jet (fderiv ℝ (Real.log ∘ raw k b))) : Jet (rawZ k p b) := by
  let B := lift (d:=d) (basis j)
  let T := (inr ℝ X A).comp B
  let ℓ := (compL ℝ X S ℝ).flip T
  let J := (toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let s := (precisionGain p*b j)⁻¹
  let Q : (S→L[ℝ]ℝ)→L[ℝ]X := s • (J.comp ℓ)
  let H : S→L[ℝ]X := s • (B.adjoint.comp (snd ℝ X A))
  have h : rawZ k p b = fun y=>Q (fderiv ℝ (Real.log ∘ raw k b) y)+H y := by
    funext y
    apply (toDual ℝ X).injective
    ext v
    change ⟪rawZ k p b y,v⟫_ℝ =
      ⟪s • J ((fderiv ℝ (Real.log ∘ raw k b) y).comp T) + s • B.adjoint y.2,v⟫_ℝ
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,
      B.adjoint_inner_left]
    change _ = s*((toDual ℝ X) (J ((fderiv ℝ (Real.log ∘ raw k b) y).comp T))) v+
      s*⟪y.2,B v⟫_ℝ
    rw [show (toDual ℝ X) (J ((fderiv ℝ (Real.log ∘ raw k b) y).comp T))=
      (fderiv ℝ (Real.log ∘ raw k b) y).comp T from
      (toDual ℝ X).apply_symm_apply _,raw_mark_read k hk hkP hp b j hb]
    change s*(fderiv ℝ (Real.log ∘ raw k b) y (0,B v)+⟪y.2,B v⟫_ℝ) =
      s*fderiv ℝ (Real.log ∘ raw k b) y (0,B v)+s*⟪y.2,B v⟫_ℝ
    exact mul_add s _ _
  rw [h]
  exact jet_add (hf.linear_after Q) (jet_linear H)

#print axioms correction_jet
#print axioms raw_mark_read
#print axioms raw_mark_jet
end
end ColdStartV13.VisitInitialCotangentJets
