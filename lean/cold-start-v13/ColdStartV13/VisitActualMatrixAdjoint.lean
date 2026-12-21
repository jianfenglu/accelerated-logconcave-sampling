import ColdStartV13.VisitTiltedPositionAdjoint
import ColdStartV13.VisitActualGramWitness
import ColdStartV13.VisitMatrixAdjointFatou
import ColdStartV13.VisitGramPair
import ColdStartV13.VisitGramBootstrap
import ColdStartV13.VisitDerivativeBump

/-! Coordinate identification for the physical position-adjoint in Appendix B. -/
namespace ColdStartV13.VisitActualMatrixAdjoint

open MeasureTheory Filter Set Finset Real InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V partialD basisDir)
open ColdStartV13.GaussianGibbsIBP (gibbs)
open ColdStartV13.VisitTiltedPositionAdjoint
open ColdStartV13.VisitMatrixPositionCutoff
open ColdStartV13.VisitMatrixAdjointLimit
open ColdStartV13.VisitMatrixAdjointFatou
open ColdStartV13.VisitGramGeometry (hsSq hs_nonneg hs_adjoint)
open ColdStartV13.VisitActualGramWitness (score score_coordinates actual_compact_gram_witness)
open ColdStartV13.VisitDimensionAdjoint (RawOpBound sqJet sqNorm)
open private hsSq_continuous from ColdStartV13.VisitMatrixAdjointLimit
open private partial_contDiff from ColdStartV13.GaussianSobolev
open scoped ENNReal Topology ContDiff RealInnerProductSpace Gradient

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Mat (I : Type*) [Fintype I] := V I →L[ℝ] V I
abbrev Field (I : Type*) [Fintype I] := V I → Mat I

def std : OrthonormalBasis I ℝ (V I) := EuclideanSpace.basisFun I ℝ

theorem std_eq (i : I) : std i = basisDir i := by
  rw [std,EuclideanSpace.basisFun_apply]
  rfl

def entry (a i : I) : Mat I →L[ℝ] ℝ :=
  (innerSL ℝ (std a)).comp (ContinuousLinearMap.apply ℝ (V I) (std i))

def coord (R : Field I) : MatrixField I I := fun a i x => entry a i (R x)

theorem coord_jet (R : Field I) (x : V I) (hR : DifferentiableAt ℝ R x) (a i j : I) :
    partialD j (coord R a i) x = ⟪std a, (fderiv ℝ R x (std j)) (std i)⟫_ℝ := by
  unfold coord partialD
  rw [show (fun t => entry a i (R t)) = (entry a i) ∘ R from rfl,
    ((entry a i).hasFDerivAt.comp x hR.hasFDerivAt).fderiv,comp_apply,std_eq j]
  rfl

theorem log_score_coordinate (h : V I → ℝ) (x : V I) (hh : DifferentiableAt ℝ h x)
    (hh₀ : 0 < h x) (i : I) :
    ⟪std i,score h x⟫_ℝ = tiltScore h x i := by
  rw [score_coordinates, (hh.hasFDerivAt.log hh₀.ne').fderiv]
  simp only [smul_apply,smul_eq_mul,std_eq,tiltScore,partialD,div_eq_mul_inv,mul_comm]

theorem J_coordinate (W : V I → ℝ) (x : V I) (i : I) :
    ⟪gradient W x,std i⟫_ℝ = posGradient W x i := by
  rw [posGradient,partialD,←std_eq,inner_gradient_left]

theorem div_coord (W : V I → ℝ) (R : Field I) (x : V I) (hR : DifferentiableAt ℝ R x)
    (a : I) :
    ⟪std a,localDiv (std (I:=I)) (gradient W) R x⟫_ℝ =
      VisitAdjointAlgebra.divergence (posGradient W x) (values (coord R) x) (jets (coord R) x) a := by
  unfold localDiv VisitAdjointAlgebra.divergence values jets
  simp only [inner_sum,inner_sub_right,real_inner_smul_right,J_coordinate,coord_jet R x hR]
  rfl

theorem actual_div_sq (W : V I → ℝ) (R : Field I) (x : V I) (hR : DifferentiableAt ℝ R x) :
    (∑ a, (VisitAdjointAlgebra.divergence (posGradient W x) (values (coord R) x)
      (jets (coord R) x) a)^2) = ‖localDiv (std (I:=I)) (gradient W) R x‖^2 := by
  simp_rw [← div_coord W R x hR]
  exact (std (I:=I)).sum_sq_inner_right _

theorem actual_jet_sq (R : Field I) (x : V I) (hR : DifferentiableAt ℝ R x) :
    sqJet (jets (coord R) x) = jetCost (std (I:=I)) R x := by
  unfold sqJet jets jetCost hsSq
  simp_rw [coord_jet R x hR,←(std (I:=I)).sum_sq_inner_right]
  let f (a i j : I) := ⟪std a, (fderiv ℝ R x (std j)) (std i)⟫_ℝ^2
  change (∑ a, ∑ i, ∑ j, f a i j) = ∑ j, ∑ i, ∑ a, f a i j
  calc
    _ = ∑ i, ∑ a, ∑ j, f a i j := sum_comm
    _ = ∑ i, ∑ j, ∑ a, f a i j := sum_congr rfl fun i _ => sum_comm
    _ = _ := sum_comm

theorem actual_score_sq (h : V I → ℝ) (x : V I) (hh : DifferentiableAt ℝ h x) (hh₀ : 0 < h x) :
    sqNorm (tiltScore h x) = ‖score h x‖^2 := by
  unfold sqNorm
  simp_rw [←log_score_coordinate h x hh hh₀]
  exact (std (I:=I)).sum_sq_inner_right _

theorem actual_curv_sq (W : V I → ℝ) (H R : Field I) (x : V I)
    (hH : ∀ i j : I, ⟪(H x).adjoint (std i),(H x).adjoint (std j)⟫_ℝ =
      partialD i (partialD j W) x) :
    hessEnergy W (coord R) (coord R) x = curvatureCost (std (I:=I)) H R x := by
  unfold curvatureCost
  rw [←hs_adjoint (std (I:=I)) (std (I:=I)),adjoint_comp]
  unfold hessEnergy hsSq
  apply sum_congr rfl
  intro a _
  let y := (R x).adjoint (std a)
  change (∑ i, ∑ j, coord R a i x*(partialD i (partialD j W) x*coord R a j x)) =
    ‖(H x).adjoint y‖^2
  have hc (i : I) : ⟪std i,y⟫_ℝ = coord R a i x := by
    unfold y coord entry
    rw [adjoint_inner_right,real_inner_comm]
    rfl
  have hy : (H x).adjoint y = ∑ i, coord R a i x • (H x).adjoint (std i) := by
    conv_lhs => rw [←(std (I:=I)).sum_repr' y]
    simp only [map_sum,map_smul,hc]
  rw [←real_inner_self_eq_norm_sq,hy,sum_inner]
  apply sum_congr rfl
  intro i _
  rw [inner_sum]
  apply sum_congr rfl
  intro j _
  simp only [real_inner_smul_left,real_inner_smul_right,hH]
  ring

open ColdStartV13.VisitGramGeometry (gram gramDerivative)
open ColdStartV13.VisitActualGramField (actual_gram_jet actual_gram_contDiff actual_gram_compact_support)
open ColdStartV13.VisitAdjointAlgebra (gramJet)

omit [DecidableEq I] in
private theorem entry_inner (a i : I) (R : Mat I) :
    entry a i R = ⟪std a,R (std i)⟫_ℝ := rfl

omit [DecidableEq I] in
private theorem entry_adj_comp (a i : I) (A B : Mat I) :
    entry a i (A.adjoint.comp B) = ∑ j, entry j a A*entry j i B := by
  simp only [entry_inner,comp_apply,adjoint_inner_right]
  rw [←(std (I:=I)).sum_inner_mul_inner (A (std a)) (B (std i))]
  apply sum_congr rfl
  intro j _
  rw [real_inner_comm (A (std a)) (std j)]

omit [DecidableEq I] in
theorem actual_gram_values (R : Field I) (x : V I) :
    values (coord (fun y => gram (R y))) x = VisitAdjointAlgebra.gram (values (coord R) x) := by
  funext a i
  exact entry_adj_comp a i (R x) (R x)

theorem actual_gram_jets (R : Field I) (x : V I) (hR : DifferentiableAt ℝ R x) :
    jets (coord (fun y => gram (R y))) x =
      gramJet (values (coord R) x) (jets (coord R) x) := by
  have hg : DifferentiableAt ℝ (fun y => gram (R y)) x := by
    have h := actual_gram_contDiff (fun y : Mat I => y) (n:=1) contDiff_id
    exact (h.differentiable one_ne_zero (R x)).comp x hR
  funext k a i
  unfold jets
  rw [coord_jet _ x hg,actual_gram_jet R x _ hR]
  change entry a i (gramDerivative (R x) (fderiv ℝ R x (std k))) = _
  simp only [gramDerivative,map_add,entry_adj_comp,←sum_add_distrib]
  unfold gramJet values
  simp_rw [coord_jet R x hR,←entry_inner,coord,add_comm]

/-- Non-normalized reference tilt, as used by the Gram test. -/
def tilt (W h : V I → ℝ) : Measure (V I) :=
  (gibbs W).withDensity (fun x => ENNReal.ofReal (h x))

omit [DecidableEq I] in
theorem tilt_integral (W h : V I → ℝ) (hm : Measurable h) (hn : ∀ x, 0 ≤ h x)
    (f : V I → ℝ) : (∫ x, f x ∂tilt W h) = ∫ x, h x*f x ∂gibbs W := by
  rw [tilt,show (fun x => ENNReal.ofReal (h x)) =
    (fun x => (Real.toNNReal (h x):ℝ≥0∞)) from rfl,
    integral_withDensity_eq_integral_smul hm.real_toNNReal]
  simp only [NNReal.smul_def,Real.coe_toNNReal _ (hn _),smul_eq_mul]

omit [DecidableEq I] in
private theorem cont_grad {f : V I → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (gradient f) :=
  (toDual ℝ (V I)).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

omit [DecidableEq I] in
private theorem cont_score {h : V I → ℝ} (hh : ContDiff ℝ 2 h) (hp : ∀ x, 0 < h x) :
    Continuous (score h) :=
  cont_grad ((hh.log (fun x => (hp x).ne')).of_le (by norm_num))

omit [DecidableEq I] in
private theorem smooth_coord {R : Field I} (hR : ContDiff ℝ 2 R) (a i : I) :
    ContDiff ℝ 2 (coord R a i) := (entry a i).contDiff.comp hR

omit [DecidableEq I] in
private theorem compact_coord {R : Field I} (hR : HasCompactSupport R) (a i : I) :
    HasCompactSupport (coord R a i) := by
  apply hR.mono
  intro x hx
  apply mt (fun he : R x = 0 => ?_) hx
  simp [coord,he]

omit [DecidableEq I] in
private theorem continuous_costs (H R : Field I) (hH : Continuous H) (hR : ContDiff ℝ 2 R)
    (u : V I → V I) (hu : Continuous u) :
    Continuous (curvatureCost (std (I:=I)) H R) ∧ Continuous (jetCost (std (I:=I)) R) ∧
      Continuous (scoreCost u R) := by
  exact ⟨(hsSq_continuous (std (I:=I))).comp (hR.continuous.clm_comp hH),
    continuous_finsetSum _ fun i _ =>
      (hsSq_continuous (std (I:=I))).comp
        ((ContinuousLinearMap.apply ℝ (Mat I) (std i)).continuous.comp
          (hR.continuous_fderiv (by decide))),
    (hR.continuous.norm.pow 2).mul (hu.norm.pow 2)⟩

omit [DecidableEq I] in
private theorem compact_costs (H R : Field I) (hR : HasCompactSupport R) (u : V I → V I) :
    HasCompactSupport (curvatureCost (std (I:=I)) H R) ∧
      HasCompactSupport (jetCost (std (I:=I)) R) ∧ HasCompactSupport (scoreCost u R) := by
  have hD : HasCompactSupport (fderiv ℝ R) := hR.fderiv ℝ
  rw [hasCompactSupport_iff_eventuallyEq] at hR hD
  constructor
  · rw [hasCompactSupport_iff_eventuallyEq]
    filter_upwards [hR] with x hx
    simp [curvatureCost,show R x=0 from hx,hsSq]
  constructor
  · rw [hasCompactSupport_iff_eventuallyEq]
    filter_upwards [hD] with x hx
    simp [jetCost,show fderiv ℝ R x=0 from hx,hsSq]
  · rw [hasCompactSupport_iff_eventuallyEq]
    filter_upwards [hR] with x hx
    simp [scoreCost,show R x=0 from hx]

/-- Literal compact position adjoint on the operator field, under the
normalized reference law reweighted by h (not re-normalized). -/
theorem compact_physical_raw (W h : V I → ℝ) (H R : Field I) (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure (V I)))
    (hh : ContDiff ℝ 2 h) (hp : ∀ x, 0 < h x) (hI : Integrable h (gibbs W))
    (hH : Continuous H)
    (hRoot : ∀ (x : V I) (i j : I), ⟪(H x).adjoint (std i),(H x).adjoint (std j)⟫_ℝ =
      partialD i (partialD j W) x)
    (hR : ContDiff ℝ 2 R) (hc : HasCompactSupport R) :
    let μ := tilt W h
    let e := std (I:=I)
    let J := gradient W
    let u := tiltScore h
    let F := values (coord R)
    let D := jets (coord R)
    let C := curvatureCost e H R
    let E := jetCost e R
    let U := scoreCost (score h) R
    let A := fun x => ‖localDiv e J R x‖^2
    Integrable A μ ∧ Integrable C μ ∧ Integrable E μ ∧ Integrable U μ ∧
    Integrable (fun x => VisitAdjointAlgebra.error (posGradient W x) (u x) (F x) (D x)) μ ∧
    (∫ x, A x ∂μ) ≤ (∫ x, C x ∂μ)+(∫ x, E x ∂μ)+
      ∫ x, VisitAdjointAlgebra.error (posGradient W x) (u x) (F x) (D x) ∂μ := by
  intro μ e J u F D C E U A
  let : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hI.2
  let u' := score h
  have hRd x : DifferentiableAt ℝ R x := hR.differentiable (by decide) x
  have hhd x : DifferentiableAt ℝ h x := hh.differentiable (by decide) x
  have hJ := cont_grad (hW.of_le (by norm_num) : ContDiff ℝ 1 W)
  have hu' := cont_score hh hp
  obtain ⟨hC,hE,hU⟩ := continuous_costs H R hH hR u' hu'
  obtain ⟨hCc,hEc,hUc⟩ := compact_costs H R hc u'
  have hA : Integrable A μ := ((localDiv_continuous e J R hJ (hR.of_le (by norm_num))).norm.pow 2
    ).integrable_of_hasCompactSupport (localDiv_compact e J R hc)
  let err := fun x => VisitAdjointAlgebra.error (posGradient W x) (u x) (F x) (D x)
  have hRval (a i : I) : Continuous (fun x => F x a i) := (smooth_coord hR a i).continuous
  have hRjet (k a i : I) : Continuous (fun x => D x k a i) :=
    (partial_contDiff (k:=1) (smooth_coord hR a i) k).continuous
  have hJval (i : I) : Continuous (fun x => posGradient W x i) :=
    (partial_contDiff (k:=1) hW i).continuous
  have hUval (i : I) : Continuous (fun x => u x i) :=
    ((partial_contDiff (k:=1) hh i).continuous).div hh.continuous (fun x => (hp x).ne')
  have hErr : Integrable err μ := by
    have hDiv (a : I) : Continuous (fun x => VisitAdjointAlgebra.divergence
        (posGradient W x) (F x) (D x) a) :=
      continuous_finsetSum _ fun i _ => ((hJval i).mul (hRval a i)).sub (hRjet i a i)
    have hGram (i j : I) : Continuous (fun x => VisitAdjointAlgebra.gram (F x) i j) :=
      continuous_finsetSum _ fun a _ => (hRval a i).mul (hRval a j)
    have hGramD (k i j : I) : Continuous (fun x => VisitAdjointAlgebra.gramJet (F x) (D x) k i j) :=
      continuous_finsetSum _ fun a _ => ((hRjet k a i).mul (hRval a j)).add ((hRval a i).mul (hRjet k a j))
    have hGramDiv (a : I) : Continuous (fun x => VisitAdjointAlgebra.divergence
        (posGradient W x) (VisitAdjointAlgebra.gram (F x)) (VisitAdjointAlgebra.gramJet (F x) (D x)) a) :=
      continuous_finsetSum _ fun i _ => ((hJval i).mul (hGram a i)).sub (hGramD i a i)
    have hTrans (i : I) : Continuous (fun x => VisitAdjointAlgebra.transposeDivergence
        (F x) (VisitAdjointAlgebra.divergence (posGradient W x) (F x) (D x)) i) :=
      continuous_finsetSum _ fun a _ => (hRval a i).mul (hDiv a)
    have hErrC : Continuous err :=
      continuous_finsetSum _ fun i _ => (hUval i).mul ((continuous_const.mul (hTrans i)).sub (hGramDiv i))
    have hErrS : HasCompactSupport err := by
      have hD : HasCompactSupport (fderiv ℝ R) := hc.fderiv ℝ
      rw [hasCompactSupport_iff_eventuallyEq] at hc hD ⊢
      filter_upwards [hc,hD] with x hx hy
      have hv : F x=0 := by ext a i; simp [F,values,coord,show R x=0 from hx]
      have hj : D x=0 := by ext k a i; unfold D jets; rw [coord_jet _ _ (hRd x),show fderiv ℝ R x=0 from hy]; simp
      simp [err,hv,hj,VisitAdjointAlgebra.error,VisitAdjointAlgebra.divergence,
        VisitAdjointAlgebra.transposeDivergence,VisitAdjointAlgebra.gram,VisitAdjointAlgebra.gramJet]
    exact hErrC.integrable_of_hasCompactSupport hErrS
  refine ⟨hA,hC.integrable_of_hasCompactSupport hCc,hE.integrable_of_hasCompactSupport hEc,
    hU.integrable_of_hasCompactSupport hUc,hErr,?_⟩
  have hJetEq (x : V I) : (∑ a, ∑ i, ∑ j, (jets (coord R) x j a i)^2) =
      jetCost (std (I:=I)) R x := actual_jet_sq R x (hRd x)
  simpa only [μ,tilt_integral W h hh.continuous.measurable (fun x => (hp x).le),
    VisitAdjointAlgebra.weightedDivergenceSquare,VisitAdjointAlgebra.weightedSquaredJet,
    VisitAdjointAlgebra.weightedCurvature,VisitAdjointAlgebra.weightedError,A,C,E,err,e,J,u,F,D,
    actual_div_sq W R _ (hRd _),actual_curv_sq W H R _ (hRoot _),hJetEq] using
    compact_tilted_position_adjoint W hW hZ (coord R) (smooth_coord hR) (compact_coord hc) h hh hp

open ColdStartV13.VisitGramPair (position_gram_test)
open ColdStartV13.VisitEasyMixedTerm (sqEnergy)
open ColdStartV13.VisitDimensionAdjoint (actual_operator_bound rawScore initial_dimension_bound)

/-- Pairs in the same bootstrap class: the original analytic reference
potential is not changed on applying the Gram test. -/
structure CompactTest (W : V I → ℝ) where
  R : Field I
  h : V I → ℝ
  smoothR : ContDiff ℝ 2 R
  compactR : HasCompactSupport R
  smoothH : ContDiff ℝ 2 h
  positiveH : ∀ x, 0 < h x
  integrableH : Integrable h (gibbs W)

def adEnergy (W : V I → ℝ) (t : CompactTest W) : ℝ :=
  ∫ x, ‖localDiv (std (I:=I)) (gradient W) t.R x‖^2 ∂tilt W t.h

def testCost (H : Field I) {W : V I → ℝ} (t : CompactTest W) : ℝ :=
  (∫ x, curvatureCost (std (I:=I)) H t.R x ∂tilt W t.h)+
  (∫ x, jetCost (std (I:=I)) t.R x ∂tilt W t.h)+
  ∫ x, scoreCost (score t.h) t.R x ∂tilt W t.h

omit [DecidableEq I] in
private theorem nonneg_cost {W : V I → ℝ} (H : Field I) (t : CompactTest W) :
    0 ≤ testCost H t := by
  refine add_nonneg (add_nonneg (integral_nonneg (fun x => hs_nonneg _ _))
    (integral_nonneg fun x => sum_nonneg fun _ _ => hs_nonneg _ _)) (integral_nonneg fun x => ?_)
  unfold scoreCost
  positivity

omit [DecidableEq I] in
private theorem test_cost_integral (H : Field I) {W : V I → ℝ} (t : CompactTest W)
    (hH : Continuous H) :
    testCost H t = ∫ x, (ColdStartV13.VisitPhysicalGramBudget.fieldCost (std (I:=I)) H t.R (score t.h)) x
      ∂tilt W t.h := by
  let : IsFiniteMeasure (tilt W t.h) := isFiniteMeasure_withDensity_ofReal t.integrableH.2
  obtain ⟨hA,hB,hC⟩ := continuous_costs H t.R hH t.smoothR (score t.h)
    (cont_score t.smoothH t.positiveH)
  obtain ⟨ha,hb,hc⟩ := compact_costs H t.R t.compactR (score t.h)
  unfold testCost ColdStartV13.VisitPhysicalGramBudget.fieldCost
  change _ = ∫ x, curvatureCost (std (I:=I)) H t.R x+jetCost (std (I:=I)) t.R x+
    scoreCost (score t.h) t.R x ∂tilt W t.h
  symm
  exact (integral_add ((hA.integrable_of_hasCompactSupport ha).add (hB.integrable_of_hasCompactSupport hb))
    (hC.integrable_of_hasCompactSupport hc)).trans
      (congrArg (fun u => u+∫ x, scoreCost (score t.h) t.R x ∂tilt W t.h)
        (integral_add (hA.integrable_of_hasCompactSupport ha) (hB.integrable_of_hasCompactSupport hb)))

private theorem dimension_cost {W : V I → ℝ} (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure (V I)))
    (H : Field I) (hH : Continuous H)
    (hRoot : ∀ (x : V I) (i j : I), ⟪(H x).adjoint (std i),(H x).adjoint (std j)⟫_ℝ =
      partialD i (partialD j W) x)
    (t : CompactTest W) :
    adEnergy W t ≤ ((Fintype.card I:ℝ)+3)*testCost H t := by
  let μ := tilt W t.h
  let e := std (I:=I)
  let F := values (coord t.R)
  let D := jets (coord t.R)
  let u := tiltScore t.h
  let J := posGradient W
  let ρ := fun x => ‖t.R x‖
  let C := curvatureCost e H t.R
  have hRd x := t.smoothR.differentiable (by decide) x
  have hhd x := t.smoothH.differentiable (by decide) x
  have hAe : (fun x => ∑ a, (VisitAdjointAlgebra.divergence (J x) (F x) (D x) a)^2) =
      fun x => ‖localDiv e (gradient W) t.R x‖^2 :=
    funext fun x => actual_div_sq W t.R x (hRd x)
  have hDe : (fun x => sqJet (D x)) = jetCost e t.R :=
    funext fun x => actual_jet_sq t.R x (hRd x)
  have hUe : (fun x => VisitDimensionAdjoint.scoreCost (ρ x) (u x)) = scoreCost (score t.h) t.R := by
    funext x
    rw [VisitDimensionAdjoint.scoreCost,actual_score_sq t.h x (hhd x) (t.positiveH x)]
    rfl
  have hOp x : RawOpBound (F x) (ρ x) := actual_operator_bound e e (t.R x)
  obtain ⟨hAi,hCi,hDi,hUi,hEi,hB⟩ := compact_physical_raw W t.h H t.R hW hZ t.smoothH t.positiveH
    t.integrableH hH hRoot t.smoothR t.compactR
  have hh := initial_dimension_bound μ J u F D ρ C
    (ae_of_all _ hOp) (ae_of_all _ fun _ => hs_nonneg _ _) (by rwa [hAe])
    (by rwa [hDe]) (by rwa [hUe]) hEi (by rwa [hAe,hDe])
  rwa [hAe,hDe,hUe] at hh

omit [DecidableEq I] in
private theorem gram_transfer_cost {W : V I → ℝ} (H : Field I) (hH : Continuous H)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure (V I))) (t : CompactTest W) {η : ℝ} (hη : 0 < η) :
    ∃ r : V I → ℝ, ContDiff ℝ 2 r ∧ (∀ x, η/2 ≤ r x ∧ ‖t.R x‖ ≤ r x ∧ r x ≤ ‖t.R x‖+η) ∧
      ∃ y : CompactTest W, (y.R = fun x => gram (t.R x)) ∧ (y.h = fun x => t.h x/(r x)^2) ∧
        testCost H y ≤ 12*testCost H t := by
  obtain ⟨r,hr,hRadius,hG,hGc,hS,hSp,hSi,hBudget⟩ := actual_compact_gram_witness (gibbs W) (std (I:=I))
    H t.R t.h t.smoothR t.compactR t.smoothH t.positiveH t.integrableH hη
  let y : CompactTest W := ⟨fun x => gram (t.R x),fun x => t.h x/(r x)^2,hG,hGc,hS,hSp,hSi⟩
  refine ⟨r,hr,hRadius,y,rfl,rfl,?_⟩
  rw [test_cost_integral H y hH,test_cost_integral H t hH,
    tilt_integral W y.h y.smoothH.continuous.measurable (fun x => (y.positiveH x).le),
    tilt_integral W t.h t.smoothH.continuous.measurable (fun x => (t.positiveH x).le),←integral_const_mul]
  have hi (tt : CompactTest W) :
      Integrable (fun x => tt.h x*ColdStartV13.VisitPhysicalGramBudget.fieldCost (std (I:=I))
        H tt.R (score tt.h) x) (gibbs W) := by
    let : IsProbabilityMeasure (gibbs W) := MeasureTheory.isProbabilityMeasure_tilted hZ
    obtain ⟨h1,h2,h3⟩ := continuous_costs H tt.R hH tt.smoothR (score tt.h)
      (cont_score tt.smoothH tt.positiveH)
    obtain ⟨c1,c2,c3⟩ := compact_costs H tt.R tt.compactR (score tt.h)
    exact (tt.smoothH.continuous.mul ((h1.add h2).add h3)).integrable_of_hasCompactSupport
      (((c1.add c2).add c3).mul_left)
  apply integral_mono (hi y) ((hi t).const_mul 12)
  intro x
  simpa only [y,mul_assoc] using hBudget x

set_option maxHeartbeats 800000 in
private theorem gram_pair_test {W : V I → ℝ} (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure (V I)))
    (H : Field I) (hH : Continuous H)
    (hRoot : ∀ (x : V I) (i j : I), ⟪(H x).adjoint (std i),(H x).adjoint (std j)⟫_ℝ =
      partialD i (partialD j W) x)
    (t : CompactTest W) (η : ℝ) (hη : 0 < η) :
    ∃ y : CompactTest W, testCost H y ≤ 12*testCost H t ∧
      adEnergy W t ≤ testCost H t+2*√(testCost H t)*√(adEnergy W t)+
        (√(testCost H t)+η)*√(adEnergy W y) := by
  classical
  let μ := tilt W t.h
  let : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal t.integrableH.2
  let e := std (I:=I)
  let R := values (coord t.R)
  let D := jets (coord t.R)
  let u := tiltScore t.h
  let J := posGradient W
  let ρ := fun x => ‖t.R x‖
  let C := fun x => curvatureCost e H t.R x+jetCost e t.R x
  let A := fun x a => ⟪e a,localDiv e (gradient W) t.R x⟫_ℝ
  let B := fun x a => ⟪e a,t.R x (score t.h x)⟫_ℝ
  let S : Field I := fun x => gram (t.R x)
  let Q := fun x a => ⟪e a,localDiv e (gradient W) S x⟫_ℝ
  let c := fun x i => (tsupport t.R).indicator (fun x => u x i) x
  have hRd x := t.smoothR.differentiable (by decide) x
  have hhd x := t.smoothH.differentiable (by decide) x
  have hJ := cont_grad (hW.of_le (by norm_num) : ContDiff ℝ 1 W)
  have hu' := cont_score t.smoothH t.positiveH
  have cU (i : I) : Continuous (fun x => u x i) :=
    (partial_contDiff (k:=1) t.smoothH i).continuous.div t.smoothH.continuous
      (fun x => (t.positiveH x).ne')
  have hcm (i : I) : Measurable (fun x => c x i) := (cU i).measurable.indicator (isClosed_tsupport t.R).measurableSet
  have hcn : Integrable (fun x => sqEnergy (c x)) μ := by
    have h₁ : (fun x => sqEnergy (c x)) = (tsupport t.R).indicator (fun x => sqEnergy (u x)) := by
      funext x
      by_cases hx : x ∈ tsupport t.R <;> simp [sqEnergy,c,hx]
    rw [h₁,integrable_indicator_iff (isClosed_tsupport t.R).measurableSet]
    exact (continuous_finsetSum _ (fun i _ => (cU i).pow 2)).continuousOn.integrableOn_compact
      t.compactR.isCompact
  let Cc := ∫ x, sqEnergy (c x) ∂μ
  let ε := η/(1+√Cc)
  have hε : 0 < ε := div_pos hη (by linarith [sqrt_nonneg Cc])
  have hεc : ε*√Cc≤η := by
    unfold ε
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by linarith [sqrt_nonneg Cc])).mpr
    linarith
  obtain ⟨r,hr,hrB,y,hyR,hyh,hy⟩ := gram_transfer_cost H hH hZ t hε
  have hSc : ContDiff ℝ 2 S := actual_gram_contDiff _ t.smoothR
  have hSsupp : HasCompactSupport S := actual_gram_compact_support _ t.compactR
  have hSdiv := localDiv_continuous e (gradient W) S hJ (hSc.of_le (by norm_num))
  have hr₀ x : 0 < r x := (by positivity : 0 < ε/2).trans_le (hrB x).1
  have hEO (x : V I) : sqEnergy (Q x) = ‖localDiv e (gradient W) S x‖^2 :=
    e.sum_sq_inner_right _
  have hEAD (x : V I) : sqEnergy (A x) = ‖localDiv e (gradient W) t.R x‖^2 :=
    e.sum_sq_inner_right _
  have hA' x : A x = VisitAdjointAlgebra.divergence (J x) (R x) (D x) := by
    funext a; exact div_coord W t.R x (hRd x) a
  have hB' x : B x = rawScore (R x) (u x) := by
    funext a
    unfold B rawScore
    conv_lhs => rw [← e.sum_repr' (score t.h x)]
    simp only [map_sum,inner_sum,map_smul,real_inner_smul_right]
    apply sum_congr rfl
    intro i _
    change ⟪e i,score t.h x⟫_ℝ * entry a i (t.R x) =
      entry a i (t.R x) * u x i
    rw [log_score_coordinate t.h x (hhd x) (t.positiveH x),mul_comm]
  have hQ' x : Q x = VisitAdjointAlgebra.divergence (J x) (VisitAdjointAlgebra.gram (R x))
      (gramJet (R x) (D x)) := by
    funext a
    change ⟪e a,localDiv e (gradient W) S x⟫_ℝ = _
    rw [div_coord W S x (hSc.differentiable (by decide) x) a,actual_gram_values,actual_gram_jets t.R x (hRd x)]
  have hSupport x i : u x i*Q x i = c x i*Q x i := by
    by_cases hx : x ∈ tsupport t.R
    · simp [c,hx]
    have hv : R x = 0 := by
      have h0 : t.R x = 0 := image_eq_zero_of_notMem_tsupport hx
      funext a j; simp [R,values,coord,h0]
    have hh : Q x i = 0 := by
      rw [hQ',hv]
      simp [VisitAdjointAlgebra.divergence,VisitAdjointAlgebra.gram,gramJet]
    simp [hh]
  have hCut x : sqEnergy (c x) ≤ sqEnergy (u x) := by
    by_cases hx : x ∈ tsupport t.R
    · exact le_of_eq (by simp [c,hx])
    · simp [sqEnergy,c,hx]; positivity
  have hAcont := localDiv_continuous e (gradient W) t.R hJ (t.smoothR.of_le (by norm_num))
  have hAm (a : I) : Measurable (fun x => A x a) := (continuous_const.inner hAcont).measurable
  have hBm (a : I) : Measurable (fun x => B x a) :=
    (continuous_const.inner (t.smoothR.continuous.clm_apply hu')).measurable
  have hQm (a : I) : Measurable (fun x => Q x a) := (continuous_const.inner hSdiv).measurable
  have hQS : Integrable (fun x => (r x)⁻¹^2*sqEnergy (Q x)) μ := by
    simp_rw [hEO]
    exact (((hr.continuous.inv₀ (fun x => (hr₀ x).ne')).pow 2).mul (hSdiv.norm.pow 2)
      ).integrable_of_hasCompactSupport ((localDiv_compact e (gradient W) S hSsupp).mul_left)
  have hQE : (∫ x, (r x)⁻¹^2*sqEnergy (Q x) ∂μ) = adEnergy W y := by
    unfold adEnergy
    rw [tilt_integral W t.h t.smoothH.continuous.measurable (fun x => (t.positiveH x).le),
      tilt_integral W y.h y.smoothH.continuous.measurable (fun x => (y.positiveH x).le)]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change t.h x*((r x)⁻¹^2*sqEnergy (Q x)) = y.h x*‖localDiv e (gradient W) y.R x‖^2
    rw [hEO,hyR,hyh,inv_pow]
    change t.h x*((r x^2)⁻¹*‖localDiv e (gradient W) S x‖^2) =
      (t.h x/r x^2)*‖localDiv e (gradient W) S x‖^2
    rw [div_eq_mul_inv,mul_assoc]
  obtain ⟨hAi,hCi,hDi,hUi,hErr,hRaw⟩ := compact_physical_raw W t.h H t.R hW hZ t.smoothH
    t.positiveH t.integrableH hH hRoot t.smoothR t.compactR
  have hUs : (fun x => ρ x^2*sqEnergy (u x)) = scoreCost (score t.h) t.R := by
    funext x
    change ‖t.R x‖^2*sqNorm (u x) = _
    rw [actual_score_sq t.h x (hhd x) (t.positiveH x)]
    rfl
  have hCi' : (∫ x, C x ∂μ) = (∫ x, curvatureCost e H t.R x ∂μ)+(∫ x, jetCost e t.R x ∂μ) :=
    integral_add hCi hDi
  have hBRaw := position_gram_test μ J u R D r ρ c Q A B C ε (testCost H t) hε.le
    hA' hB' hQ' (ae_of_all _ fun x => ⟨hr₀ x,norm_nonneg _,(hrB x).2.2⟩)
    (ae_of_all _ fun x => actual_operator_bound e e (t.R x))
    (ae_of_all _ hSupport) (ae_of_all _ hCut)
    hAm hBm hcm hQm hr.continuous.measurable t.smoothR.continuous.norm.measurable
    (by simp_rw [hEAD]; exact hAi) hcn (by rwa [hUs]) hQS (by rw [hUs,hCi']; rfl)
    (integral_nonneg fun x => add_nonneg (hs_nonneg _ _) (sum_nonneg fun _ _ => hs_nonneg _ _))
    (by simp_rw [hEAD]; rw [hCi']; exact hRaw)
  rw [hQE] at hBRaw
  simp_rw [hEAD] at hBRaw
  refine ⟨y,hy,hBRaw.trans ?_⟩
  have hcoef : √(testCost H t)+ε*√Cc ≤ √(testCost H t)+η := add_le_add le_rfl hεc
  have hm := mul_le_mul_of_nonneg_right hcoef (sqrt_nonneg (adEnergy W y))
  exact add_le_add le_rfl hm

/-- The source dimension-free compact matrix adjoint: exact physical cost,
actual normalized reference tilt and actual adjoint. -/
theorem dimension_free_compact_position_adjoint {W : V I → ℝ} (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure (V I)))
    (H : Field I) (hH : Continuous H)
    (hRoot : ∀ (x : V I) (i j : I), ⟪(H x).adjoint (std i),(H x).adjoint (std j)⟫_ℝ =
      partialD i (partialD j W) x) (t : CompactTest W) :
    adEnergy W t ≤ 38*testCost H t := by
  let : Nonempty (CompactTest W) := ⟨t⟩
  apply ColdStartV13.VisitGramBootstrap.bootstrap_over_tests (adEnergy W) (testCost H)
    (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (nonneg_cost H) _ _ (gram_pair_test hW hZ H hH hRoot) t
  · intro x hx
    have h := dimension_cost hW hZ H hH hRoot x
    rw [hx,mul_zero] at h
    exact le_antisymm h (integral_nonneg fun _ => sq_nonneg _)
  · refine ⟨(Fintype.card I:ℝ)+3,?_⟩
    rintro y ⟨x,rfl⟩
    change adEnergy W x/testCost H x ≤ (Fintype.card I:ℝ)+3
    rcases (nonneg_cost H x).eq_or_lt with h|h
    · rw [←h,div_zero]
      positivity
    · exact (div_le_iff₀ h).mpr (dimension_cost hW hZ H hH hRoot x)

/-- The same dimension-free bound on a spatially noncompact, real
operator field; the adjoint's square-integrability is a conclusion. -/
theorem dimension_free_position_adjoint {W h : V I → ℝ} (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure (V I)))
    (hh : ContDiff ℝ 2 h) (hp : ∀ x, 0 < h x) (hi : Integrable h (gibbs W))
    (H : Field I) (hH : Continuous H)
    (hRoot : ∀ (x : V I) (i j : I), ⟪(H x).adjoint (std i),(H x).adjoint (std j)⟫_ℝ =
      partialD i (partialD j W) x)
    (R : Field I) (hR : ContDiff ℝ 2 R)
    (hS : Integrable (fun x => hsSq (std (I:=I)) (R x)) (tilt W h))
    (hC : Integrable (curvatureCost (std (I:=I)) H R) (tilt W h))
    (hJ : Integrable (jetCost (std (I:=I)) R) (tilt W h))
    (hU : Integrable (scoreCost (score h) R) (tilt W h)) :
    Integrable (fun x => ‖localDiv (std (I:=I)) (gradient W) R x‖^2) (tilt W h) ∧
    (∫ x, ‖localDiv (std (I:=I)) (gradient W) R x‖^2 ∂tilt W h) ≤
      38*(∫ x, curvatureCost (std (I:=I)) H R x+jetCost (std (I:=I)) R x+scoreCost (score h) R x ∂tilt W h) := by
  let : IsFiniteMeasure (tilt W h) := isFiniteMeasure_withDensity_ofReal hi.2
  refine matrix_position_adjoint_fatou (tilt W h) (std (I:=I)) (gradient W) (score h) H
    (cont_grad (hW.of_le (by norm_num))) (cont_score hh hp) hH R hR hS hC hJ hU 38 ?_
  intro F hF hFc
  let t : CompactTest W := ⟨F,h,hF,hFc,hh,hp,hi⟩
  have h := dimension_free_compact_position_adjoint hW hZ H hH hRoot t
  rw [test_cost_integral H t hH] at h
  exact h

end
end ColdStartV13.VisitActualMatrixAdjoint
