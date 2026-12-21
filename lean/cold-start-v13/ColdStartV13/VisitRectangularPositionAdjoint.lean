import ColdStartV13.VisitActualMatrixAdjoint

/-! Rectangular native operator version of Appendix B position adjoint; the
actual Gram test is square and uses the already proved 38 bound. -/
namespace ColdStartV13.VisitRectangularPositionAdjoint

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


abbrev Field := ColdStartV13.VisitActualMatrixAdjoint.Field
open ColdStartV13.VisitActualMatrixAdjoint (std std_eq tilt tilt_integral CompactTest adEnergy testCost
  dimension_free_compact_position_adjoint log_score_coordinate J_coordinate actual_score_sq)
open private cont_grad cont_score test_cost_integral from ColdStartV13.VisitActualMatrixAdjoint

noncomputable section
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]

abbrev RMat (I K : Type*) [Fintype I] [Fintype K] := V I →L[ℝ] V K
abbrev RField (I K : Type*) [Fintype I] [Fintype K] := V I → RMat I K

def entry (a : K) (i : I) : RMat I K →L[ℝ] ℝ :=
  (innerSL ℝ (std a)).comp (ContinuousLinearMap.apply ℝ (V K) (std i))

def coord (R : RField I K) : MatrixField I K := fun a i x => entry a i (R x)

theorem coord_jet (R : RField I K) (x : V I) (hR : DifferentiableAt ℝ R x) (a : K) (i j : I) :
    partialD j (coord R a i) x = ⟪std a, (fderiv ℝ R x (std j)) (std i)⟫_ℝ := by
  unfold coord partialD
  rw [show (fun t => entry a i (R t)) = (entry a i) ∘ R from rfl,
    ((entry a i).hasFDerivAt.comp x hR.hasFDerivAt).fderiv,comp_apply,std_eq j]
  rfl

theorem div_coord (W : V I → ℝ) (R : RField I K) (x : V I) (hR : DifferentiableAt ℝ R x)
    (a : K) :
    ⟪std a,localDiv (std (I:=I)) (gradient W) R x⟫_ℝ =
      VisitAdjointAlgebra.divergence (posGradient W x) (values (coord R) x) (jets (coord R) x) a := by
  unfold localDiv VisitAdjointAlgebra.divergence values jets
  simp only [inner_sum,inner_sub_right,real_inner_smul_right,J_coordinate,coord_jet R x hR]
  rfl

theorem actual_div_sq (W : V I → ℝ) (R : RField I K) (x : V I) (hR : DifferentiableAt ℝ R x) :
    (∑ a, (VisitAdjointAlgebra.divergence (posGradient W x) (values (coord R) x)
      (jets (coord R) x) a)^2) = ‖localDiv (std (I:=I)) (gradient W) R x‖^2 := by
  simp_rw [← div_coord W R x hR]
  exact (std (I:=K)).sum_sq_inner_right _

theorem actual_jet_sq (R : RField I K) (x : V I) (hR : DifferentiableAt ℝ R x) :
    sqJet (jets (coord R) x) = jetCost (std (I:=I)) R x := by
  unfold sqJet jets jetCost hsSq
  simp_rw [coord_jet R x hR,←(std (I:=K)).sum_sq_inner_right]
  let f (a : K) (i j : I) := ⟪std a, (fderiv ℝ R x (std j)) (std i)⟫_ℝ^2
  change (∑ a, ∑ i, ∑ j, f a i j) = ∑ j, ∑ i, ∑ a, f a i j
  calc
    _ = ∑ i, ∑ a, ∑ j, f a i j := sum_comm
    _ = ∑ i, ∑ j, ∑ a, f a i j := sum_congr rfl fun i _ => sum_comm
    _ = _ := sum_comm

theorem actual_curv_sq (W : V I → ℝ) (H : ColdStartV13.VisitActualMatrixAdjoint.Field I) (R : RField I K) (x : V I)
    (hH : ∀ i j : I, ⟪(H x).adjoint (std i),(H x).adjoint (std j)⟫_ℝ =
      partialD i (partialD j W) x) :
    hessEnergy W (coord R) (coord R) x = curvatureCost (std (I:=I)) H R x := by
  unfold curvatureCost
  rw [←hs_adjoint (std (I:=I)) (std (I:=K)),adjoint_comp]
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
private theorem entry_inner (a : K) (i : I) (R : RMat I K) :
    entry a i R = ⟪std a,R (std i)⟫_ℝ := rfl

omit [DecidableEq I] in
private theorem entry_adj_comp (a i : I) (A B : RMat I K) :
    entry a i (A.adjoint.comp B) = ∑ j, entry j a A*entry j i B := by
  simp only [entry_inner,comp_apply,adjoint_inner_right]
  rw [←(std (I:=K)).sum_inner_mul_inner (A (std a)) (B (std i))]
  apply sum_congr rfl
  intro j _
  rw [real_inner_comm (A (std a)) (std j)]

omit [DecidableEq I] in
theorem actual_gram_values (R : RField I K) (x : V I) :
    values (coord (fun y => gram (R y))) x = VisitAdjointAlgebra.gram (values (coord R) x) := by
  funext a i
  exact entry_adj_comp a i (R x) (R x)

theorem actual_gram_jets (R : RField I K) (x : V I) (hR : DifferentiableAt ℝ R x) :
    jets (coord (fun y => gram (R y))) x =
      gramJet (values (coord R) x) (jets (coord R) x) := by
  have hg : DifferentiableAt ℝ (fun y => gram (R y)) x := by
    have h := actual_gram_contDiff (fun y : RMat I K => y) (n:=1) contDiff_id
    exact (h.differentiable one_ne_zero (R x)).comp x hR
  funext k a i
  unfold jets
  rw [coord_jet _ x hg,actual_gram_jet R x _ hR]
  change entry a i (gramDerivative (R x) (fderiv ℝ R x (std k))) = _
  simp only [gramDerivative,map_add,entry_adj_comp,←sum_add_distrib]
  unfold gramJet values
  simp_rw [coord_jet R x hR,←entry_inner,coord,add_comm]

omit [DecidableEq I] in
private theorem smooth_coord {R : RField I K} (hR : ContDiff ℝ 2 R) (a : K) (i : I) :
    ContDiff ℝ 2 (coord R a i) := (entry a i).contDiff.comp hR

omit [DecidableEq I] in
private theorem compact_coord {R : RField I K} (hR : HasCompactSupport R) (a : K) (i : I) :
    HasCompactSupport (coord R a i) := by
  apply hR.mono
  intro x hx
  apply mt (fun he : R x = 0 => ?_) hx
  simp [coord,he]

omit [DecidableEq I] in
private theorem continuous_costs (H : ColdStartV13.VisitActualMatrixAdjoint.Field I) (R : RField I K) (hH : Continuous H) (hR : ContDiff ℝ 2 R)
    (u : V I → V I) (hu : Continuous u) :
    Continuous (curvatureCost (std (I:=I)) H R) ∧ Continuous (jetCost (std (I:=I)) R) ∧
      Continuous (scoreCost u R) := by
  exact ⟨(hsSq_continuous (std (I:=I))).comp (hR.continuous.clm_comp hH),
    continuous_finsetSum _ fun i _ =>
      (hsSq_continuous (std (I:=I))).comp
        ((ContinuousLinearMap.apply ℝ (RMat I K) (std i)).continuous.comp
          (hR.continuous_fderiv (by decide))),
    (hR.continuous.norm.pow 2).mul (hu.norm.pow 2)⟩

omit [DecidableEq I] in
private theorem compact_costs (H : ColdStartV13.VisitActualMatrixAdjoint.Field I) (R : RField I K) (hR : HasCompactSupport R) (u : V I → V I) :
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
theorem compact_physical_raw (W h : V I → ℝ) (H : ColdStartV13.VisitActualMatrixAdjoint.Field I) (R : RField I K) (hW : ContDiff ℝ 2 W)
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
  have hRval (a : K) (i : I) : Continuous (fun x => F x a i) := (smooth_coord hR a i).continuous
  have hRjet (k : I) (a : K) (i : I) : Continuous (fun x => D x k a i) :=
    (partial_contDiff (k:=1) (smooth_coord hR a i) k).continuous
  have hJval (i : I) : Continuous (fun x => posGradient W x i) :=
    (partial_contDiff (k:=1) hW i).continuous
  have hUval (i : I) : Continuous (fun x => u x i) :=
    ((partial_contDiff (k:=1) hh i).continuous).div hh.continuous (fun x => (hp x).ne')
  have hErr : Integrable err μ := by
    have hDiv (a : K) : Continuous (fun x => VisitAdjointAlgebra.divergence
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
structure RectTest (W : V I → ℝ) (K : Type*) [Fintype K] where
  R : RField I K
  h : V I → ℝ
  smoothR : ContDiff ℝ 2 R
  compactR : HasCompactSupport R
  smoothH : ContDiff ℝ 2 h
  positiveH : ∀ x, 0 < h x
  integrableH : Integrable h (gibbs W)

def rectEnergy (W : V I → ℝ) (t : RectTest W K) : ℝ :=
  ∫ x, ‖localDiv (std (I:=I)) (gradient W) t.R x‖^2 ∂tilt W t.h

def rectCost (H : ColdStartV13.VisitActualMatrixAdjoint.Field I) {W : V I → ℝ} (t : RectTest W K) : ℝ :=
  (∫ x, curvatureCost (std (I:=I)) H t.R x ∂tilt W t.h)+
  (∫ x, jetCost (std (I:=I)) t.R x ∂tilt W t.h)+
  ∫ x, scoreCost (score t.h) t.R x ∂tilt W t.h

omit [DecidableEq I] in
private theorem nonneg_cost {W : V I → ℝ} (H : ColdStartV13.VisitActualMatrixAdjoint.Field I) (t : RectTest W K) :
    0 ≤ rectCost H t := by
  refine add_nonneg (add_nonneg (integral_nonneg (fun x => hs_nonneg _ _))
    (integral_nonneg fun x => sum_nonneg fun _ _ => hs_nonneg _ _)) (integral_nonneg fun x => ?_)
  unfold scoreCost
  positivity

omit [DecidableEq I] in
private theorem rect_cost_integral (H : ColdStartV13.VisitActualMatrixAdjoint.Field I) {W : V I → ℝ} (t : RectTest W K)
    (hH : Continuous H) :
    rectCost H t = ∫ x, (ColdStartV13.VisitPhysicalGramBudget.fieldCost (std (I:=I)) H t.R (score t.h)) x
      ∂tilt W t.h := by
  let : IsFiniteMeasure (tilt W t.h) := isFiniteMeasure_withDensity_ofReal t.integrableH.2
  obtain ⟨hA,hB,hC⟩ := continuous_costs H t.R hH t.smoothR (score t.h)
    (cont_score t.smoothH t.positiveH)
  obtain ⟨ha,hb,hc⟩ := compact_costs H t.R t.compactR (score t.h)
  unfold rectCost ColdStartV13.VisitPhysicalGramBudget.fieldCost
  change _ = ∫ x, curvatureCost (std (I:=I)) H t.R x+jetCost (std (I:=I)) t.R x+
    scoreCost (score t.h) t.R x ∂tilt W t.h
  symm
  exact (integral_add ((hA.integrable_of_hasCompactSupport ha).add (hB.integrable_of_hasCompactSupport hb))
    (hC.integrable_of_hasCompactSupport hc)).trans
      (congrArg (fun u => u+∫ x, scoreCost (score t.h) t.R x ∂tilt W t.h)
        (integral_add (hA.integrable_of_hasCompactSupport ha) (hB.integrable_of_hasCompactSupport hb)))

private theorem dimension_cost {W : V I → ℝ} (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure (V I)))
    (H : ColdStartV13.VisitActualMatrixAdjoint.Field I) (hH : Continuous H)
    (hRoot : ∀ (x : V I) (i j : I), ⟪(H x).adjoint (std i),(H x).adjoint (std j)⟫_ℝ =
      partialD i (partialD j W) x)
    (t : RectTest W K) :
    rectEnergy W t ≤ ((Fintype.card I:ℝ)+3)*rectCost H t := by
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
  have hOp x : RawOpBound (F x) (ρ x) := actual_operator_bound e (std (I:=K)) (t.R x)
  obtain ⟨hAi,hCi,hDi,hUi,hEi,hB⟩ := compact_physical_raw W t.h H t.R hW hZ t.smoothH t.positiveH
    t.integrableH hH hRoot t.smoothR t.compactR
  have hh := initial_dimension_bound μ J u F D ρ C
    (ae_of_all _ hOp) (ae_of_all _ fun _ => hs_nonneg _ _) (by rwa [hAe])
    (by rwa [hDe]) (by rwa [hUe]) hEi (by rwa [hAe,hDe])
  rwa [hAe,hDe,hUe] at hh


omit [DecidableEq I] in
private theorem int_weighted_cost {K' : Type*} [Fintype K'] {W : V I → ℝ} (hZ : Integrable
    (fun x => Real.exp (-W x)) (volume : Measure (V I))) (H : Field I) (hH : Continuous H)
    (R : RField I K') (h : V I → ℝ) (hrs : ContDiff ℝ 2 R) (hrc : HasCompactSupport R)
    (hhs : ContDiff ℝ 2 h) (hhp : ∀ x, 0 < h x) :
    Integrable (fun x => h x*ColdStartV13.VisitPhysicalGramBudget.fieldCost
      (std (I:=I)) H R (score h) x) (gibbs W) := by
  let : IsProbabilityMeasure (gibbs W) := MeasureTheory.isProbabilityMeasure_tilted hZ
  obtain ⟨h1,h2,h3⟩ := continuous_costs H R hH hrs (score h) (cont_score hhs hhp)
  obtain ⟨c1,c2,c3⟩ := compact_costs H R hrc (score h)
  exact (hhs.continuous.mul ((h1.add h2).add h3)).integrable_of_hasCompactSupport
    (((c1.add c2).add c3).mul_left)

omit [DecidableEq I] in
private theorem gram_transfer_cost {W : V I → ℝ} (H : Field I) (hH : Continuous H)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure (V I))) (t : RectTest W K)
    {η : ℝ} (hη : 0 < η) :
    ∃ r : V I → ℝ, ContDiff ℝ 2 r ∧ (∀ x, η/2 ≤ r x ∧ ‖t.R x‖ ≤ r x ∧ r x ≤ ‖t.R x‖+η) ∧
      ∃ y : CompactTest W, (y.R = fun x => gram (t.R x)) ∧ (y.h = fun x => t.h x/(r x)^2) ∧
        testCost H y ≤ 12*rectCost H t := by
  obtain ⟨r,hr,hRadius,hG,hGc,hS,hSp,hSi,hBudget⟩ := actual_compact_gram_witness (gibbs W) (std (I:=I))
    H t.R t.h t.smoothR t.compactR t.smoothH t.positiveH t.integrableH hη
  let y : CompactTest W := ⟨fun x => gram (t.R x),fun x => t.h x/(r x)^2,hG,hGc,hS,hSp,hSi⟩
  refine ⟨r,hr,hRadius,y,rfl,rfl,?_⟩
  rw [test_cost_integral H y hH,rect_cost_integral H t hH,
    tilt_integral W y.h y.smoothH.continuous.measurable (fun x => (y.positiveH x).le),
    tilt_integral W t.h t.smoothH.continuous.measurable (fun x => (t.positiveH x).le),←integral_const_mul]
  apply integral_mono (int_weighted_cost hZ H hH y.R y.h y.smoothR y.compactR y.smoothH y.positiveH)
    ((int_weighted_cost hZ H hH t.R t.h t.smoothR t.compactR t.smoothH t.positiveH).const_mul 12)
  intro x
  simpa only [y,mul_assoc] using hBudget x

set_option maxHeartbeats 800000 in
private theorem gram_pair_test {W : V I → ℝ} (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure (V I)))
    (H : Field I) (hH : Continuous H)
    (hRoot : ∀ (x : V I) (i j : I), ⟪(H x).adjoint (std i),(H x).adjoint (std j)⟫_ℝ =
      partialD i (partialD j W) x)
    (t : RectTest W K) (η : ℝ) (hη : 0 < η) :
    ∃ y : CompactTest W, testCost H y ≤ 12*rectCost H t ∧
      rectEnergy W t ≤ rectCost H t+2*√(rectCost H t)*√(rectEnergy W t)+
        (√(rectCost H t)+η)*√(adEnergy W y) := by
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
  let A := fun x (a : K) => ⟪std a,localDiv e (gradient W) t.R x⟫_ℝ
  let B := fun x (a : K) => ⟪std a,t.R x (score t.h x)⟫_ℝ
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
    (std (I:=K)).sum_sq_inner_right _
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
  have hAm (a : K) : Measurable (fun x => A x a) := (continuous_const.inner hAcont).measurable
  have hBm (a : K) : Measurable (fun x => B x a) :=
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
  have hBRaw := position_gram_test μ J u R D r ρ c Q A B C ε (rectCost H t) hε.le
    hA' hB' hQ' (ae_of_all _ fun x => ⟨hr₀ x,norm_nonneg _,(hrB x).2.2⟩)
    (ae_of_all _ fun x => actual_operator_bound e (std (I:=K)) (t.R x))
    (ae_of_all _ hSupport) (ae_of_all _ hCut)
    hAm hBm hcm hQm hr.continuous.measurable t.smoothR.continuous.norm.measurable
    (by simp_rw [hEAD]; exact hAi) hcn (by rwa [hUs]) hQS (by rw [hUs,hCi']; rfl)
    (integral_nonneg fun x => add_nonneg (hs_nonneg _ _) (sum_nonneg fun _ _ => hs_nonneg _ _))
    (by simp_rw [hEAD]; rw [hCi']; exact hRaw)
  rw [hQE] at hBRaw
  simp_rw [hEAD] at hBRaw
  refine ⟨y,hy,hBRaw.trans ?_⟩
  have hcoef : √(rectCost H t)+ε*√Cc ≤ √(rectCost H t)+η := add_le_add le_rfl hεc
  have hm := mul_le_mul_of_nonneg_right hcoef (sqrt_nonneg (adEnergy W y))
  exact add_le_add le_rfl hm

/-- Dimension-free compact position adjoint, with truly rectangular
input columns and output rows. It applies the compact square theorem only
to the genuine square Gram field of the rectangular matrix. -/
theorem dimension_free_rectangular_compact {W : V I → ℝ} (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure (V I)))
    (H : Field I) (hH : Continuous H)
    (hRoot : ∀ (x : V I) (i j : I), ⟪(H x).adjoint (std i),(H x).adjoint (std j)⟫_ℝ =
      partialD i (partialD j W) x) (t : RectTest W K) :
    rectEnergy W t ≤ 50*rectCost H t := by
  let E := rectCost H t
  let A := rectEnergy W t
  have hE : 0 ≤ E := nonneg_cost H t
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  let D := √(456*E)
  have hD : 0 ≤ D := sqrt_nonneg _
  have hBound : A ≤ E+2*√E*√A+√E*D := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    let ε := δ/(1+D)
    have hε : 0 < ε := div_pos hδ (by linarith)
    obtain ⟨y,hy,ht⟩ := gram_pair_test hW hZ H hH hRoot t ε hε
    have hS := dimension_free_compact_position_adjoint hW hZ H hH hRoot y
    have hY : √(adEnergy W y) ≤ D := sqrt_le_sqrt (hS.trans (by linarith only [hy]))
    have hI := mul_le_mul_of_nonneg_left hY (by positivity : 0≤√E+ε)
    have hS' : ε*D ≤ δ := by
      unfold ε
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ (by linarith)).2 (by linarith)
    change A ≤ E+2*√E*√A+(√E+ε)*√(adEnergy W y) at ht
    linarith only [ht,hI,hS']
  have hD22 : D ≤ 22*√E := by
    unfold D
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤456)]
    exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff).2 (by norm_num)) (sqrt_nonneg _)
  have hn := mul_le_mul_of_nonneg_left hD22 (sqrt_nonneg E)
  have hES := sq_sqrt hE
  have hAS := sq_sqrt hA
  nlinarith only [hBound,hn,hES,hAS,sq_nonneg (√A-2*√E)]

/-- Literal cutoff of the dimension-free rectangular matrix adjoint. -/
theorem dimension_free_rectangular_position_adjoint {W h : V I → ℝ} (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure (V I)))
    (hh : ContDiff ℝ 2 h) (hp : ∀ x, 0 < h x) (hi : Integrable h (gibbs W))
    (H : Field I) (hH : Continuous H)
    (hRoot : ∀ (x : V I) (i j : I), ⟪(H x).adjoint (std i),(H x).adjoint (std j)⟫_ℝ =
      partialD i (partialD j W) x)
    (R : RField I K) (hR : ContDiff ℝ 2 R)
    (hS : Integrable (fun x => hsSq (std (I:=I)) (R x)) (tilt W h))
    (hC : Integrable (curvatureCost (std (I:=I)) H R) (tilt W h))
    (hJ : Integrable (jetCost (std (I:=I)) R) (tilt W h))
    (hU : Integrable (scoreCost (score h) R) (tilt W h)) :
    Integrable (fun x => ‖localDiv (std (I:=I)) (gradient W) R x‖^2) (tilt W h) ∧
    (∫ x, ‖localDiv (std (I:=I)) (gradient W) R x‖^2 ∂tilt W h) ≤
      50*(∫ x, curvatureCost (std (I:=I)) H R x+jetCost (std (I:=I)) R x+scoreCost (score h) R x ∂tilt W h) := by
  let : IsFiniteMeasure (tilt W h) := isFiniteMeasure_withDensity_ofReal hi.2
  refine matrix_position_adjoint_fatou (tilt W h) (std (I:=I)) (gradient W) (score h) H
    (cont_grad (hW.of_le (by norm_num))) (cont_score hh hp) hH R hR hS hC hJ hU 50 ?_
  intro F hF hFc
  let t : RectTest W K := ⟨F,h,hF,hFc,hh,hp,hi⟩
  have h := dimension_free_rectangular_compact hW hZ H hH hRoot t
  rw [rect_cost_integral H t hH] at h
  exact h

/-- Exact normalized log-tilted conditional spatial fibre, with no
independence or surrogate reference law assumption. -/
theorem normalized_position_fibre {W ℓ : V I → ℝ} (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure (V I)))
    (hK : ContDiff ℝ 2 ℓ) (hM : Integrable (fun x => Real.exp (ℓ x)) (gibbs W))
    (H : Field I) (hH : Continuous H)
    (hRoot : ∀ (x : V I) (i j : I), ⟪(H x).adjoint (std i),(H x).adjoint (std j)⟫_ℝ =
      partialD i (partialD j W) x)
    (R : RField I K) (hR : ContDiff ℝ 2 R) :
    let μ := (gibbs W).tilted ℓ
    Integrable (fun x => hsSq (std (I:=I)) (R x)) μ →
    Integrable (curvatureCost (std (I:=I)) H R) μ →
    Integrable (jetCost (std (I:=I)) R) μ →
    Integrable (scoreCost (gradient ℓ) R) μ →
    Integrable (fun x => ‖localDiv (std (I:=I)) (gradient W) R x‖^2) μ ∧
    (∫ x, ‖localDiv (std (I:=I)) (gradient W) R x‖^2 ∂μ) ≤
      50*(∫ x, curvatureCost (std (I:=I)) H R x+jetCost (std (I:=I)) R x+
        scoreCost (gradient ℓ) R x ∂μ) := by
  intro μ hS hC hJ hU
  let : IsProbabilityMeasure (gibbs W) := MeasureTheory.isProbabilityMeasure_tilted hZ
  let z := ∫ x, Real.exp (ℓ x) ∂gibbs W
  let h := fun x => Real.exp (ℓ x)/z
  have hpos : 0 < z := MeasureTheory.integral_exp_pos hM
  have hh : ContDiff ℝ 2 h := hK.exp.div_const z
  have hh₀ x : 0 < h x := div_pos (exp_pos _) hpos
  have hi : Integrable h (gibbs W) := hM.div_const _
  have hl : (fun x => Real.log (h x)) = fun x => ℓ x-Real.log z := by
    funext x
    simp only [h,Real.log_div (exp_pos (ℓ x)).ne' hpos.ne',Real.log_exp]
  have hu : score h = gradient ℓ := by
    funext x
    unfold score gradient
    rw [hl]
    change (toDual ℝ (V I)).symm (fderiv ℝ (ℓ-(fun _ : V I => Real.log z)) x) = _
    rw [fderiv_sub (hK.differentiable (by decide) x) (differentiableAt_const _),fderiv_const_apply,sub_zero]
  rw [show μ = tilt W h from rfl]
  simpa only [hu] using dimension_free_rectangular_position_adjoint hW hZ hh hh₀ hi H hH hRoot R hR
    hS hC hJ (by rw [hu]; exact hU)

abbrev MatSquare := ColdStartV13.VisitActualMatrixAdjoint.Mat
open ColdStartV13.VisitGramGeometry (hs_comp_left hs_add_le)
open private starL from ColdStartV13.VisitActualGramField

/-- The literal rectangular source producer R=NᵀT. -/
def sourceR (N : V I → V K →L[ℝ] V I) (T : Field I) : RField I K :=
  fun x => (N x).adjoint.comp (T x)

omit [DecidableEq I] in
theorem sourceR_contDiff (N : V I → V K →L[ℝ] V I) (T : Field I)
    (hN : ContDiff ℝ 2 N) (hT : ContDiff ℝ 2 T) : ContDiff ℝ 2 (sourceR N T) :=
  (((starL (E:=V K) (F:=V I)).contDiff).comp hN).clm_comp hT

omit [DecidableEq I] in
theorem sourceR_fderiv (N : V I → V K →L[ℝ] V I) (T : Field I) (x v : V I)
    (hN : DifferentiableAt ℝ N x) (hT : DifferentiableAt ℝ T x) :
    fderiv ℝ (sourceR N T) x v =
      (N x).adjoint.comp (fderiv ℝ T x v)+(fderiv ℝ N x v).adjoint.comp (T x) := by
  have hAdj := (starL (E:=V K) (F:=V I)).hasFDerivAt.comp x hN.hasFDerivAt
  have h := (hAdj.clm_comp hT.hasFDerivAt).fderiv
  change fderiv ℝ (sourceR N T) x = _ at h
  rw [h]
  rfl

omit [DecidableEq I] in
private theorem adj_sq_contraction (N : V K →L[ℝ] V I) (hN : ‖N‖≤1) (A : MatSquare I) :
    hsSq (std (I:=I)) (N.adjoint.comp A)≤hsSq (std (I:=I)) A := by
  refine (hs_comp_left (std (I:=I)) N.adjoint A).trans ?_
  rw [show ‖N.adjoint‖=‖N‖ from LinearIsometryEquiv.norm_map (adjoint : (V K →L[ℝ] V I) ≃ₗᵢ[ℝ] V I →L[ℝ] V K) N]
  exact mul_le_of_le_one_left (hs_nonneg _ _) (by nlinarith [norm_nonneg N])

omit [DecidableEq I] in
/-- The actual source's first two costs and spectral multiplier are
identified without inflating the dimension. The sum of the transposed
N-derivative squares is exactly its contribution to the H_N cost. -/
theorem sourceR_budget (H T : Field I) (N : V I → V K →L[ℝ] V I) (u : V I → V I)
    (x : V I) (hN : DifferentiableAt ℝ N x) (hT : DifferentiableAt ℝ T x)
    (hNop : ‖N x‖≤1) (hHs : (H x).adjoint=H x) (hTs : (T x).adjoint=T x) :
    hsSq (std (I:=I)) (sourceR N T x) ≤ hsSq (std (I:=I)) (T x) ∧
    curvatureCost (std (I:=I)) H (sourceR N T) x ≤ hsSq (std (I:=I)) ((H x).comp (T x)) ∧
    jetCost (std (I:=I)) (sourceR N T) x ≤ 2*(jetCost (std (I:=I)) T x+
      ∑ i, hsSq (std (I:=I)) ((fderiv ℝ N x (std i)).adjoint.comp (T x))) ∧
    scoreCost u (sourceR N T) x ≤ scoreCost u T x := by
  let e := std (I:=I)
  refine ⟨adj_sq_contraction (N x) hNop (T x),?_,?_,?_⟩
  · change hsSq e (((N x).adjoint.comp (T x)).comp (H x)) ≤ _
    rw [comp_assoc]
    refine (adj_sq_contraction (N x) hNop ((T x).comp (H x))).trans_eq ?_
    rw [←hs_adjoint e e,adjoint_comp,hHs,hTs]
  · unfold jetCost
    rw [←sum_add_distrib,mul_sum]
    apply sum_le_sum fun i _ => ?_
    rw [sourceR_fderiv N T x _ hN hT]
    exact (hs_add_le e _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add (adj_sq_contraction (N x) hNop (fderiv ℝ T x (std i))) le_rfl) (by norm_num))
  · unfold scoreCost sourceR
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    refine (opNorm_comp_le (N x).adjoint (T x)).trans ?_
    have hAdj : ‖(N x).adjoint‖=‖N x‖ :=
      LinearIsometryEquiv.norm_map (adjoint : (V K →L[ℝ] V I) ≃ₗᵢ[ℝ] V I →L[ℝ] V K) (N x)
    rw [hAdj]
    exact mul_le_of_le_one_left (norm_nonneg _) hNop

omit [DecidableEq I] in
theorem tilt_fibre_law (W ℓ : V I → ℝ)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure (V I))) :
    (gibbs W).tilted ℓ = gibbs (W-ℓ) := by
  unfold gibbs
  rw [MeasureTheory.tilted_tilted hZ]
  congr 1
  funext x
  change -W x+ℓ x = -(W x-ℓ x)
  ring

/-- Apply the rectangular estimate on the actual spatial Gibbs conditional
from the position/log-likelihood split J−ℓ, with literal R=NᵀT. -/
theorem source_rectangular_fibre {W ℓ : V I → ℝ} (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure (V I)))
    (hℓ : ContDiff ℝ 2 ℓ)
    (hJoint : Integrable (fun x => Real.exp (-(W x-ℓ x))) (volume : Measure (V I)))
    (H : Field I) (hH : Continuous H)
    (hRoot : ∀ (x : V I) (i j : I), ⟪(H x).adjoint (std i),(H x).adjoint (std j)⟫_ℝ =
      partialD i (partialD j W) x)
    (N : V I → V K →L[ℝ] V I) (T : Field I) (hN : ContDiff ℝ 2 N) (hT : ContDiff ℝ 2 T) :
    let μ := gibbs (W-ℓ)
    let R := sourceR N T
    Integrable (fun x => hsSq (std (I:=I)) (R x)) μ →
    Integrable (curvatureCost (std (I:=I)) H R) μ →
    Integrable (jetCost (std (I:=I)) R) μ →
    Integrable (scoreCost (gradient ℓ) R) μ →
    Integrable (fun x => ‖localDiv (std (I:=I)) (gradient W) R x‖^2) μ ∧
    (∫ x, ‖localDiv (std (I:=I)) (gradient W) R x‖^2 ∂μ) ≤
      50*(∫ x, curvatureCost (std (I:=I)) H R x+jetCost (std (I:=I)) R x+
        scoreCost (gradient ℓ) R x ∂μ) := by
  have hI : Integrable (fun x => Real.exp (ℓ x)) (gibbs W) := by
    unfold gibbs
    rw [MeasureTheory.integrable_tilted_iff hZ]
    simp_rw [smul_eq_mul,←Real.exp_add,show ∀ x : V I, -W x+ℓ x=-(W x-ℓ x) by intro x; ring]
    exact hJoint
  have h := normalized_position_fibre hW hZ hℓ hI H hH hRoot (sourceR N T) (sourceR_contDiff N T hN hT)
  simpa only [tilt_fibre_law W ℓ hZ] using h

/-- The actual position-adjoint from a retained upper clock, with its
three physical costs. The analytic upper bounds on the four right-side
integrals come from the observation/Bessel/spectral arguments. -/
theorem source_rectangular_fibre_priced {W ℓ : V I → ℝ} (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure (V I)))
    (hℓ : ContDiff ℝ 2 ℓ)
    (hJoint : Integrable (fun x => Real.exp (-(W x-ℓ x))) (volume : Measure (V I)))
    (H : Field I) (hH : Continuous H)
    (hRoot : ∀ (x : V I) (i j : I), ⟪(H x).adjoint (std i),(H x).adjoint (std j)⟫_ℝ =
      partialD i (partialD j W) x)
    (N : V I → V K →L[ℝ] V I) (T : Field I) (hN : ContDiff ℝ 2 N) (hT : ContDiff ℝ 2 T)
    (hNop : ∀ x, ‖N x‖≤1) (hHs : ∀ x, (H x).adjoint=H x) (hTs : ∀ x, (T x).adjoint=T x) :
    let μ := gibbs (W-ℓ)
    let e := std (I:=I)
    let R := sourceR N T
    let C := fun x => hsSq e ((H x).comp (T x))
    let J := jetCost e T
    let L := fun x => ∑ i, hsSq e ((fderiv ℝ N x (std i)).adjoint.comp (T x))
    let U := scoreCost (gradient ℓ) T
    Integrable (fun x => hsSq e (T x)) μ → Integrable C μ → Integrable J μ →
    Integrable L μ → Integrable U μ →
    Integrable (fun x => ‖localDiv e (gradient W) R x‖^2) μ ∧
      (∫ x, ‖localDiv e (gradient W) R x‖^2 ∂μ) ≤
        100*(∫ x, C x+J x+L x+U x ∂μ) := by
  intro μ e R C J L U hHS hHC hHJ hHL hHU
  have hR : ContDiff ℝ 2 R := sourceR_contDiff N T hN hT
  have hOp x := sourceR_budget H T N (gradient ℓ) x (hN.differentiable (by decide) x)
    (hT.differentiable (by decide) x) (hNop x) (hHs x) (hTs x)
  obtain ⟨hRc,hRj,hRu⟩ := continuous_costs H R hH hR (gradient ℓ) (cont_grad (hℓ.of_le (by norm_num)))
  have hS : Integrable (fun x => hsSq e (R x)) μ := hHS.mono'
    ((hsSq_continuous e).comp hR.continuous).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hs_nonneg _ _)]; exact (hOp x).1)
  have hC : Integrable (curvatureCost e H R) μ := hHC.mono' hRc.aestronglyMeasurable
    (ae_of_all _ fun x => by
      have h₀ : 0 ≤ curvatureCost e H R x := hs_nonneg _ _
      rw [Real.norm_of_nonneg h₀]
      exact (hOp x).2.1)
  have hJL : Integrable (fun x => 2*(J x+L x)) μ := (hHJ.add hHL).const_mul 2
  have hJ : Integrable (jetCost e R) μ := hJL.mono' hRj.aestronglyMeasurable (ae_of_all _ fun x => by
    have h₀ : 0 ≤ jetCost e R x := sum_nonneg fun _ _ => hs_nonneg _ _
    rw [Real.norm_of_nonneg h₀]
    exact (hOp x).2.2.1)
  have hU : Integrable (scoreCost (gradient ℓ) R) μ :=
    hHU.mono' hRu.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (by unfold scoreCost; positivity)]
      exact (hOp x).2.2.2)
  obtain ⟨hD,hBound⟩ := source_rectangular_fibre hW hZ hℓ hJoint H hH hRoot N T hN hT hS hC hJ hU
  refine ⟨hD,hBound.trans ?_⟩
  have hLe : (∫ x, curvatureCost e H R x+jetCost e R x+scoreCost (gradient ℓ) R x ∂μ) ≤
      ∫ x, 2*(C x+J x+L x+U x) ∂μ := by
    apply integral_mono ((hC.add hJ).add hU) (((hHC.add hHJ).add hHL).add hHU |>.const_mul 2)
    intro x
    have h₁ := (hOp x).2.1
    have h₂ := (hOp x).2.2.1
    have h₃ := (hOp x).2.2.2
    have h₄ : 0 ≤ C x := hs_nonneg _ _
    have h₅ : 0 ≤ U x := by unfold U scoreCost; positivity
    change curvatureCost e H R x ≤ C x at h₁
    change jetCost e R x ≤ 2*(J x+L x) at h₂
    change scoreCost (gradient ℓ) R x ≤ U x at h₃
    change curvatureCost e H R x+jetCost e R x+scoreCost (gradient ℓ) R x ≤ 2*(C x+J x+L x+U x)
    linarith only [h₁,h₂,h₃,h₄,h₅]
  rw [integral_const_mul] at hLe
  exact (mul_le_mul_of_nonneg_left hLe (by norm_num)).trans_eq (by ring)

end
end ColdStartV13.VisitRectangularPositionAdjoint
