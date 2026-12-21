import ColdStartV13.LocalOutputClockEnergy
import ColdStartV13.LocalZeroGainVelocityBounds
import ColdStartV13.ObservationDerivatives
import ColdStartV13.ScheduledComparisonLaw
import ColdStartV13.LocalZeroGainCoordinates
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The true local fitted momentum clock has a weighted first derivative.
The two marks are varied separately, leaving the entering center and other
mark fixed.  The weight is the sum of actual smoothed Hessians at the
same frozen implicit cube in Eq. (cube), not a numerical perturbation. -/
open private ColdStartV13.VisitCoefficients.tensor_le from ColdStartV13.VisitCoefficients
namespace ColdStartV13.VisitLocalMomentumTableEnergy

open Set Finset MeasureTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature ColdStartV13.ObservationDerivatives
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ComparisonTableBounds ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.VisitCoefficients
open ColdStartV13.ImplicitRowMap
open scoped ContDiff InnerProduct NNReal
noncomputable section

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype J]

private theorem norm_linear_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : J→ℝ) (f : J→F) (m : ℝ) (hf : ∀ j,‖f j‖≤m) :
    ‖∑ j, c j • f j‖≤(∑ j, |c j|)*m := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun j _ => by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hf j) (abs_nonneg _))

set_option maxHeartbeats 1000000 in
omit [CompleteSpace E] in
private theorem row_direction_bound (D : J→E) (Jf : J→E→L[ℝ]E)
    (A : J→J→ℝ) (m a d : ℝ)
    (hm : 0≤m) (ha : 0≤a) (hd : 0≤d) (hSmall : a*m≤1/2)
    (hA : ∀ i,∑ j, |A i j|≤m) (hJ : ∀ j,‖Jf j‖≤a)
    (b : J→E) (hB : ∀ j,‖Jf j (b j)‖≤d)
    (hD : ∀ i,D i = Jf i (b i+∑ j,A i j • D j)) :
    ‖D‖≤2*d := by
  have hp : ∀ i,‖D i‖≤d+a*m*‖D‖ := by
    intro i
    rw [hD i,map_add]
    refine (norm_add_le _ _).trans (add_le_add (hB i) ?_)
    calc
      _ ≤ ‖Jf i‖ * ‖∑ j,A i j • D j‖ := (Jf i).le_opNorm _
      _ ≤ a * (m * ‖D‖) := by
        apply mul_le_mul (hJ i) _ (norm_nonneg _) ha
        exact (norm_linear_sum _ D _ (norm_le_pi_norm D)).trans
          (mul_le_mul_of_nonneg_right (hA i) (norm_nonneg _))
      _ = _ := by ring
  have h₁ : ‖D‖≤max 0 (d+a*m*‖D‖) := by
    apply (pi_norm_le_iff_of_nonneg (le_max_left _ _)).2
    exact fun i => (hp i).trans (le_max_right _ _)
  have h₂ : 0≤d+a*m*‖D‖ := by positivity
  rw [max_eq_right h₂] at h₁
  linarith [mul_le_mul_of_nonneg_right hSmall (norm_nonneg D)]

variable {ι : Type} [Fintype ι]
variable {p : ℕ} {q L r : ℝ}

abbrev Marks (E : Type*) := WithLp 2 (E×E)

def fibreMarkRead (p : ℕ) (q L r : ℝ) (j : Cube p) : Marks (V ι)→L[ℝ]V ι :=
  (r*tAt p (q^2) j) • WithLp.fstL 2 ℝ (V ι) (V ι) +
    (r*θAt p (q^2) L j) • WithLp.sndL 2 ℝ (V ι) (V ι)

def localFibreY (F : Frame p q L (V ι)) (hr : 0<r) (hr1 : r≤1) (x : V ι)
    (A : Marks (V ι)) : Cube p→V ι :=
  F.localSolve r hr hr1 x A.fst A.snd

def localFibreQ (F : Frame p q L (V ι)) (hr : 0<r) (hr1 : r≤1) (x : V ι)
    (A : Marks (V ι)) : Cube p→V ι :=
  actualForce F hr hr1 (x,WithLp.ofLp A)

set_option maxHeartbeats 2000000 in
/-- An exact derivative bound for any signed scalar read of the actual
finite table. The two tested slots use the same Hessian sum as §6.2.
The positive-width source force alone supplies the weighted test. -/
theorem physical_local_read_first_energy {U : V ι→ℝ} {κ a : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x)
    (F : Frame p q L (V ι))
    (hForce : ∀ t,F.force t=meanForce (gibbs (scaledPotential U a)) (scaledPotential U a) t)
    (hLipA : (F.lip:ℝ)≤a) (hSmall : a*(F.localBound:ℝ)≤1/2)
    (x : V ι) (c : Cube p→ℝ) (A : Marks (V ι)) :
    let μ := gibbs (scaledPotential U a)
    let H := fun w => ∑ j, smoothHessian μ (r*scale p (q^2) L j)
      (localFibreY F hr hr1 x A j) w w
    let D := fderiv ℝ (fun B : Marks (V ι)=>∑ j,c j • localFibreQ F hr hr1 x B j) A
    let C := 4*r*(∑ j, |c j|)
    ‖D‖≤C*a ∧
      (∀ v : Marks (V ι), ‖D v‖≤C*Real.sqrt (a*(H v.fst+H v.snd))) ∧
      (∀ w : V ι, ‖D.adjoint w‖≤C*Real.sqrt (a*H w)) := by
  intro μ H D C
  let f := fun j : Cube p=>F.force (r*scale p (q^2) L j)
  let R := fun j : Cube p=>r*scale p (q^2) L j
  let Y := localFibreY F hr hr1 x
  let Q := localFibreQ F hr hr1 x
  let Yd := fun j : Cube p=>fderiv ℝ (fun B=>Y B j) A
  let Qd := fun j : Cube p=>fderiv ℝ (fun B=>Q B j) A
  let T := fun j : Cube p=>fderiv ℝ (f j) (Y A j)
  let m := (F.localBound:ℝ)
  let Z := fun j : Cube p=>fibreMarkRead p q L r j (ι:=ι)
  let H₀ := fun j w => smoothHessian μ (R j) (Y A j) w w
  let S := ∑ j, |c j|
  have hR (j) : 0<R j ∧ R j≤1 := by
    have h := scale_bounds (p:=p) (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor j
    exact ⟨mul_pos hr h.1,(mul_le_of_le_one_right hr.le h.2).trans hr1⟩
  have hF (j) : ContDiff ℝ 1 (f j) := by
    rw [show f j=F.force (R j) from rfl,hForce]
    exact ClockTableHessian.actual_physical_force_smooth hk ha hU hsc hLip x₀ hmode _ (hR j).1 1
  have hL (j) : ‖T j‖≤a :=
    (((hF j).differentiable one_ne_zero (Y A j)).hasFDerivAt.le_of_lipschitz
      (F.local_force_lip hr hr1 j)).trans hLipA
  have hZt (j : Cube p) : |r*tAt p (q^2) j|≤r := by
    have hg := geometry (p:=p) (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor j
    rw [abs_of_nonneg (mul_nonneg hr.le hg.time_lo)]
    exact mul_le_of_le_one_right hr.le (hg.time_hi.trans (endpoint_le_one _))
  have hZa (j : Cube p) : |r*θAt p (q^2) L j|≤r := by
    have hg := geometry (p:=p) (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor j
    have hΘ : |θAt p (q^2) L j| ≤ 1 := hg.angle.trans (by
      rw [div_le_one (by linarith [F.L_floor])]
      have hh := pow_le_one₀ (sq_nonneg q) (F.q_ceil.trans (by norm_num)) (n:=2)
      linarith [F.L_floor])
    rw [abs_mul,abs_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hΘ
  have hZR (B : Marks (V ι)) (j) :
      localRight p q L r x B.fst B.snd j=x+Z j B := by
    simp [Z,fibreMarkRead,localRight,add_assoc]
  have hS (B : Marks (V ι)) (i) :
      Y B i=x+Z i B+∑ j, localMatrix p q L r i j • Q B j := by
    rw [← hZR]
    exact F.localSolve_eq r hr hr1 x B.fst B.snd i
  have hRight : ContDiff ℝ 1 (fun B : Marks (V ι)=>localRight p q L r x B.fst B.snd) := by
    apply contDiff_pi.mpr
    intro j
    simp_rw [hZR]
    exact contDiff_const.add (Z j).contDiff
  have hY (j) : ContDiff ℝ 1 (fun B=>Y B j) := by
    have hs := solve_contDiff (localMatrix p q L r) f (F.local_force_lip hr hr1)
      hF one_ne_zero (F.local_row r hr hr1) F.local_contract
    exact (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Cube p=>V ι) j).contDiff.comp (hs.comp hRight)
  have hYC (j) : HasFDerivAt (fun B=>Y B j) (Yd j) A :=
    ((hY j).differentiable one_ne_zero A).hasFDerivAt
  have hDQ (j) : HasFDerivAt (fun B=>Q B j) ((T j).comp (Yd j)) A :=
    ((hF j).differentiable one_ne_zero (Y A j)).hasFDerivAt.comp A (hYC j)
  have hQd (j) : Qd j = (T j).comp (Yd j) := (hDQ j).fderiv
  have hYd (i) : Yd i = Z i+∑ j,localMatrix p q L r i j • Qd j := by
    have hD (j) : HasFDerivAt (fun B=>Q B j) (Qd j) A := by rw [hQd]; exact hDQ j
    have hsum := HasFDerivAt.fun_sum (u:=Finset.univ)
      (fun j _ => (hD j).const_smul (localMatrix p q L r i j))
    have hd := (((Z i).hasFDerivAt (x:=A)).const_add x).add hsum
    exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun B => by simpa only [Pi.add_apply,Pi.smul_apply] using hS B i)).fderiv
  have hDT (v : Marks (V ι)) (i) :
      Qd i v = T i (Z i v+∑ j, localMatrix p q L r i j • Qd j v) := by
    rw [hQd i,comp_apply,hYd i,add_apply,_root_.sum_apply]
    simp only [smul_apply]
  have hR' (w : V ι) (j) : 0≤H₀ j w := by
    exact (show 0≤a/(κ+a)*‖w‖^2 by positivity).trans
      ((v13_normalized_posterior_curvature hk ha (hR j).1 (hR j).2 hsc
        (hU.differentiable one_ne_zero) hLip x₀ hmode).2.1 (Y A j) w).1
  have hH (w) : 0≤H w := Finset.sum_nonneg (fun j _ => hR' w j)
  have hdom (j) (w) : H₀ j w≤H w :=
    Finset.single_le_sum (fun k _ => hR' w k) (Finset.mem_univ j)
  have hTadj (j) (w) : ‖(T j).adjoint w‖≤Real.sqrt (a*H w) := by
    have hs := LocalOutputClockEnergy.actual_meanForce_adjoint_energy hk ha
      (hR j).1 (hR j).2 hU hsc hLip x₀ hmode (Y A j) w
    dsimp only at hs
    apply (Real.le_sqrt (norm_nonneg _) (mul_nonneg ha.le (hH w))).mpr
    change ‖(fderiv ℝ (F.force (R j)) (Y A j)).adjoint w‖^2≤_
    rw [hForce]
    exact hs.trans (mul_le_mul_of_nonneg_left (hdom j w) ha.le)
  let U' := scaledPotential U a
  have hU' : ContDiff ℝ 1 U' := hU.comp (contDiff_id.const_smul (Real.sqrt a))
  have hLg := GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip
    (⟨a,ha.le⟩:NNReal)
  have hIz := scaled_integrable ha (gibbs_integrable_of_mode
    (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  let _ : IsProbabilityMeasure μ := gibbs_probability hIz
  have hTs (j) : (T j).adjoint=T j := by
    let P := smoothedPotential μ (R j)
    have hP : ContDiff ℝ 2 P := smoothedPotential_contDiff μ (hR j).1
    have hDer := (meanForce_hasFDerivAt hU' hLg hIz (hR j).1 (Y A j)).fderiv
    have he : T j = (toDual ℝ (V ι)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ P) (Y A j)) := by
      change fderiv ℝ (F.force (R j)) (Y A j)=_
      rw [hForce]
      exact hDer
    apply (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ?_).adjoint_eq
    intro v w
    rw [he]
    change inner ℝ ((toDual ℝ (V ι)).symm ((fderiv ℝ (fderiv ℝ P) (Y A j)) v)) w =
      inner ℝ v ((toDual ℝ (V ι)).symm ((fderiv ℝ (fderiv ℝ P) (Y A j)) w))
    rw [toDual_symm_apply,real_inner_comm ((toDual ℝ (V ι)).symm _) v,toDual_symm_apply]
    exact hP.contDiffAt.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2) v w
  have hZn (j) : ‖Z j‖≤2*r := by
    apply opNorm_le_bound _ (by positivity)
    intro v
    have hh : Z j v=(r*tAt p (q^2) j) • v.fst+(r*θAt p (q^2) L j) • v.snd := by rfl
    rw [hh]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    nlinarith only [mul_le_mul (hZt j) (WithLp.norm_fst_le (V ι) v) (norm_nonneg _) hr.le,
      mul_le_mul (hZa j) (WithLp.norm_snd_le (V ι) v) (norm_nonneg _) hr.le]
  have hYnorm (j) : ‖Yd j‖≤4*r := by
    apply opNorm_le_bound _ (by positivity)
    intro v
    have hB (i) : ‖T i (Z i v)‖≤a*(2*r*‖v‖) :=
      ((T i).le_opNorm _).trans (mul_le_mul (hL i)
        (((Z i).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hZn i) (norm_nonneg _)))
        (norm_nonneg _) ha.le)
    have hV := row_direction_bound (fun i=>Qd i v) T (localMatrix p q L r)
      m a (a*(2*r*‖v‖)) F.localBound.coe_nonneg ha.le (by positivity) hSmall
      (F.local_row r hr hr1) hL (fun i=>Z i v) hB (hDT v)
    rw [hYd j,add_apply,_root_.sum_apply]
    simp only [smul_apply]
    refine (norm_add_le _ _).trans ?_
    have hh := norm_linear_sum (localMatrix p q L r j) (fun i=>Qd i v) _ (norm_le_pi_norm _)
    have hh' := hh.trans (mul_le_mul (F.local_row r hr hr1 j) hV (norm_nonneg _) F.localBound.coe_nonneg)
    have hz := ((Z j).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hZn j) (norm_nonneg _))
    have hp := mul_le_mul_of_nonneg_right hSmall (show 0≤4*r*‖v‖ by positivity)
    nlinarith only [add_le_add hz hh',hp]
  have hD : D = ∑ j,c j • Qd j := by
    exact (HasFDerivAt.fun_sum (u:=Finset.univ) (fun j _ => ((hQd j).symm ▸ hDQ j).const_smul (c j))).fderiv
  have hC : C=4*r*S := rfl
  refine ⟨?_,?_,?_⟩
  · rw [hD,hC]
    refine (norm_linear_sum c Qd (4*r*a) ?_).trans_eq (by dsimp [S]; ring)
    intro j
    rw [hQd]
    exact (opNorm_comp_le _ _).trans
      ((mul_le_mul (hL j) (hYnorm j) (norm_nonneg _) ha.le).trans_eq (by ring))
  · intro v
    let e := Real.sqrt (a*(H v.fst+H v.snd))
    have he (w) (hw : H w≤H v.fst+H v.snd) (j) : ‖T j w‖≤e := by
      rw [← hTs j]
      exact (hTadj j w).trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hw ha.le))
    have hB (i) : ‖T i (Z i v)‖≤2*r*e := by
      have hz : Z i v=(r*tAt p (q^2) i) • v.fst+(r*θAt p (q^2) L i) • v.snd := rfl
      rw [hz,map_add,map_smul,map_smul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
      have h₀ := mul_le_mul (hZt i) (he _ (le_add_of_nonneg_right (hH v.snd)) i) (norm_nonneg _) hr.le
      have h₁ := mul_le_mul (hZa i) (he _ (le_add_of_nonneg_left (hH v.fst)) i) (norm_nonneg _) hr.le
      linarith
    have hV := row_direction_bound (fun i=>Qd i v) T (localMatrix p q L r)
      m a (2*r*e) F.localBound.coe_nonneg ha.le (by positivity) hSmall
      (F.local_row r hr hr1) hL (fun i=>Z i v) hB (hDT v)
    rw [hD,hC,_root_.sum_apply]
    simp only [smul_apply]
    exact (norm_linear_sum c (fun i=>Qd i v) _ (fun i=>(norm_le_pi_norm _ i).trans hV)).trans_eq
      (by change _ = 4*r*S*e; dsimp only [S]; ring)
  · intro w
    let Adj := (ContinuousLinearMap.adjoint :
      (Marks (V ι)→L[ℝ] V ι) ≃ₗᵢ[ℝ] (V ι→L[ℝ] Marks (V ι)))
    have hh : D.adjoint = ∑ j,c j • (Qd j).adjoint := by
      change Adj D=∑ j,c j • Adj (Qd j)
      rw [hD,map_sum]
      simp only [map_smul]
    rw [hh,hC,_root_.sum_apply]
    simp only [smul_apply]
    refine (norm_linear_sum c (fun i=>(Qd i).adjoint w) (4*r*Real.sqrt (a*H w)) ?_).trans_eq
      (by dsimp only [S]; ring)
    intro j
    rw [hQd,adjoint_comp,comp_apply]
    exact (((Yd j).adjoint).le_opNorm _).trans
      (mul_le_mul (by simpa only [LinearIsometryEquiv.norm_map] using hYnorm j)
        (hTadj j w) (norm_nonneg _) (by positivity))


theorem gRate_l1_le (p : ℕ) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    ∑ j : Cube p, |gRate p u j| ≤ 16*(Fintype.card (Cube p):ℝ) := by
  have h₀ : (0:ℝ)∈Icc (0:ℝ) 1 := by constructor <;> norm_num
  have h₁ : (1:ℝ)∈Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hm : (1/2:ℝ)∈Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hA := VisitCoefficients.value_bound ((2^p)^2) (by positivity) hu
  have hB := VisitCoefficients.value_bound (2^p) (by positivity) h₀
  have hC := VisitCoefficients.value_bound (2^p) (by positivity) h₁
  have hM := VisitCoefficients.value_bound (2^p) (by positivity) hm
  have hL : normRow (gRate p u)≤16 := by
    change normRow (tensor p (VisitCoefficients.value ((2^p)^2) u)
        (VisitCoefficients.value (2^p) 0) (VisitCoefficients.value (2^p) (1/2)) -
      tensor p (VisitCoefficients.value ((2^p)^2) u) (VisitCoefficients.value (2^p) 1)
        (VisitCoefficients.value (2^p) (1/2)))≤_
    exact (normRow_sub _ _).trans ((add_le_add (ColdStartV13.VisitCoefficients.tensor_le p hA hB hM)
      (ColdStartV13.VisitCoefficients.tensor_le p hA hC hM)).trans_eq (by norm_num))
  exact (Finset.sum_le_sum (fun j _ => (abs_coordinate_le_row (gRate p u) j).trans hL)).trans_eq
    (by simp [mul_comm])

/-- The B coefficient dot G-hat of the actual local clock, on
both Gaussian coordinates of the source fibre simultaneously. At nonnode
times the signed cosine read incurs only a q-polynomial grid factor,
independent of the Hilbert dimension. -/
theorem physical_fitted_momentum_first_energy {U : V ι→ℝ} {κ a : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x)
    (F : Frame p q L (V ι))
    (hForce : ∀ t,F.force t=meanForce (gibbs (scaledPotential U a)) (scaledPotential U a) t)
    (hLipA : (F.lip:ℝ)≤a) (hSmall : a*(F.localBound:ℝ)≤1/2)
    (x : V ι) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) (A : Marks (V ι)) :
    let μ := gibbs (scaledPotential U a)
    let H := fun w => ∑ j, smoothHessian μ (r*scale p (q^2) L j)
      (localFibreY F hr hr1 x A j) w w
    let D := fderiv ℝ (fun B : Marks (V ι) =>
      deriv (fun t=>fittedG F hr hr1 t (x,WithLp.ofLp B)) u) A
    let C := 32*r*(Fintype.card (Cube p):ℝ)
    ‖D‖≤C*a ∧
      (∀ v : Marks (V ι), ‖D v‖≤C*Real.sqrt (a*(H v.fst+H v.snd))) ∧
      (∀ w : V ι, ‖D.adjoint w‖≤C*Real.sqrt (a*H w)) := by
  intro μ H D C
  let c := fun j=>gRate p u j/2
  have hf : (fun B : Marks (V ι) =>
      deriv (fun t=>fittedG F hr hr1 t (x,WithLp.ofLp B)) u) =
      fun B=>∑ j,c j • localFibreQ F hr hr1 x B j := by
    funext B
    rw [(fittedG_hasDerivAt F hr hr1 u (x,WithLp.ofLp B)).deriv,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul]
    congr 1
    unfold c
    ring
  have hC : 4*r*(∑ j, |c j|)≤C := by
    have he : (∑ j, |c j|)= (∑ j, |gRate p u j|)/2 := by
      simp only [c,abs_div,show |(2:ℝ)|=2 by norm_num,Finset.sum_div]
    have hb := gRate_l1_le p hu
    rw [he]
    dsimp only [C]
    nlinarith only [mul_le_mul_of_nonneg_left hb hr.le]
  have h := physical_local_read_first_energy hk ha hr hr1 hU hsc hLip x₀ hmode
    F hForce hLipA hSmall x c A
  change ‖D‖≤_ ∧ _ ∧ _
  dsimp only at h
  have hD : D=fderiv ℝ (fun B=>∑ j,c j • localFibreQ F hr hr1 x B j) A := by
    dsimp only [D]
    rw [hf]
  rw [hD]
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hC ha.le),
    fun v=>(h.2.1 v).trans (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)),
    fun w=>(h.2.2 w).trans (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))⟩


set_option maxHeartbeats 1250000 in
/-- The same energy bound in the exact generated comparison frame, with
its actual precision grid and no independent force/row-size premise. -/
theorem scheduled_fitted_momentum_first_energy {A K s d : ℕ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (x : V (Fin d)) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) (Z : Marks (V (Fin d))) :
    let p := s*A
    let a := Precision.a A K
    let q := Precision.q A K
    let L := (Precision.bits A K s:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hA hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let H := fun w => ∑ j, smoothHessian μ (r*scale p (q^2) L j)
      (localFibreY F hr hr1 x Z j) w w
    let D := fderiv ℝ (fun B : Marks (V (Fin d)) =>
      deriv (fun t=>fittedG F hr hr1 t (x,WithLp.ofLp B)) u) Z
    let C := 256*r*q⁻¹
    ‖D‖≤C*a ∧
      (∀ v : Marks (V (Fin d)), ‖D v‖≤C*Real.sqrt (a*(H v.fst+H v.snd))) ∧
      (∀ w : V (Fin d), ‖D.adjoint w‖≤C*Real.sqrt (a*H w)) := by
  intro p a q L F μ H D C
  have ha : 0<a := Precision.a_pos (by omega)
  let f := fun t=>meanForce μ (scaledPotential U a) t
  have hBoth : F.force=f ∧ (F.lip:ℝ)=a ∧ (F.localBound:ℝ)=rowBound p q := by
    unfold F ScheduledComparisonLaw.posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hA hK hdy hCut = hData
    rcases hData with ⟨hp,hq,hQ,hL,hα,hM,hcon⟩
    exact ⟨rfl,rfl,rfl⟩
  have hSmall : a*(F.localBound:ℝ)≤1/2 := by
    rw [hBoth.2.2]
    exact (LocalZeroGainCoordinates.scheduled_local_residual_constant hA hK hdy hCut).trans (by norm_num)
  have h := physical_fitted_momentum_first_energy hk ha hr hr1 hU hsc hLip x₀ hmode
    F (congrFun hBoth.1) hBoth.2.1.le hSmall x hu Z
  dsimp only at h
  have hCard : (Fintype.card (Cube p):ℝ) ≤ 8*(Precision.n A K:ℝ) := by
    have e : (2^p:ℕ)^4=Precision.n A K := by unfold p Precision.n; rw [Precision.M₀_dyadic hdy]
    exact_mod_cast (card_cube_le p).trans_eq (congrArg (8*·) e)
  have hnq : (Precision.n A K:ℝ) ≤ q⁻¹ := by
    change (Precision.n A K:ℝ) ≤ (((Precision.n A K:ℝ)^K)⁻¹)⁻¹
    rw [inv_inv]
    have hn : 1≤Precision.n A K := by
      unfold Precision.n Precision.M₀
      exact Nat.one_le_pow 4 _ (Nat.one_le_pow A K (by omega))
    simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ)≤Precision.n A K by exact_mod_cast hn)
      (show 1≤K by omega)
  have hC : 32*r*(Fintype.card (Cube p):ℝ)≤C := by
    have he := mul_le_mul_of_nonneg_left (hCard.trans (mul_le_mul_of_nonneg_left hnq (by norm_num)))
      (show 0≤32*r by positivity)
    exact he.trans_eq (by dsimp only [C]; ring)
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hC ha.le),
    fun v=>(h.2.1 v).trans (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)),
    fun w=>(h.2.2 w).trans (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))⟩

end
end ColdStartV13.VisitLocalMomentumTableEnergy

#print axioms ColdStartV13.VisitLocalMomentumTableEnergy.physical_local_read_first_energy

#print axioms ColdStartV13.VisitLocalMomentumTableEnergy.gRate_l1_le
#print axioms ColdStartV13.VisitLocalMomentumTableEnergy.physical_fitted_momentum_first_energy

#print axioms ColdStartV13.VisitLocalMomentumTableEnergy.scheduled_fitted_momentum_first_energy
