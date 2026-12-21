import ColdStartV13.VisitFreshLiteralPair
import ColdStartV13.VisitLocalMomentumTableEnergy
import ColdStartV13.VisitLocalOutputTableEnergy
import ColdStartV13.VisitLocalActualRayEnvelope
import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.GaussianObservationTwo

/-! Thin exact D_A B leaf for the physical signed grid. The computations
below are the original preadjoint split, exact grid force centre/radius,
and the two signed fitted row derivative tests. They use the unchanged
cube Hessian and literal current G direction; no Gaussian law or
coefficient is changed. Keeping these declarations together avoids
importing unrelated fresh perturbed-score and tail modules. -/

namespace ColdStartV13.V0808GainGridBareDirectional.Core
open Set ContinuousLinearMap
open scoped ContDiff
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "B" => X×X
local notation "Y" => X×B

def gainRead (g₁ g₂ : ℝ) : B→L[ℝ]X :=
  g₁ • ContinuousLinearMap.fst ℝ X X+g₂ • ContinuousLinearMap.snd ℝ X X

def along (b₁ b₂ : ℝ) : X→L[ℝ]B :=
  (b₁ • ContinuousLinearMap.id ℝ X).prod (b₂ • ContinuousLinearMap.id ℝ X)

def preadjoint (r g₁ g₂ : ℝ) (Θ : B→B) (Q : X→X) (x Q₀ : X) (z : B) : Y :=
  let q := Q (x+r • gainRead g₁ g₂ (Θ z))
  (q-Q₀,r⁻¹ • (Θ z-z)+along g₁ g₂ q)

/-- Exact D_A of the actual arbitrary-grid-gain preadjoint, with
the handwritten radius cancellation before applying the tested norm. -/
theorem derivative (r g₁ g₂ : ℝ) (Θ : B→B) (Q : X→X) (x Q₀ : X) (z v : B)
    (hΘ : DifferentiableAt ℝ Θ z)
    (hQ : DifferentiableAt ℝ Q (x+r • gainRead g₁ g₂ (Θ z))) :
    let J := fderiv ℝ Θ z
    let H := fderiv ℝ Q (x+r • gainRead g₁ g₂ (Θ z))
    let q := H (r • gainRead g₁ g₂ (J v))
    fderiv ℝ (preadjoint r g₁ g₂ Θ Q x Q₀) z v =
      (q,r⁻¹ • (J v-v)+along g₁ g₂ q) := by
  intro J H q
  let S := r • gainRead (X:=X) g₁ g₂
  have hC₀ := (S.hasFDerivAt.comp z hΘ.hasFDerivAt).const_add x
  have hC : HasFDerivAt (fun w => x+r • gainRead g₁ g₂ (Θ w)) (S.comp J) z := by
    simpa only [Function.comp_apply,smul_apply,S,J] using hC₀
  have hq := hQ.hasFDerivAt.comp z hC
  have hL := hq.sub_const Q₀
  have hR := ((hΘ.hasFDerivAt.sub (hasFDerivAt_id z)).const_smul r⁻¹).add
    ((along g₁ g₂).hasFDerivAt.comp z hq)
  exact congrArg (fun w : B→L[ℝ]Y=>w v) (hL.prodMk hR).fderiv

/-- This is the literal testing split used by the manuscript. At any
actual signed gain the fresh price is separate, but the only new
first derivative-cost leaf is H_out on the carried energy vector. -/
theorem tested_split (r g₁ g₂ b₁ b₂ : ℝ) (Θ : B→B) (Q : X→X) (x Q₀ : X) (z w : B)
    (hΘ : DifferentiableAt ℝ Θ z)
    (hQ : DifferentiableAt ℝ Q (x+r • gainRead g₁ g₂ (Θ z))) (u : X)
    (hw : w=along b₁ b₂ u) :
    let J := fderiv ℝ Θ z
    let H := fderiv ℝ Q (x+r • gainRead g₁ g₂ (Θ z))
    let E := J w-w
    let q := (r*(g₁*b₁+g₂*b₂)) • H u + H (r • gainRead g₁ g₂ E)
    fderiv ℝ (preadjoint r g₁ g₂ Θ Q x Q₀) z w=
      (q,r⁻¹ • E+along g₁ g₂ q) := by
  intro J H E q
  have hE : J w=w+E := by dsimp only [E]; abel
  have hG : gainRead g₁ g₂ w=(g₁*b₁+g₂*b₂) • u := by
    rw [hw]
    change g₁ • (b₁ • u)+g₂ • (b₂ • u)=_
    rw [smul_smul,smul_smul,add_smul]
  have hq : H (r • gainRead g₁ g₂ (J w))=q := by
    rw [hE,map_add,hG,smul_add,map_add,smul_smul,map_smul]
  exact (derivative r g₁ g₂ Θ Q x Q₀ z w hΘ hQ).trans
    (congrArg (fun a : X=>(a,r⁻¹ • E+along g₁ g₂ a)) hq)

/-- Quantitative arbitrary-gain preadjoint after the actual Hstar
leaf has been placed on u. The radius lost in the price is exactly
cancelled by the tested fixed-center displacement. -/
theorem tested_bound {r a b : ℝ} (hr : 0<r) (hr₁ : r≤1) (_ha : 0≤a) (ha₁ : a≤1) (hb : 0≤b)
    (g₁ g₂ b₁ b₂ : ℝ) (hg₁ : |g₁|≤1) (hg₂ : |g₂|≤1)
    (hb₁ : |b₁|≤1) (hb₂ : |b₂|≤1)
    (Θ : B→B) (Q : X→X) (x Q₀ : X) (z : B) (u : X)
    (hΘ : DifferentiableAt ℝ Θ z)
    (hQ : DifferentiableAt ℝ Q (x+r • gainRead g₁ g₂ (Θ z))) :
    let w := along b₁ b₂ u
    let H := fderiv ℝ Q (x+r • gainRead g₁ g₂ (Θ z))
    ‖H‖≤a → ‖H u‖≤b → ‖fderiv ℝ Θ z w-w‖≤r*b →
    ‖fderiv ℝ (preadjoint r g₁ g₂ Θ Q x Q₀) z w‖≤5*b := by
  intro w H hH hHu hJ
  let E := fderiv ℝ Θ z w-w
  let q := (r*(g₁*b₁+g₂*b₂)) • H u + H (r • gainRead g₁ g₂ E)
  have hg (v : B) : ‖gainRead g₁ g₂ v‖≤2*‖v‖ := by
    change ‖g₁ • v.1+g₂ • v.2‖≤_
    calc
      _ ≤ ‖g₁ • v.1‖+‖g₂ • v.2‖ := norm_add_le _ _
      _ = |g₁| * ‖v.1‖+|g₂| * ‖v.2‖ := by simp only [norm_smul,Real.norm_eq_abs]
      _ ≤ 1*‖v‖+1*‖v‖ := add_le_add
        (mul_le_mul hg₁ (norm_fst_le v) (norm_nonneg _) zero_le_one)
        (mul_le_mul hg₂ (norm_snd_le v) (norm_nonneg _) zero_le_one)
      _ = _ := by ring
  have hc : |g₁*b₁+g₂*b₂|≤2 := calc
    _ ≤ |g₁*b₁|+|g₂*b₂| := abs_add_le _ _
    _ = |g₁| * |b₁|+|g₂| * |b₂| := by simp only [abs_mul]
    _ ≤ 1*1+1*1 := add_le_add
      (mul_le_mul hg₁ hb₁ (abs_nonneg _) zero_le_one)
      (mul_le_mul hg₂ hb₂ (abs_nonneg _) zero_le_one)
    _ = _ := by norm_num
  have hq₁ : ‖(r*(g₁*b₁+g₂*b₂)) • H u‖≤2*b := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hr]
    exact mul_le_mul (by nlinarith [mul_le_mul hr₁ hc (abs_nonneg _) zero_le_one])
      hHu (norm_nonneg _) (by norm_num)
  have hq₂ : ‖H (r • gainRead g₁ g₂ E)‖≤2*b := calc
    _ ≤ ‖H‖*‖r • gainRead g₁ g₂ E‖ := H.le_opNorm _
    _ ≤ 1*‖r • gainRead g₁ g₂ E‖ :=
      mul_le_mul_of_nonneg_right (hH.trans ha₁) (norm_nonneg _)
    _ = r*‖gainRead g₁ g₂ E‖ := by rw [one_mul,norm_smul,Real.norm_of_nonneg hr.le]
    _ ≤ 1*(2*‖E‖) := mul_le_mul hr₁ (hg E) (norm_nonneg _) zero_le_one
    _ = 2*‖E‖ := one_mul _
    _ ≤ 2*b := mul_le_mul_of_nonneg_left
      (hJ.trans (mul_le_of_le_one_left hb hr₁)) (by norm_num)
  have hq : ‖q‖≤4*b := (norm_add_le _ _).trans ((add_le_add hq₁ hq₂).trans_eq (by ring))
  have hp : ‖r⁻¹ • E‖≤b := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact (mul_le_mul_of_nonneg_left hJ (inv_nonneg.mpr hr.le)).trans_eq (by field_simp)
  have hAlong : ‖along g₁ g₂ q‖≤‖q‖ := by
    change ‖(g₁ • q,g₂ • q)‖≤_
    rw [Prod.norm_def,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (mul_le_of_le_one_left (norm_nonneg _) hg₁)
      (mul_le_of_le_one_left (norm_nonneg _) hg₂)
  rw [tested_split r g₁ g₂ b₁ b₂ Θ Q x Q₀ z w hΘ hQ u rfl,Prod.norm_def]
  exact max_le (hq.trans (by linarith))
    ((norm_add_le _ _).trans ((add_le_add hp (hAlong.trans hq)).trans_eq (by ring)))

end
end ColdStartV13.V0808GainGridBareDirectional.Core

namespace ColdStartV13.V0808GainGridBareDirectional.Force
open Set Finset MeasureTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshLocalRows
open ColdStartV13.VisitLocalOutputTableEnergy ColdStartV13.VisitLocalMomentumTableEnergy
open ColdStartV13.GaussianObservationTwo ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.LocalOutputClockEnergy
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.VisitCoefficients
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ComparisonTableBounds ColdStartV13.GainActualForwardClock
open ColdStartV13.GaussianConvolution
open private psize from ColdStartV13.VisitCoefficients
open private actual_spatial_force_adjoint_eq from ColdStartV13.VisitLocalOutputTableEnergy
open scoped ContDiff BigOperators
noncomputable section
variable {d p : ℕ} {q L r : ℝ}
local notation "X" => Space d

def outputCentre (F : Frame p q L X) (hr : 0<r) (hr1 : r≤1)
    (x : X) (z : X×X) (j : Cube p) : X :=
  let Θ := z+correction F hr hr1 (boxNode j) x z
  x+(r*tAt p (q^2) j) • Θ.1+(r*θAt p (q^2) L j) • Θ.2

/-- The actual arbitrary signed auxiliary output at every original
cube node is exactly its solved table row, for every (x,W,G),
not only for tape samples or the special zero-angle terminal ray. -/
theorem centre (F : Frame p q L X) (hr : 0<r) (hr1 : r≤1)
    (x : X) (z : X×X) (j : Cube p) :
    outputCentre F hr hr1 x z j=F.localSolve r hr hr1 x z.1 z.2 j := by
  unfold outputCentre
  rw [F.localSolve_eq]
  simp only [correction,boxNode,pairWeights,Prod.fst_add,Prod.snd_add,localRight,localMatrix,coefficient,psize,
    smul_add,Finset.smul_sum,smul_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    add_smul,Finset.sum_add_distrib]
  abel

private theorem local_noise_scale (g h : ℝ) : noiseScale g h=radial g h := by
  unfold noiseScale gainNorm radial
  rw [Real.sq_sqrt (add_nonneg (sq_nonneg g) (sq_nonneg h))]
  congr 1
  ring

theorem radius (_F : Frame p q L X) (j : Cube p) :
    r*noiseScale (tAt p (q^2) j) (θAt p (q^2) L j)=r*scale p (q^2) L j := by
  rw [local_noise_scale,scale]

/-- On the literal auxiliary grid, the output force derivative is
already paid by the actual cube price, so no new completion point
or conditional distribution is needed for this term. -/
theorem force_test {U : X→ℝ} {κ a : ℝ} (hk : 1≤κ) (ha : 0<a)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀ x,U x₀≤U x)
    (F : Frame p q L X) (hr : 0<r) (hr1 : r≤1) (x : X) (z : X×X) (j : Cube p) (v : X) :
    let μ := gibbs (scaledPotential U a)
    let ρ := r*noiseScale (tAt p (q^2) j) (θAt p (q^2) L j)
    let J := fderiv ℝ (meanForce μ (scaledPotential U a) ρ) (outputCentre F hr hr1 x z j)
    ‖J v‖^2≤a*tableEnergy μ F hr hr1 x (WithLp.toLp 2 z) v := by
  intro μ ρ J
  let rj := r*scale p (q^2) L j
  let xj := F.localSolve r hr hr1 x z.1 z.2 j
  have hrj : 0<rj := mul_pos hr (scale_bounds (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor j).1
  have hrj₁ : rj≤1 := (mul_le_of_le_one_right hr.le
    (scale_bounds (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor j).2).trans hr1
  have hJ : J=fderiv ℝ (meanForce μ (scaledPotential U a) rj) xj := by
    dsimp only [J,ρ,rj,xj]
    rw [radius F j,centre F hr hr1 x z j]
  have h := actual_meanForce_adjoint_energy hk ha hrj hrj₁ hU hsc hLip x₀ hmode xj v
  change ‖(fderiv ℝ (meanForce μ (scaledPotential U a) rj) xj).adjoint v‖^2≤
    a*smoothHessian μ rj xj v v at h
  rw [actual_spatial_force_adjoint_eq hk ha hrj hU hsc hLip x₀ hmode xj] at h
  rw [hJ]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ ha.le)
  unfold tableEnergy
  exact single_le_sum (fun k _=>by
    have hs := scale_bounds (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor k
    have hCurv := (v13_normalized_posterior_curvature hk ha (mul_pos hr hs.1)
      ((mul_le_of_le_one_right hr.le hs.2).trans hr1) hsc (hU.differentiable one_ne_zero)
      hLip x₀ hmode).2.1 (localFibreY F hr hr1 x (WithLp.toLp 2 z) k) v
    have hKa : 0≤κ+a := add_nonneg ((by norm_num : (0:ℝ)≤1).trans hk) ha.le
    exact (mul_nonneg (div_nonneg ha.le hKa) (sq_nonneg ‖v‖)).trans hCurv.1)
    (Finset.mem_univ j)

end
end ColdStartV13.V0808GainGridBareDirectional.Force

namespace ColdStartV13.V0808GainGridBareDirectional.Move
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitGrid ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshLocalRows
open ColdStartV13.VisitLocalMomentumTableEnergy ColdStartV13.LocalZeroGainCoordinates
open ColdStartV13.VisitLocalOutputTableEnergy
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.ClockTableHessian
open ColdStartV13.LocalZeroGainBlock ColdStartV13.SmoothGibbsCurvature
open scoped ContDiff BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "M" => Marks X

/-- Both actual auxiliary pair correction rows tested in the only
input direction left by coefficient motion. This is the true
same-state cube Hessian price and the protected physical radius. -/
theorem current {A K s : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : X→ℝ} {κ r : ℝ} (hk : 1≤κ) (hr : 0<r) (hr₁ : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀ x,U x₀≤U x)
    (x : X) (u : Times) (z : B) (v : X) :
    let p := s*A
    let a := Precision.a A K
    let q := Precision.q A K
    let _L := (Precision.bits A K s:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hA hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let Θ := fun w : B=>w+correction F hr hr₁ u x w
    let H := tableEnergy μ F hr hr₁ x (WithLp.toLp 2 z)
    DifferentiableAt ℝ Θ z ∧
      ‖fderiv ℝ Θ z (0,v)-(0,v)‖ ≤ r*(4*rowBound p q)*Real.sqrt (a*H v) := by
  intro p a q L F μ Θ H
  let w := pairWeights p r q L u
  let I := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  let Q := fun b (z : M)=>∑ j,w b j • localFibreQ F hr hr₁ x z j
  have hJ := scheduled_row_inputs hA hK hdy hCut
  have hw := pair_weights_le hr hr₁ F.q_pos F.q_ceil F.L_floor hJ.2.2.2.2.1 hJ.2.2.2.2.2.1 u
  have ha : 0<a := Precision.a_pos (by omega)
  have hBoth : F.force=(fun t=>meanForce μ (scaledPotential U a) t) ∧
      (F.lip:ℝ)=a ∧ (F.localBound:ℝ)=rowBound p q := by
    unfold F ScheduledComparisonLaw.posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hA hK hdy hCut=hD
    rcases hD with ⟨_,_,_,_,_,_,_⟩
    exact ⟨rfl,rfl,rfl⟩
  have hSmall : a*(F.localBound:ℝ)≤1/2 := by
    rw [hBoth.2.2]
    exact (scheduled_local_residual_constant hA hK hdy hCut).trans (by norm_num)
  have hF (t : ℝ) (ht : 0<t) (_ : t≤1) : ContDiff ℝ 1 (F.force t) := by
    rw [hBoth.1]
    exact actual_physical_force_smooth hk ha hU hsc hLip x₀ hmode t ht 1
  have hTo : ContDiff ℝ 1 (fun z : M=>(x,z.ofLp)) :=
    contDiff_const.prodMk (WithLp.prodContinuousLinearEquiv 2 ℝ X X).contDiff
  have hQ (b : Bool) : ContDiff ℝ 1 (Q b) := by
    change ContDiff ℝ 1 (fun z : M=>∑ j : Cube p,w b j • localFibreQ F hr hr₁ x z j)
    exact ContDiff.sum (s:=Finset.univ) (f:=fun j (z : M)=>w b j • localFibreQ F hr hr₁ x z j)
      (fun j _=>((actualForce_contDiff F hr hr₁ hF one_ne_zero j).comp hTo).const_smul (w b j))
  have he : Θ=fun w : B=>w+(Q false (I w),Q true (I w)) := rfl
  have hΘ : DifferentiableAt ℝ Θ z := by
    rw [he]
    exact differentiableAt_id.add ((((hQ false).differentiable one_ne_zero _).comp z I.differentiableAt).prodMk
      (((hQ true).differentiable one_ne_zero _).comp z I.differentiableAt))
  refine ⟨hΘ,?_⟩
  have hD (b : Bool) : ‖fderiv ℝ (Q b) (I z) (I (0,v))‖≤
      r*(4*rowBound p q)*Real.sqrt (a*H v) := by
    have h := (physical_local_read_first_energy hk ha hr hr₁ hU hsc hLip x₀ hmode F
      (congrFun hBoth.1) hBoth.2.1.le hSmall x (w b) (I z)).2.1 (I (0,v))
    have hZ : H 0=0 := by simp [H,tableEnergy,smoothHessian]
    change _≤(4*r*(∑j,|w b j|))*Real.sqrt (a*(H 0+H v)) at h
    rw [hZ,zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (by rw [show r*(4*rowBound p q)=4*r*rowBound p q by ring]
          exact mul_le_mul_of_nonneg_left (hw b) (by positivity))
      (Real.sqrt_nonneg _))
  have hL := (((hQ false).differentiable one_ne_zero _).hasFDerivAt.comp z I.hasFDerivAt).prodMk
    (((hQ true).differentiable one_ne_zero _).hasFDerivAt.comp z I.hasFDerivAt)
  have hK := ((hasFDerivAt_id (𝕜:=ℝ) z).add hL).fderiv
  have hFun : Θ=(id+fun w : B=>((Q false ∘ I) w,(Q true ∘ I) w)) := by
    funext w
    exact congrFun he w
  rw [hFun,hK]
  simp only [_root_.add_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply,add_sub_cancel_left,Prod.norm_def]
  exact max_le (hD false) (hD true)
end
end ColdStartV13.V0808GainGridBareDirectional.Move

namespace ColdStartV13.V0808GainGridBareDirectional
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshLocalRows
open ColdStartV13.V0808GainGridBareDirectional.Core ColdStartV13.V0808GainGridBareDirectional.Force
open ColdStartV13.VisitLocalOutputTableEnergy
open ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.ComparisonTableBounds ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.GaussianObservationTwo
open ColdStartV13.GainActualForwardClock
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X

theorem fitted (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1)
    (u : Times) (x : X) (z : B) (v : X) :
    let Θ := fun w : B=>w+correction C.frame hr hr₁ u x w
    let E := tableEnergy (gibbs (scaledPotential C.U C.a)) C.frame hr hr₁ x (WithLp.toLp 2 z) v
    DifferentiableAt ℝ Θ z ∧
      ‖fderiv ℝ Θ z (0,v)-(0,v)‖≤r*(4*rowBound C.p C.q)*Real.sqrt (C.a*E) := by
  have hA : 90≤C.A := by have := C.hA; omega
  exact ColdStartV13.V0808GainGridBareDirectional.Move.current hA C.k16 rfl C.cut C.hk hr hr₁ C.hU C.hsc
    C.hlip C.x₀ C.hmode x u z v

/-- Direct fitted material derivative at a true cube-node
auxiliary gain, using only the Hessian table already charged by Ω. -/
theorem actual (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1)
    (j : Cube C.p) (x : X) (z : B) (v : X) :
    let a := C.a
    let μ := gibbs (scaledPotential C.U a)
    let g₁ := tAt C.p (C.q^2) j
    let g₂ := θAt C.p (C.q^2) C.L j
    let Θ := fun w : B=>w+correction C.frame hr hr₁ (boxNode j) x w
    let Q := meanForce μ (scaledPotential C.U a) (r*noiseScale g₁ g₂)
    let Q₀ := meanForce μ (scaledPotential C.U a) r x
    let E := tableEnergy μ C.frame hr hr₁ x (WithLp.toLp 2 z) v
    ‖fderiv ℝ (preadjoint r g₁ g₂ Θ Q x Q₀) z (0,v)‖ ≤
      5*(1+4*rowBound C.p C.q)*Real.sqrt (a*E) := by
  intro a μ g₁ g₂ Θ Q Q₀ E
  let K := 1+4*rowBound C.p C.q
  let B₀ := K*Real.sqrt (C.a*E)
  have hK : 1≤K := le_add_of_nonneg_right (by unfold rowBound; positivity)
  have hK' : 4*rowBound C.p C.q≤K := le_add_of_nonneg_left zero_le_one
  have hB : 0≤B₀:=mul_nonneg (zero_le_one.trans hK) (Real.sqrt_nonneg _)
  have hρ := scale_bounds (sq_pos_of_pos C.frame.q_pos) C.frame.q_ceil C.frame.L_floor j
  have hR : r*noiseScale g₁ g₂=r*scale C.p (C.q^2) C.L j := radius C.frame j
  have hrho : 0<r*noiseScale g₁ g₂ := by rw [hR]; exact mul_pos hr hρ.1
  have hrho₁ : r*noiseScale g₁ g₂≤1 := by
    rw [hR]
    exact (mul_le_of_le_one_right hr.le hρ.2).trans hr₁
  have hrad := (geometry (sq_pos_of_pos C.frame.q_pos) C.frame.q_ceil C.frame.L_floor j).radial_bounds.1
  have hs₁ : |g₁|≤1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    (by rw [sq_abs]; change (scale C.p (C.q^2) C.L j)^2=1-g₁^2-g₂^2 at hrad
        nlinarith [sq_nonneg g₂,sq_nonneg (scale C.p (C.q^2) C.L j)])
  have hs₂ : |g₂|≤1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    (by rw [sq_abs]; change (scale C.p (C.q^2) C.L j)^2=1-g₁^2-g₂^2 at hrad
        nlinarith [sq_nonneg g₁,sq_nonneg (scale C.p (C.q^2) C.L j)])
  have hΘ := fitted C hr hr₁ (boxNode j) x z v
  let y := x+r • gainRead g₁ g₂ (Θ z)
  have hQ : DifferentiableAt ℝ Q y :=
    (ClockTableHessian.actual_physical_force_smooth C.hk C.pars.1 C.hU C.hsc
      C.hlip C.x₀ C.hmode _ hrho 1).differentiable one_ne_zero y
  have hL := actual_meanForce_lipschitz C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode _ hrho hrho₁
  have hQ₁ : ‖fderiv ℝ Q y‖≤C.a := hQ.hasFDerivAt.le_of_lipschitz hL
  have hy : y=ColdStartV13.V0808GainGridBareDirectional.Force.outputCentre C.frame hr hr₁ x z j := by
    change x+r • (g₁ • (Θ z).1+g₂ • (Θ z).2)=x+(r*g₁) • (Θ z).1+(r*g₂) • (Θ z).2
    rw [smul_add,smul_smul,smul_smul]
    abel
  have hSQ : ‖fderiv ℝ Q y v‖^2≤C.a*E := by
    rw [hy]
    exact force_test C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode C.frame hr hr₁ x z j v
  have hE : 0≤C.a*E := (sq_nonneg _).trans hSQ
  have hQv : ‖fderiv ℝ Q y v‖≤B₀ := by
    have hs : ‖fderiv ℝ Q y v‖≤Real.sqrt (C.a*E) :=
      (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by rwa [Real.sq_sqrt hE])
    exact hs.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg (C.a*E)))
  have hw : along 0 1 v=((0:X),v) := Prod.ext (zero_smul ℝ v) (one_smul ℝ v)
  have hΘv : ‖fderiv ℝ Θ z (along 0 1 v)-along 0 1 v‖≤r*B₀ := by
    rw [hw]
    refine hΘ.2.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK' (Real.sqrt_nonneg _)) hr.le
  have h := tested_bound hr hr₁ C.pars.1.le C.pars.2.1 hB g₁ g₂ 0 1 hs₁ hs₂
    (by norm_num) (by norm_num) Θ Q x Q₀ z v hΘ.1 hQ hQ₁ hQv hΘv
  simpa only [hw,B₀,mul_assoc] using h

end
end ColdStartV13.V0808GainGridBareDirectional
