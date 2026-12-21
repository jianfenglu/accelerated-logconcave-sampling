import ColdStartV13.VisitChartContinuity
import ColdStartV13.VisitFixedGainContinuity
import ColdStartV13.VisitNativeAncestralDensity
namespace ColdStartV13.VisitAmbientGainPDE
open MeasureTheory ProbabilityTheory WithLp InnerProductSpace
open ColdStartV13.VisitMovingGainScore ColdStartV13.VisitFixedGainContinuity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitChartDivergence
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 780000

def mid {d : ℕ} (k : Joint (Space d)→ℝ) (z : Space d × Space d) :=
  Real.log (k (WithLp.toLp 2 z))
def vector {d n : ℕ} (k : Joint (Space d)→ℝ) (c v : Fin n→ℝ) (z : State d n) :=
  lift (d:=d) v (gradient (fun y => mid k (z.1,y)) ((lift c).adjoint z.2))
def full {d n : ℕ} (k : Joint (Space d)→ℝ) (c v : Fin n→ℝ) (z : State d n) : State d n :=
  (0,vector k c v z)
def raw {d n : ℕ} (k : Joint (Space d)→ℝ) (c : Fin n→ℝ) (z : State d n) :=
  pairDensity stdDensity z * k (readL c z)

theorem vector_diff {d n : ℕ} (k : Joint (Space d)→ℝ) (hk : ContDiff ℝ 2 k) (hpos : ∀ z,0<k z)
    (c v : Fin n→ℝ) : Differentiable ℝ (vector k c v) := by
  let P := ContinuousLinearMap.inr ℝ (Space d) (Space d)
  let T := (WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space d)).symm
  have hK : ContDiff ℝ 2 (mid k) := (hk.log (fun z => (hpos z).ne')).comp T.contDiff
  have hd (x y : Space d) : fderiv ℝ (fun u : Space d => mid k (x,u)) y =
      (fderiv ℝ (mid k) (x,y)).comp P :=
    ((hK.differentiable (by norm_num) _).hasFDerivAt.comp y (hasFDerivAt_prodMk_right _ _)).fderiv
  let H := fun z : Space d×Space d => gradient (fun y => mid k (z.1,y)) z.2
  let B := (ContinuousLinearMap.compL ℝ (Space d) (Space d×Space d) ℝ).flip P
  have he : H = (toDual ℝ (Space d)).symm ∘ B ∘ fderiv ℝ (mid k) := by
    funext z
    change (toDual ℝ (Space d)).symm (fderiv ℝ (fun u => mid k (z.1,u)) z.2) = _
    rw [hd]
    rfl
  have hH : ContDiff ℝ 1 H := he ▸
    (toDual ℝ (Space d)).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      (B.contDiff.comp (hK.fderiv_right (m:=1) (by norm_num)))
  have hh : ContDiff ℝ 1 (vector k c v) := (lift v).contDiff.comp
    (hH.comp (contDiff_fst.prodMk ((lift c).adjoint.contDiff.comp contDiff_snd)))
  exact hh.differentiable_one

theorem full_div {d n : ℕ} (B : State d n→ArraySpace n d) (hB : Differentiable ℝ B) (x : Space d) (A : ArraySpace n d) :
    div (fun z => ((0 : Space d),B z)) (x,A) = div (fun y => B (x,y)) A := by
  let P := ContinuousLinearMap.inr ℝ (Space d) (ArraySpace n d)
  have hF := (P.hasFDerivAt.comp (x,A) (hB _).hasFDerivAt).fderiv
  have hR := ((hB (x,A)).hasFDerivAt.comp A (hasFDerivAt_prodMk_right _ _)).fderiv
  change LinearMap.trace ℝ _ (fderiv ℝ (P ∘ B) (x,A)).toLinearMap =
    LinearMap.trace ℝ _ (fderiv ℝ (B ∘ (fun y => (x,y))) A).toLinearMap
  rw [hF,hR]
  exact LinearMap.trace_comp_comm' _ _

theorem log_std_fderiv {n d : ℕ} (A w : ArraySpace n d) :
    fderiv ℝ (fun y : ArraySpace n d => Real.log (stdDensity y)) A w = -⟪A,w⟫_ℝ := by
  let b : ℝ := ((Real.sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ (ArraySpace n d)
  have hb : 0 < b := by dsimp [b]; positivity
  have e : (fun y : ArraySpace n d => Real.log (stdDensity y)) = fun y => Real.log b + (-‖y‖^2/2) := by
    funext y
    change Real.log (b*Real.exp _) = _
    rw [Real.log_mul hb.ne' (Real.exp_pos _).ne',Real.log_exp]
  have hQ : HasFDerivAt (fun y : ArraySpace n d => -‖y‖^2/2) (-(innerSL ℝ A)) A := by
    convert ((hasStrictFDerivAt_norm_sq A).hasFDerivAt.const_mul (-(1/2:ℝ))) using 1
    · funext y; ring
    · ext y; simp [innerSL_apply_apply]
  rw [e,(hQ.const_add _).fderiv]
  rfl

theorem raw_jets {d n : ℕ} (k : Joint (Space d)→ℝ) (hk : ContDiff ℝ 2 k) (hp : ∀ y,0<k y) (c : Fin n→ℝ) :
    ContDiff ℝ 2 (raw k c) ∧ ∀ z,0<raw k c z :=
  ⟨(pairDensity_contDiff _ stdDensity_contDiff).mul (hk.comp (readL c).contDiff),
    fun z => mul_pos (mul_pos (stdDensity_pos z.1) (stdDensity_pos z.2)) (hp _)⟩
theorem input_spatial {d n : ℕ} (k : Joint (Space d)→ℝ) (hk : ContDiff ℝ 2 k) (hp : ∀ z,0<k z)
    (c : Fin n→ℝ) (x : Space d) (A w : ArraySpace n d) :
    fderiv ℝ (Real.log ∘ raw k c) (x,A) (0,w) =
      fderiv ℝ (fun Z => mid k (x,(lift c).adjoint Z)) A w - ⟪A,w⟫_ℝ := by
  let r := raw k c
  let H := fun Z : ArraySpace n d => mid k (x,(lift c).adjoint Z)
  have hR := (raw_jets k hk hp c).1.log (fun z => ((raw_jets k hk hp c).2 z).ne')
  have hC : ContDiff ℝ 2 H := (hk.log (fun z => (hp z).ne')).comp
    ((readL c).contDiff.comp (contDiff_const.prodMk contDiff_id))
  have he : (Real.log ∘ r) ∘ (fun Z => (x,Z)) = fun Z => Real.log (stdDensity x) + Real.log (stdDensity Z) + H Z := by
    funext Z
    unfold Function.comp r raw pairDensity
    rw [Real.log_mul (mul_pos (stdDensity_pos _) (stdDensity_pos _)).ne' (hp _).ne',
      Real.log_mul (stdDensity_pos _).ne' (stdDensity_pos _).ne']
    rfl
  have hD := ((hR.differentiable (by norm_num) (x,A)).hasFDerivAt.comp A (hasFDerivAt_prodMk_right _ _)).fderiv
  have hG := (stdDensity_contDiff (E:=ArraySpace n d)).log (fun z => (stdDensity_pos z).ne')
  have hL := (((hG.differentiable (by norm_num) A).hasFDerivAt.const_add (Real.log (stdDensity x))).add
    (hC.differentiable (by norm_num) A).hasFDerivAt).fderiv
  have h := congrArg (fun f : ArraySpace n d→ℝ => fderiv ℝ f A w) he
  change fderiv ℝ ((Real.log ∘ r) ∘ (fun Z => (x,Z))) A = _ at hD
  change fderiv ℝ (fun Z => Real.log (stdDensity x) + Real.log (stdDensity Z) + H Z) A = _ at hL
  change (fderiv ℝ ((Real.log ∘ r) ∘ (fun Z => (x,Z))) A) w = (fderiv ℝ (fun Z => Real.log (stdDensity x) + Real.log (stdDensity Z) + H Z) A) w at h
  rw [hD,hL] at h
  change fderiv ℝ (Real.log ∘ r) (x,A) (0,w) = fderiv ℝ (fun Z => Real.log (stdDensity Z)) A w + fderiv ℝ H A w at h
  rw [log_std_fderiv] at h
  exact h.trans (by ring)

theorem ambient_gain_strong {d n : ℕ} (k : Joint (Space d)→ℝ) (hk : ContDiff ℝ 2 k) (hp : ∀ z,0<k z)
    (c : ℝ→Fin n→ℝ) (v : Fin n→ℝ) (t : ℝ) (hv : ∀ i,HasDerivAt (fun s=>c s i) (v i) t)
    (ht : ∑ i,c t i*v i=0) (z : State d n) :
    HasDerivAt (fun s => Real.log (raw k (c s) z))
      (-div (full k (c t) v) z - fderiv ℝ (Real.log ∘ raw k (c t)) z (full k (c t) v z)) t := by
  obtain ⟨x,A⟩ := z
  let j := fun y : Space d => mid k (x,y)
  let T := (WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space d)).symm
  have hj : ContDiff ℝ 2 j := (hk.log (fun z => (hp z).ne')).comp
    (T.contDiff.comp (contDiff_const.prodMk contDiff_id))
  obtain ⟨_,_,hd⟩ := gain_pde_at j hj c v t hv ht A
  have hf := full_div (vector k (c t) v) (vector_diff k hk hp (c t) v) x A
  rw [show div (full k (c t) v) (x,A) = _ from hf]
  change HasDerivAt _ (-_ - fderiv ℝ (Real.log ∘ raw k (c t)) (x,A) (0,vector k (c t) v (x,A))) _
  rw [input_spatial k hk hp]
  have h := hd.const_add (Real.log (pairDensity stdDensity (x,A)))
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun s =>
    Real.log_mul (mul_pos (stdDensity_pos _) (stdDensity_pos _)).ne' (hp _).ne'))
theorem observed_gain_strong {d n : ℕ} (k : Joint (Space d)→ℝ) (hk : ContDiff ℝ 2 k) (hp : ∀ z,0<k z)
    (c : ℝ→Fin n→ℝ) (v : Fin n→ℝ) (t : ℝ) (hv : ∀ i,HasDerivAt (fun s=>c s i) (v i) t)
    (ht : ∑ i,c t i*v i=0) (C : State d n ≃ State d n) (hC : ContDiff ℝ 2 C) (hi : ContDiff ℝ 2 C.symm)
    (y : State d n) :
    let b := push C (full k (c t) v)
    let p := fun s => VisitChartContinuity.obs C (raw k (c s))
    HasDerivAt (fun s => Real.log (p s y)) (-div b y - fderiv ℝ (Real.log ∘ p t) y (b y)) t := by
  exact VisitChartContinuity.strong_continuity_in_observed_coordinates C hC hi _ ((differentiable_const _).prodMk
    (vector_diff k hk hp (c t) v)) _ t ((raw_jets k hk hp _).1.differentiable (by norm_num))
    (fun s => (raw_jets k hk hp _).2) (ambient_gain_strong k hk hp c v t hv ht) y
end
end ColdStartV13.VisitAmbientGainPDE
#print axioms ColdStartV13.VisitAmbientGainPDE.vector_diff
#print axioms ColdStartV13.VisitAmbientGainPDE.input_spatial

#print axioms ColdStartV13.VisitAmbientGainPDE.observed_gain_strong
