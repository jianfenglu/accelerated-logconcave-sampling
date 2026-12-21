import ColdStartV13.V0808InitialSideChartJets
import ColdStartV13.VisitGainTimeCanonicalMomentumWindow
import ColdStartV13.VisitStackAuxiliaryBPTransverseColumn

/-! Uniform polynomial jets of the actual spare score on a fixed
retained side. The precision-dependent observed column is a contraction;
the inverse full chart is fixed, so one bound works on the whole bracket. -/
namespace ColdStartV13.V0808MomentumRectangle
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped ContDiff NNReal
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitNativeBracketNormalization (fibreMap fibreLinear)
open ColdStartV13.VisitNativeTraceRead (atom)
open ColdStartV13.VisitSparePhysical (precisionGain observedColumn)
open private precisionGain_bounds column_geometry from ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitActualCanonicalPhaseLikelihood (canonical)
open ColdStartV13.VisitInitialRawMarkDerivative (vec rawZ)
open ColdStartV13.VisitStackFiniteJetEnvelope (Bounded)
open ColdStartV13.VisitStackPriceCalculus (Priced)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion spareCompletion_unit)
open ColdStartV13.VisitLiteralTimeVelocity (chartT)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "S" => State d (n+1)
local notation "Y" => X×X

def read (b : Fin (n+1)→ℝ) : S→L[ℝ]Y :=
  (fst ℝ _ _).prod ((lift (d:=d) b).adjoint.comp (snd ℝ _ _))

theorem read_bound (η : Fin n→ℝ) (hη : ∑i,(η i)^2≤1/128) {p:ℝ} (hp:10≤p) :
    let b := observedColumn (spareCompletion η) (Fin.last n) (precisionGain p)
    ‖read (d:=d) b‖≤1 := by
  intro b
  have hpos : 0<1-∑i,(η i)^2 := by linarith
  have hSp : 0<spareCompletion η (Fin.last n) := by
    simp only [spareCompletion,Fin.snoc_last,Real.sqrt_pos];exact hpos
  have hsq : (spareCompletion η (Fin.last n))^2=1-∑i,(η i)^2 := by
    simp only [spareCompletion,Fin.snoc_last,Real.sq_sqrt hpos.le]
  obtain ⟨hβ,hl,hh⟩ := precisionGain_bounds hp
  have hb : ∑i,(b i)^2=1 := (column_geometry _ _ _ (spareCompletion_unit η (by linarith))
    hSp (by rw [hsq]; linarith) hh hβ).2
  have hL : ‖(lift (d:=d) b).adjoint‖≤1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact VisitStackAuxiliaryBPTransverseColumn.lift_norm_one b hb.le
  apply opNorm_le_bound _ zero_le_one
  intro z
  rw [one_mul]
  change max ‖z.1‖ ‖(lift b).adjoint z.2‖≤_
  apply max_le (norm_fst_le _)
  exact (((lift b).adjoint.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans_eq (one_mul _))).trans (norm_snd_le _)

private theorem side_bounded (j : Fin (n+1)) (a : ArraySpace (n+1) d) (k : ℕ) :
    ContDiff ℝ ω (fibreMap j a) ∧ Bounded (fibreMap j a) k ∧
      LipschitzWith ‖fibreLinear (d:=d) j‖₊ (fibreMap j a) := by
  let T := fibreLinear (d:=d) j
  have eq : fibreMap j a=fun y=>T y+((0:X),a) := by
    funext y
    apply Prod.ext
    · rfl
    · exact add_comm a (atom j y.2).2
  rw [eq]
  refine ⟨T.contDiff.add contDiff_const,?_,?_⟩
  · obtain ⟨B,hB,b⟩ := VisitStackBoundedJetLinear.linear T k
    refine ⟨B,hB,?_⟩
    intro i hi hik z
    have e : (fun y=>T y+((0:X),a))=(T : Y→S)+(fun _=>((0:X),a)) := rfl
    rw [e,iteratedFDeriv_add T.contDiff contDiff_const,
      iteratedFDeriv_const_of_ne (by omega : i≠0),add_zero]
    exact b i hi hik z
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_add_right] using T.lipschitzWith.dist_le_mul x y

set_option maxHeartbeats 1000000 in
theorem actual (C : Data d) (P : Measure Y) [IsProbabilityMeasure P]
    {b ξ a v t : ℝ} (hb : 0<b) (hξ : 0<ξ) (ha : 10≤a) (ht : t∈Icc (0:ℝ) (1/2))
    (R : X→L[ℝ]ArraySpace (n+1) d) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (e : S≃S) (he : ∀z,e z=chartT C.frame C.p1 R (t,z))
    (η : Fin n→ℝ) (hη : ∑i,(η i)^2≤1/128) (w : ArraySpace (n+1) d) (k : ℕ) :
    let j := Fin.last n
    let B := fun p=>observedColumn (spareCompletion η) j (precisionGain p)
    let M := fun p z=>rawZ (canonical P b ξ p) p (B p) (e.symm (fibreMap j w z))
    ∃ D≥1,∀p∈Icc a v,ContDiff ℝ (k:WithTop ℕ∞) (M p) ∧
      ∀i≤k,∀z:Y,‖iteratedFDeriv ℝ i (M p) z‖≤D*(1+‖z‖)^(3*(k+1)+1) := by
  intro j B M
  have hs := V0808InitialSideChartJets.full C ht R hR e he k
  obtain ⟨_,hli⟩ := V0808InitialSideRectangle.full_price C ht R hR e he
  obtain ⟨L,_,ip⟩ := hli
  obtain ⟨hm,hbnd,hLip⟩ := side_bounded j w k
  let T := e.symm ∘ fibreMap j w
  have mT : ContDiff ℝ ω T := hs.2.1.comp hm
  have bT : Bounded T k := VisitStackFiniteJetEnvelope.comp _ _ hs.2.1 hm hs.2.2.2 hbnd
  let LL := L*‖fibreLinear (d:=d) j‖₊
  have lip : LipschitzWith LL T := ip.lip.comp hLip
  obtain ⟨Q,hQ,hQj⟩ := bT
  let K := 3*(k+1)+1
  let Z := 1+‖T 0‖+(LL:ℝ)
  have hZ : 1≤Z := by dsimp only [Z]; linarith [norm_nonneg (T 0),LL.coe_nonneg]
  have hG (x:Y) : 1+‖T x‖≤Z*(1+‖x‖) := by
    have hd := lip.dist_le_mul x 0
    rw [dist_zero_right] at hd
    have ht' := norm_sub_norm_le (T x) (T 0)
    rw [←dist_eq_norm] at ht'
    dsimp only [Z]
    have hLL : 0≤(LL:ℝ) := LL.coe_nonneg
    nlinarith only [hd,ht',norm_nonneg x,norm_nonneg (T 0),hLL,
      mul_nonneg (norm_nonneg (T 0)) (norm_nonneg x)]
  obtain ⟨A,hA,hF⟩ := VisitGainTimeCanonicalMomentumWindow.actual P hb hξ ha k
  let D := (k.factorial:ℝ)*A*Z^K*Q^k
  have hfac : 1≤(k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  refine ⟨D,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hfac hA) (one_le_pow₀ hZ)) (one_le_pow₀ hQ),?_⟩
  intro p hp
  let U := read (d:=d) (B p)
  let F := vec (canonical P b ξ p) p
  let G := F ∘ U
  have mF : ContDiff ℝ (k:WithTop ℕ∞) F := (hF p hp).1
  have mG : ContDiff ℝ (k:WithTop ℕ∞) G := mF.comp U.contDiff
  have u0 : ‖U‖≤1 := read_bound η hη (ha.trans hp.1)
  have cost (i:ℕ) (hi:i≤k) (y:S) : ‖iteratedFDeriv ℝ i G y‖≤A*(1+‖y‖)^K := by
    have hi' : (i:WithTop ℕ∞)≤(k:WithTop ℕ∞) := by exact_mod_cast hi
    rw [show G=F ∘ U from rfl,U.iteratedFDeriv_comp_right mF y hi']
    refine ((iteratedFDeriv ℝ i F (U y)).norm_compContinuousLinearMap_le _).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    have hUy : ‖U y‖≤‖y‖ := (U.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right u0 (norm_nonneg _)).trans_eq (one_mul _))
    have h0 := (hF p hp).2 i hi (U y)
    have hBase : 1+‖U y‖≤1+‖y‖ := add_le_add le_rfl hUy
    have h1 := pow_le_pow_left₀ (by positivity : 0≤1+‖U y‖) hBase K
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg U) u0)).trans
      (h0.trans (mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hA)))
  change ContDiff ℝ (k:WithTop ℕ∞) (G ∘ T) ∧ _
  refine ⟨mG.comp (mT.of_le (by simp)),?_⟩
  intro i hi x
  change ‖iteratedFDeriv ℝ i (G ∘ T) x‖≤_
  have hn : (i:WithTop ℕ∞)≤(k:WithTop ℕ∞) := by exact_mod_cast hi
  have hx (r : ℕ) (hr : r ≤ i) : ‖iteratedFDeriv ℝ r G (T x)‖≤A*Z^K*(1+‖x‖)^K := by
    have H := pow_le_pow_left₀ (by positivity : 0≤1+‖T x‖) (hG x) K
    rw [mul_pow] at H
    exact (cost r (hr.trans hi) _).trans ((mul_le_mul_of_nonneg_left H (zero_le_one.trans hA)).trans_eq (mul_assoc _ _ _).symm)
  have hT' (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ i) : ‖iteratedFDeriv ℝ r T x‖≤Q^r :=
    (hQj r hr (hr'.trans hi) x).trans (by simpa only [pow_one] using pow_le_pow_right₀ hQ hr)
  have h := norm_iteratedFDeriv_comp_le mG (mT.of_le (by simp)) hn x hx hT'
  have hf : (i.factorial:ℝ)≤k.factorial := by exact_mod_cast Nat.factorial_le hi
  exact h.trans ((mul_le_mul (mul_le_mul_of_nonneg_right hf (by positivity))
    (pow_le_pow_right₀ hQ hi) (by positivity) (by positivity)).trans_eq (by dsimp [D,K];ring))

#print axioms actual
end
end ColdStartV13.V0808MomentumRectangle
