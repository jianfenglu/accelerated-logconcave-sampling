import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808CanonicalOldLikelihood
import ColdStartV13.V0808MomentumRectangle
import ColdStartV13.VisitTerminalSameDensityTame
import ColdStartV13.VisitActualNativeMomentumEnergy

/-! Precision-uniform spatial jets on the exact selected compact gain
side. Only the true unaltered E inverse and finite spatial bounds are
used; there is no dependence on an initial-time chart. -/
namespace ColdStartV13.V0808GainMomentumRectangle
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped ContDiff NNReal
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitNativeBracketNormalization (fibreMap fibreLinear)
open ColdStartV13.VisitNativeTraceRead (atom)
open ColdStartV13.VisitSparePhysical (precisionGain observedColumn)
open private precisionGain_bounds column_geometry from ColdStartV13.VisitSparePhysical
open ColdStartV13.V0808CanonicalOldLikelihood (canonical)
open ColdStartV13.VisitInitialRawMarkDerivative (vec rawZ)
open ColdStartV13.VisitStackFiniteJetEnvelope (Bounded)
open ColdStartV13.VisitStackPriceCalculus (Priced)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion spareCompletion_unit)
open ColdStartV13.VisitTerminalAllNodeFiniteJets (FiniteJet)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.V0808MomentumRectangle (read read_bound)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "S" => State d (n+1)
local notation "Y" => X×X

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
theorem observed (P : Measure Y) [IsProbabilityMeasure P]
    {b ξ a v : ℝ} (hb : 0<b) (hξ : 0<ξ) (ha : 10≤a)
    (e : S≃S) (hI : ∀i,FiniteJet i (e.symm : S→S))
    (η : Fin n→ℝ) (hη : ∑i,(η i)^2≤1/128) (w : ArraySpace (n+1) d) (k : ℕ) :
    let j := Fin.last n
    let B := fun p=>observedColumn (spareCompletion η) j (precisionGain p)
    let M := fun p z=>observedMark (canonical P b ξ p) p (B p) e (fibreMap j w z)
    ∃ D≥1,∀p∈Icc a v,ContDiff ℝ (k:WithTop ℕ∞) (M p) ∧
      ∀i≤k,∀z:Y,‖iteratedFDeriv ℝ i (M p) z‖≤D*(1+‖z‖)^(3*(k+1)+1) := by
  intro j B M
  have hs := hI k
  obtain ⟨L,_,hLi⟩ := VisitTerminalSameDensityTame.priced (e.symm:S→S) (hI 2)
  obtain ⟨hm,hbnd,hLip⟩ := side_bounded j w k
  let T := e.symm ∘ fibreMap j w
  have mT : ContDiff ℝ ω T := hs.1.comp hm
  have bT : Bounded T k := VisitStackFiniteJetEnvelope.comp _ _ hs.1 hm hs.2 hbnd
  let LL := L*‖fibreLinear (d:=d) j‖₊
  have lip : LipschitzWith LL T := hLi.lip.comp hLip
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

/-- A chart-defined conditional log uses the physical spare coefficient.
It is fixed for spatial derivatives, so its actual |spare|≤1 transfers
the same full uniform estimate without an unproved additional jet. -/
theorem relative (P : Measure Y) [IsProbabilityMeasure P]
    {b ξ a v : ℝ} (hb : 0<b) (hξ : 0<ξ) (ha : 10≤a)
    (e : S≃S) (hI : ∀i,FiniteJet i (e.symm : S→S))
    (η : Fin n→ℝ) (hη : ∑i,(η i)^2≤1/128) (w : ArraySpace (n+1) d) (k : ℕ)
    (L : ℝ→Y→ℝ) (γ : ℝ→ℝ) (hγ : ∀p∈Icc a v,|γ p|≤1)
    (hRead : ∀p∈Icc a v,
      let j := Fin.last n
      let B := observedColumn (spareCompletion η) j (precisionGain p)
      momScore (L p)=fun z=>γ p • observedMark (canonical P b ξ p) p B e (fibreMap j w z)) :
    ∃ D≥1,∀p∈Icc a v,ContDiff ℝ (k:WithTop ℕ∞) (momScore (L p)) ∧
      ∀i≤k,∀z:Y,‖iteratedFDeriv ℝ i (momScore (L p)) z‖≤D*(1+‖z‖)^(3*(k+1)+1) := by
  obtain ⟨D,hD,h⟩ := observed P hb hξ ha e hI η hη w k
  refine ⟨D,hD,fun p hp=>?_⟩
  obtain ⟨hC,hJ⟩ := h p hp
  rw [hRead p hp]
  refine ⟨hC.const_smul _,?_⟩
  intro i hi z
  have hi' : (i:WithTop ℕ∞)≤(k:WithTop ℕ∞) := by exact_mod_cast hi
  rw [iteratedFDeriv_const_smul_apply' (a:=γ p) ((hC.of_le hi').contDiffAt),norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hγ p hp)).trans (hJ i hi z)

end
end ColdStartV13.V0808GainMomentumRectangle

#assert_standard_axioms ColdStartV13.V0808GainMomentumRectangle.observed
#assert_standard_axioms ColdStartV13.V0808GainMomentumRectangle.relative
#print axioms ColdStartV13.V0808GainMomentumRectangle.observed
#print axioms ColdStartV13.V0808GainMomentumRectangle.relative
