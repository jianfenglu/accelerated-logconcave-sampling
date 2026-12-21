import ColdStartV13.V0808DirectT4ClockLowerNativeGrowth

/-! Uniform qualitative growth in the erased array, needed to justify
joint Fubini, not merely finiteness on each fixed side. The physical
variables, clock, and chosen inverse chart are unchanged. -/
namespace ColdStartV13.V0808MixedT4SignedJointGrowth
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped NNReal ContDiff
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift lift_isometry)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitNativeTraceRead (atom peek)
open ColdStartV13.VisitMovingGainScore (readL)
open ColdStartV13.V0808InitialHeldSideHaar (restore rootLift)
open ColdStartV13.VisitActualMixedArrayDensity (actual_mixed_observed_isometry)
open ColdStartV13.VisitStackPriceCalculus (Priced)
open ColdStartV13.VisitFreshRootHigher (Price)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808DirectT4ClockLowerRead (physical col spare chart read_norm)
open ColdStartV13.V0808DirectT4ClockLowerScoreCore (pull pull_norm transport)
open ColdStartV13.V0808DirectT4ClockLowerNativeGrowth (ℓ real_spare_score)
open ColdStartV13.V0808MixedT4NativeQ (w)
open ColdStartV13.ScheduledComparisonLaw (length length_pos)
open ColdStartV13.SourceScheduledFisher (scheduledPreNoise)
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "Z" => X×X
local notation "P" => Joint X
local notation "A" => ArraySpace m d
local notation "Y" => State d m

theorem uniform_erased {ι : Type*} (E : Y≃Y) (hE : ContDiff ℝ 3 E.symm)
    (hP : Priced E.symm) (j : Fin m) (b : ι→Fin m→ℝ)
    (hb : ∀ i,(lift (d:=d) (b i)).adjoint.comp (lift (b i))=ContinuousLinearMap.id ℝ X) :
    ∃ M : ℝ,0≤M ∧ ∀ (a : A) i,
      let K := M*(1+‖a‖)
      ContDiff ℝ 2 (physical E j (b i) a) ∧ ‖spare (d:=d) j (b i)‖≤K ∧
      ∀ z, ‖physical E j (b i) a z‖≤K*(1+‖z‖) ∧
        ‖fderiv ℝ (physical E j (b i) a) z‖≤K ∧
        ‖fderiv ℝ (fderiv ℝ (physical E j (b i) a)) z‖≤K := by
  obtain ⟨L,M,hP⟩ := hP
  let T : Z→L[ℝ]Y := (fst ℝ X X).prod ((rootLift j).comp (snd ℝ X X))
  let K₁ : NNReal := 2*(L*‖T‖₊)
  let K₂ : NNReal := 2*(L*0+M*‖T‖₊^2)+0*(L*‖T‖₊)^2
  let A₀ : ℝ := (K₁:ℝ)+(K₂:ℝ)+2*‖E.symm 0‖+2*‖atom (d:=d) j‖
  let B₀ : ℝ := A₀+2*L
  have hA₀ : 0≤A₀ := by dsimp only [A₀]; positivity
  have hB₀ : 0≤B₀ := by dsimp only [B₀]; positivity
  refine ⟨B₀,hB₀,fun a i=>?_⟩
  let B : ℝ := B₀*(1+‖a‖)
  let R : Z→Y := fun z=>restore j (a,z)
  let q₀ : Y := (0,a)
  have hR : R=fun z=>q₀+T z := by
    funext z
    change (z.1,a+rootLift j z.2)=(0+z.1,a+rootLift j z.2)
    rw [zero_add]
  have hR0 : R 0=q₀ := by
    rw [hR]
    change q₀+T (0:Z)=q₀
    rw [map_zero,add_zero]
  have hRC : ContDiff ℝ 3 R := hR ▸ contDiff_const.add T.contDiff
  have hRT (z : Z) : HasFDerivAt R T z := hR ▸ T.hasFDerivAt.const_add q₀
  have hRLip : LipschitzWith ‖T‖₊ R := by
    rw [hR]
    refine LipschitzWith.of_dist_le_mul (fun x y=>?_ )
    simpa only [dist_eq_norm,add_sub_add_left_eq_sub] using T.lipschitzWith.dist_le_mul x y
  have hPriceR : Price R ‖T‖₊ 0 := by
    refine ⟨fun z=>(hRT z).differentiableAt,hRLip,?_⟩
    rw [show fderiv ℝ R=fun _=>T from funext (fun z=>(hRT z).fderiv)]
    exact LipschitzWith.const _
  have hArc : ‖E.symm q₀‖≤‖E.symm 0‖+(L:ℝ)*‖a‖ := by
    have hLip := hP.lip.norm_sub_le q₀ 0
    have hq : ‖q₀-(0:Y)‖=‖a‖ := by simp [q₀,Prod.norm_def]
    rw [hq] at hLip
    have hSplit : ‖E.symm q₀‖≤‖E.symm q₀-E.symm 0‖+‖E.symm 0‖ := by
      simpa only [sub_add_cancel] using norm_add_le (E.symm q₀-E.symm 0) (E.symm 0)
    exact hSplit.trans (by linarith only [hLip])
  have hSum : (K₁:ℝ)+(K₂:ℝ)+2*‖E.symm q₀‖+2*‖atom (d:=d) j‖≤B := by
    dsimp only [B,B₀,A₀] at ⊢
    nlinarith only [hArc,mul_nonneg hA₀ (norm_nonneg a),L.coe_nonneg]
  have hB : 0≤B := by dsimp only [B]; positivity
  let Q := readL (d:=d) (b i)
  let r := physical E j (b i) a
  have hQ : ‖Q‖≤2 := read_norm (b i) (hb i)
  have hpR : Price r K₁ K₂ :=
    (Price.linear Q (L:=2) (by simpa only [NNReal.coe_ofNat] using hQ)).comp (hP.comp hPriceR)
  have hC : ContDiff ℝ 2 r := (Q.contDiff.comp (hE.comp hRC)).of_le (by norm_num)
  have hZ : ‖r 0‖≤2*‖E.symm q₀‖ := by
    change ‖Q (E.symm (R 0))‖≤_
    rw [hR0]
    exact (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))
  have hSp : ‖spare (d:=d) j (b i)‖≤2*‖atom (d:=d) j‖ :=
    (Q.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))
  refine ⟨hC,hSp.trans ?_,fun z=>?_⟩
  · linarith only [hSum,K₁.coe_nonneg,K₂.coe_nonneg,norm_nonneg (E.symm q₀)]
  have hLip : ‖r z-r 0‖≤(K₁:ℝ)*‖z‖ := by
    simpa only [sub_zero] using hpR.lip.norm_sub_le z 0
  have hFirst : ‖fderiv ℝ r z‖≤(K₁:ℝ) := (hpR.diff z).hasFDerivAt.le_of_lipschitz hpR.lip
  have hSecond : ‖fderiv ℝ (fderiv ℝ r) z‖≤(K₂:ℝ) :=
    V0808DirectT4ClockScoreChain.second_norm_of_first_lip r hC K₂ hpR.dlip z
  have h1B : (K₁:ℝ)≤B := by
    linarith only [hSum,K₂.coe_nonneg,norm_nonneg (E.symm q₀),norm_nonneg (atom (d:=d) j)]
  have h2B : (K₂:ℝ)≤B := by
    linarith only [hSum,K₁.coe_nonneg,norm_nonneg (E.symm q₀),norm_nonneg (atom (d:=d) j)]
  refine ⟨?_,hFirst.trans h1B,hSecond.trans h2B⟩
  have hB0 : 2*‖E.symm q₀‖≤B := by
    linarith only [hSum,K₁.coe_nonneg,K₂.coe_nonneg,norm_nonneg (atom (d:=d) j)]
  calc
    ‖r z‖ ≤ ‖r z-r 0‖+‖r 0‖ := by simpa only [sub_add_cancel] using norm_add_le (r z-r 0) (r 0)
    _ ≤ (K₁:ℝ)*‖z‖+2*‖E.symm q₀‖ := add_le_add hLip hZ
    _ ≤ B*‖z‖+B := add_le_add (mul_le_mul_of_nonneg_right h1B (norm_nonneg z)) hB0
    _ = B*(1+‖z‖) := by ring

private theorem poly_lift {B : ℝ} (hB : 0≤B) {n : ℕ} (u v : ℝ) (hu : 1≤u) (hv : 1≤v) :
    (1+B*u)^n*((B*u)+(B*u)^2+(B*u)^3)*v^n ≤
      ((1+B)^n*(B+B^2+B^3))*(u*v)^(n+3) := by
  have hu₀ : 0≤u := zero_le_one.trans hu
  have hv₀ : 0≤v := zero_le_one.trans hv
  have hA : (1+B*u)^n≤((1+B)*u)^n := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hP : (B*u)+(B*u)^2+(B*u)^3≤(B+B^2+B^3)*u^3 := by
    have h1 := pow_le_pow_right₀ hu (by decide : 1≤3)
    have h2 := pow_le_pow_right₀ hu (by decide : 2≤3)
    have q1 := mul_le_mul_of_nonneg_left h1 hB
    have q2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg B)
    rw [pow_one] at q1
    simp only [mul_pow]
    nlinarith only [q1,q2]
  have hM := mul_le_mul_of_nonneg_right (mul_le_mul hA hP (by positivity) (by positivity)) (pow_nonneg hv₀ n)
  refine hM.trans ?_
  rw [show (((1+B)*u)^n*((B+B^2+B^3)*u^3))*v^n =
        ((1+B)^n*(B+B^2+B^3))*(u^(n+3)*v^n) by simp only [mul_pow,pow_add]; ring,
      mul_pow]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hv (Nat.le_add_right n 3)) (pow_nonneg hu₀ _)) (by positivity)

/-- Uniform growth on all exact carried erased arrays and lower
precisions. In particular the polynomial exponent does not depend on
that array, so the same fresh-noise tape can be integrated. -/
theorem actual (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {E : D.Ambient≃D.Ambient} {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (he : D.Chart t E) :
    ∃ C : ℝ,0≤C ∧ ∃ n : ℕ,∀ (b : D.Erased),peek D.spare ((0:X),b)=0 →
      ∀ p≥10,∀ z : Z,
        ‖w D E t b p z‖≤C*((1+‖b‖)*(1+‖z‖))^n ∧
        ‖fderiv ℝ (w D E t b p) z‖≤C*((1+‖b‖)*(1+‖z‖))^n ∧
        ‖fderiv ℝ (fderiv ℝ (w D E t b p)) z‖≤C*((1+‖b‖)*(1+‖z‖))^n := by
  obtain ⟨_,hEi,hP⟩ := chart D.C ht D.root E he
  let cols := fun p : {p : ℝ // 10≤p}=>col D p.1
  have hi (p : {p : ℝ // 10≤p}) :
      (lift (d:=d) (cols p)).adjoint.comp (lift (cols p))=ContinuousLinearMap.id ℝ X :=
    actual_mixed_observed_isometry D.H D.nw D.C.p1 D.g₁ D.g₂ D.reduction
      (fun i=>(D.reduction_bounds i).1) (fun i=>(D.reduction_bounds i).2) p.2
  obtain ⟨B,hB,hRead⟩ := uniform_erased E hEi hP D.spare cols hi
  let μ := scheduledPreNoise D.C.frame D.depth D.ξ D.hist D.step
  let b₀ := length (D.hist D.step).1 (D.hist D.step).2
  let : IsProbabilityMeasure μ := inferInstance
  obtain ⟨M,hM,k,hL⟩ := V0808DirectT4ClockCanonicalPhase.actual μ (show 0<b₀ from length_pos _ _) hξ
  let C := M*((1+B)^k*(B+B^2+B^3))
  refine ⟨C,by dsimp only [C]; positivity,k+3,?_⟩
  intro b hb p hp z
  obtain ⟨hR,hS,hRG⟩ := hRead b ⟨p,hp⟩
  obtain ⟨hF,hFG⟩ := hL p hp
  let R := physical E D.spare (col D p) b
  let S := spare (d:=d) D.spare (col D p)
  have hB' : 0≤B*(1+‖b‖) := by positivity
  have h := transport (fderiv ℝ (ℓ D p)) R (pull S) hF hR k hM hB' hFG hRG
    ((pull_norm S).trans hS)
  rw [real_spare_score D hξ hpaths E ht he b hb hp]
  obtain ⟨h₀,h₁,h₂⟩ := h.2 z
  have hEq : M*(1+B*(1+‖b‖))^k*
      (B*(1+‖b‖)+(B*(1+‖b‖))^2+(B*(1+‖b‖))^3)*(1+‖z‖)^k ≤
      C*((1+‖b‖)*(1+‖z‖))^(k+3) := by
    have hu : (1:ℝ)≤1+‖b‖ := le_add_of_nonneg_right (norm_nonneg b)
    have hv : (1:ℝ)≤1+‖z‖ := le_add_of_nonneg_right (norm_nonneg z)
    have hLift := poly_lift (n:=k) hB (1+‖b‖) (1+‖z‖) hu hv
    dsimp only [C]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hLift hM
  exact ⟨h₀.trans hEq,h₁.trans hEq,h₂.trans hEq⟩

end
end ColdStartV13.V0808MixedT4SignedJointGrowth
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedJointGrowth.uniform_erased
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedJointGrowth.actual
