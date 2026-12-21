import ColdStartV13.V0808InitialHeldScheduledCEFace
import ColdStartV13.V0808InitialHeldSideCore
import ColdStartV13.V0808InitialPositionSelectedChart
import ColdStartV13.VisitActualMixedArrayDensity
import ColdStartV13.V0808DirectT4ClockScoreChain

/-! Exact read of the original padded observed array with the derivative
Lipschitz price of the literal inverse root chart. -/
namespace ColdStartV13.V0808DirectT4ClockLowerRead
open Set ContinuousLinearMap
open scoped NNReal ContDiff
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift lift_isometry)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitSparePhysical (basis basis_unit observedColumn precisionGain)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitNativeTraceRead (atom)
open ColdStartV13.VisitMovingGainScore (readL)
open ColdStartV13.V0808InitialHeldSideHaar (restore rootLift)
open ColdStartV13.VisitActualMixedArrayDensity (actual_mixed_observed_isometry)
open ColdStartV13.VisitRootMomentumInverse (actual_initial_momentum_diffeomorphism_three_price initialMomentumAt)
open ColdStartV13.VisitFullArrayChart (replaceRow rowEquiv)
open ColdStartV13.VisitStackPriceCalculus (Priced)
open ColdStartV13.VisitFreshRootHigher (Price)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "Z" => X × X
local notation "P" => Joint X
local notation "A" => ArraySpace m d
local notation "Y" => State d m

def physical (E : Y≃Y) (j : Fin m) (b : Fin m→ℝ) (a : A) (z : Z) : P :=
  readL b (E.symm (restore j (a,z)))

def spare (j : Fin m) (b : Fin m→ℝ) : X→L[ℝ]P := (readL b).comp (atom j)

theorem read_norm (b : Fin m→ℝ)
    (hb : (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X) :
    ‖readL (d:=d) b‖≤2 := by
  let T := lift (d:=d) b
  have hT : ‖T‖≤1 := T.opNorm_le_bound zero_le_one (fun x=>by
    rw [T.norm_map_iff_adjoint_comp_self.mpr hb x,one_mul])
  have hT' : ‖T.adjoint‖≤1 := by rw [LinearIsometryEquiv.norm_map]; exact hT
  apply (readL b).opNorm_le_bound (by norm_num)
  intro y
  change ‖(WithLp.toLp 2 (y.1,T.adjoint y.2) : P)‖≤2*‖y‖
  have hT₂ : ‖T.adjoint y.2‖≤‖y‖ :=
    ((T.adjoint.le_opNorm y.2).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hT' (norm_nonneg y.2))).trans
      (norm_snd_le y)
  have h1 := pow_le_pow_left₀ (norm_nonneg y.1) (norm_fst_le y) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg (T.adjoint y.2)) hT₂ 2
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤2*‖y‖)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖y.1‖^2+‖T.adjoint y.2‖^2≤(2*‖y‖)^2
  nlinarith only [h1,h2,sq_nonneg ‖y‖]

/-- Uniform full D¹/D² spatial read norms, not just a position entry. -/
theorem uniform_read {ι : Type*} (E : Y≃Y) (hE : ContDiff ℝ 3 E.symm)
    (hP : Priced E.symm) (j : Fin m) (a : A) (b : ι→Fin m→ℝ)
    (hb : ∀ i,(lift (d:=d) (b i)).adjoint.comp (lift (b i))=ContinuousLinearMap.id ℝ X) :
    ∃ K : ℝ,0≤K ∧ ∀ i,
      ContDiff ℝ 2 (physical E j (b i) a) ∧ ‖spare (d:=d) j (b i)‖≤K ∧
      ∀ z, ‖physical E j (b i) a z‖≤K*(1+‖z‖) ∧
        ‖fderiv ℝ (physical E j (b i) a) z‖≤K ∧
        ‖fderiv ℝ (fderiv ℝ (physical E j (b i) a)) z‖≤K := by
  obtain ⟨L,M,hP⟩ := hP
  let T : Z→L[ℝ]Y := (fst ℝ X X).prod ((rootLift j).comp (snd ℝ X X))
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
  let K₁ : NNReal := 2*(L*‖T‖₊)
  let K₂ : NNReal := 2*(L*0+M*‖T‖₊^2)+0*(L*‖T‖₊)^2
  let B : ℝ := (K₁:ℝ)+(K₂:ℝ)+2*‖E.symm q₀‖+2*‖atom (d:=d) j‖
  have hB : 0≤B := by dsimp only [B]; positivity
  refine ⟨B,hB,fun i=>?_⟩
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
  · dsimp only [B]
    linarith only [K₁.coe_nonneg,K₂.coe_nonneg,norm_nonneg (E.symm q₀)]
  have hLip : ‖r z-r 0‖≤(K₁:ℝ)*‖z‖ := by
    simpa only [sub_zero] using hpR.lip.norm_sub_le z 0
  have hFirst : ‖fderiv ℝ r z‖≤(K₁:ℝ) := (hpR.diff z).hasFDerivAt.le_of_lipschitz hpR.lip
  have hSecond : ‖fderiv ℝ (fderiv ℝ r) z‖≤(K₂:ℝ) :=
    V0808DirectT4ClockScoreChain.second_norm_of_first_lip r hC K₂ hpR.dlip z
  have h1B : (K₁:ℝ)≤B := by
    dsimp only [B]
    linarith only [K₂.coe_nonneg,norm_nonneg (E.symm q₀),norm_nonneg (atom (d:=d) j)]
  have h2B : (K₂:ℝ)≤B := by
    dsimp only [B]
    linarith only [K₁.coe_nonneg,norm_nonneg (E.symm q₀),norm_nonneg (atom (d:=d) j)]
  refine ⟨?_,hFirst.trans h1B,hSecond.trans h2B⟩
  have hB0 : 2*‖E.symm q₀‖≤B := by
    dsimp only [B]
    linarith only [K₁.coe_nonneg,K₂.coe_nonneg,norm_nonneg (atom (d:=d) j)]
  calc
    ‖r z‖ ≤ ‖r z-r 0‖+‖r 0‖ := by simpa only [sub_add_cancel] using norm_add_le (r z-r 0) (r 0)
    _ ≤ (K₁:ℝ)*‖z‖+2*‖E.symm q₀‖ := add_le_add hLip hZ
    _ ≤ B*‖z‖+B := add_le_add (mul_le_mul_of_nonneg_right h1B (norm_nonneg z)) hB0
    _ = B*(1+‖z‖) := by ring

private theorem row_priced (R : X→L[ℝ]A) (M : X→X→X)
    (hM : Priced (fun z : Z=>M z.1 z.2)) : Priced (replaceRow R M) := by
  let I : X→L[ℝ]Y := (0 : X→L[ℝ]X).prod R
  let Q : Y→L[ℝ]X := R.adjoint.comp (snd ℝ X A)
  let B := (fst ℝ X A).prod Q
  have hEq : replaceRow R M=fun z : Y=>z+I (M (B z).1 (B z).2-Q z) := by
    funext z
    exact Prod.ext (show z.1=z.1+0 from (add_zero _).symm) rfl
  rw [hEq]
  exact (Priced.linear (ContinuousLinearMap.id ℝ Y)).add
    ((Priced.linear I).comp ((hM.comp (Priced.linear B)).sub (Priced.linear Q)))

theorem chart (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (i : Fin m) (E : Y≃Y)
    (he : ∀ y,E y=replaceRow (lift (basis i))
      (fun x z=>initialMomentumAt C.frame C.p1 ((2*t,x),z)) y) :
    ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm ∧ Priced E.symm := by
  let R := lift (d:=d) (basis i)
  obtain ⟨D,θ,hDθ,hLit,_,_,_,_,hOn,hE,hI⟩ :=
    V0808InitialPositionSelectedChart.actual C ht i E he
  have hA : 90≤C.A := by have := C.hA; omega
  have hv : 2*t∈Icc (0:ℝ) 1 :=
    ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  obtain ⟨D',hD',_,_,_,_,hPI⟩ :=
    actual_initial_momentum_diffeomorphism_three_price (depth:=0)
      hA C.k16 (show C.k=2^C.s from rfl) C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode (2*t) hv
  have hSame : D=D' :=
    funext (fun x=>Equiv.ext (fun z=>(hDθ x z).trans ((hLit x z).trans (hD' x z).symm)))
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X := lift_isometry _ (basis_unit i)
  have hEE : E=rowEquiv R hR D := Equiv.ext hOn
  refine ⟨hE,hI,?_⟩
  rw [hEE,hSame]
  exact row_priced R (fun x=>⇑(D' x).symm) hPI

def col (D : Inputs d) (p : ℝ) : Fin (D.count+1)→ℝ :=
  observedColumn (spareCompletion D.retainedColumn) D.spare (precisionGain p)

/-- Same original root-only scheduled read for all legal precisions. -/
theorem actual (D : Inputs d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (a : D.Erased) :
    ∃ K : ℝ,0≤K ∧ ∀ p≥10,
      ContDiff ℝ 2 (physical E D.spare (col D p) a) ∧ ‖spare (d:=d) D.spare (col D p)‖≤K ∧
      ∀ z, ‖physical E D.spare (col D p) a z‖≤K*(1+‖z‖) ∧
        ‖fderiv ℝ (physical E D.spare (col D p) a) z‖≤K ∧
        ‖fderiv ℝ (fderiv ℝ (physical E D.spare (col D p) a)) z‖≤K := by
  obtain ⟨_,hI,hP⟩ := chart D.C ht D.root E he
  let b := fun p : {p : ℝ // 10≤p}=>col D p.1
  have hb (p : {p : ℝ // 10≤p}) :
      (lift (d:=d) (b p)).adjoint.comp (lift (b p))=ContinuousLinearMap.id ℝ X :=
    actual_mixed_observed_isometry D.H D.nw D.C.p1 D.g₁ D.g₂ D.reduction
      (fun i=>(D.reduction_bounds i).1) (fun i=>(D.reduction_bounds i).2) p.2
  obtain ⟨K,hK,h⟩ := uniform_read E hI hP D.spare a b hb
  exact ⟨K,hK,fun p hp=>h ⟨p,hp⟩⟩

end
end ColdStartV13.V0808DirectT4ClockLowerRead
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockLowerRead.uniform_read
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockLowerRead.chart
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockLowerRead.actual
