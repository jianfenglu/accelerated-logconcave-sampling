import ColdStartV13.V13GainCRankFourCross
import ColdStartV13.V13GainCFirstCalculus

/-!
# Rank-four two-end-cut assembly for the true second inverse derivative

This is the inverse step only. The source prefix U may be supplied
once its genuine second Fréchet derivative has been integrated and
bounded elsewhere; this file does not differentiate a Bochner integral.
-/
namespace ColdStartV13.V13GainCSecondInverseCuts

open Finset ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowContractions ColdStartV13.ImplicitRowLinearSplit
open ColdStartV13.V13GainCFirstTensor ColdStartV13.V13GainCFirstCalculus
open ColdStartV13.V13GainCRankFourCross
open ColdStartV13.V13GainBoundedInverse
open private ColdStartV13.ImplicitRowStarCML.basisDir_sum from ColdStartV13.ImplicitRowStarCML
open private ColdStartV13.ImplicitRowTensorSlots.splitBound_transpose from ColdStartV13.ImplicitRowTensorSlots
open private ColdStartV13.V13GainCFirstCalculus.split_add from ColdStartV13.V13GainCFirstCalculus
open scoped ContDiff

noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def swapEnds₂ (T : RankFour I) : RankFour I := fun i j k l=>T j i k l

def leftMul₂ (A : I→I→ℝ) (T : RankFour I) : RankFour I :=
  fun i j k l=>∑ p,A i p*T p j k l

def rightMul₂ (T : RankFour I) (A : I→I→ℝ) : RankFour I :=
  swapEnds₂ (leftMul₂ (fun i j=>A j i) (swapEnds₂ T))

omit [DecidableEq I] in
@[simp] theorem twoCuts₂_swapEnds {T : RankFour I} {c : ℝ} :
    twoCuts₂ (swapEnds₂ T) c ↔ twoCuts₂ T c :=
  And.comm

theorem twoCuts₂_leftMul {A : I→I→ℝ} {T : RankFour I} {a b : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hA : splitBound A a) (hT : twoCuts₂ T b) :
    twoCuts₂ (leftMul₂ A T) (a*b) := by
  refine ⟨splitBound_mm ha hb hA hT.1,?_⟩
  let K := kron (delta (I:=I×I)) (fun i j=>A j i)
  have hK : splitBound K a := by
    simpa only [one_mul] using splitBound_kron zero_le_one ha splitBound_delta
      (ColdStartV13.ImplicitRowTensorSlots.splitBound_transpose hA)
  have he : inputSplit₂ (leftMul₂ A T)=mm (inputSplit₂ T) K := by
    funext j q
    unfold inputSplit₂ leftMul₂ mm K
    rw [Fintype.sum_prod_type]
    symm
    rw [sum_eq_single q.1]
    · exact sum_congr rfl (fun i _=>by simp [kron,delta,mul_comm])
    · intro k _ hk
      simp [kron,delta,hk]
    · simp
  rw [he,mul_comm]
  exact splitBound_mm hb ha hT.2 hK

theorem twoCuts₂_rightMul {A : I→I→ℝ} {T : RankFour I} {a b : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hA : splitBound A a) (hT : twoCuts₂ T b) :
    twoCuts₂ (rightMul₂ T A) (b*a) := by
  rw [rightMul₂,twoCuts₂_swapEnds,mul_comm]
  exact twoCuts₂_leftMul ha hb (ColdStartV13.ImplicitRowTensorSlots.splitBound_transpose hA)
    (twoCuts₂_swapEnds.mpr hT)

omit [DecidableEq I] in
theorem twoCuts₂_swapDirections {T : RankFour I} {c : ℝ} (hT : twoCuts₂ T c) :
    twoCuts₂ (fun i j k l=>T i j l k) c :=
  ⟨splitBound_reindex hT.1 (Equiv.refl I) swapDirections,
    splitBound_reindex hT.2 (Equiv.refl I) swapDirections⟩

omit [DecidableEq I] in
theorem twoCuts₂_add {T S : RankFour I} {a b : ℝ} (hT : twoCuts₂ T a) (hS : twoCuts₂ S b) :
    twoCuts₂ (fun i j k l=>T i j k l+S i j k l) (a+b) :=
  ⟨ColdStartV13.V13GainCFirstCalculus.split_add hT.1 hS.1,
    ColdStartV13.V13GainCFirstCalculus.split_add hT.2 hS.2⟩

omit [DecidableEq I] in
theorem twoCuts₂_mono {T : RankFour I} {a b : ℝ} (ha : a≤b) (hT : twoCuts₂ T a) :
    twoCuts₂ T b := by
  constructor
  · intro u v
    exact (hT.1 u v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  · intro u v
    exact (hT.2 u v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

/-- Coordinates put the inner direction k and outer direction l
after the output and true matrix column. -/
def coeff₂ (Q : V I→V I→Endo I) : RankFour I :=
  fun i j k l=>Q (basisDir l) (basisDir k) (basisDir j) i

/-- This is the same ordered coefficient as the mixed derivative
D_v(D_w F), using its precise `iteratedFDeriv` slot order. -/
def inverseD₂ (F : V I→Endo I) (x v w : V I) : Endo I :=
  iteratedFDeriv ℝ 2 F x (Fin.snoc (fun _ : Fin 1=>v) w)

def inverseD₁ (F : V I→Endo I) (x v : V I) : Endo I :=
  fderiv ℝ F x v

def secondCuts (ρ : ℝ) (F : V I→Endo I) (x : V I) (c : ℝ) : Prop :=
  twoCuts₂ (coeff₂ (fun v w=>ρ^2 • inverseD₂ F x v w)) c

theorem coeff₂_mul_left (A : Endo I) (Q : V I→V I→Endo I) :
    coeff₂ (fun v w=>A*Q v w)=leftMul₂ (linearMatrix A) (coeff₂ Q) := by
  funext i j k l
  let u := Q (basisDir l) (basisDir k) (basisDir j)
  let P := (PiLp.proj (𝕜:=ℝ) 2 (fun _ : I=>ℝ) i).comp A
  have hh := congrArg P (ColdStartV13.ImplicitRowStarCML.basisDir_sum u)
  change A u i=_
  simpa only [P,u,comp_apply,map_sum,map_smul,PiLp.proj_apply,smul_eq_mul,
    coeff₂,leftMul₂,linearMatrix,mul_comm] using hh.symm

theorem coeff₂_mul_right (A : Endo I) (Q : V I→V I→Endo I) :
    coeff₂ (fun v w=>Q v w*A)=rightMul₂ (coeff₂ Q) (linearMatrix A) := by
  funext i j k l
  let u := A (basisDir j)
  let P := (PiLp.proj (𝕜:=ℝ) 2 (fun _ : I=>ℝ) i).comp (Q (basisDir l) (basisDir k))
  have hh := congrArg P (ColdStartV13.ImplicitRowStarCML.basisDir_sum u)
  change Q (basisDir l) (basisDir k) u i=_
  simpa only [P,u,comp_apply,map_sum,map_smul,PiLp.proj_apply,smul_eq_mul,
    coeff₂,rightMul₂,swapEnds₂,leftMul₂,linearMatrix,mul_comm] using hh.symm

set_option maxHeartbeats 650000 in
/-- Actual bounded inverse, assuming the first/second cut caps for
the actual input U. Both noncommuting crossed terms are retained. -/
theorem secondCuts_inverse (U : V I→Endo I) (hU : ContDiff ℝ ω U)
    (hSmall : ∀ y,‖U y‖≤1/2) (ρ : ℝ) (x : V I) {c₁ c₂ : ℝ}
    (hc₁ : 0≤c₁) (hc₂ : 0≤c₂)
    (h₁ : firstCuts ρ U x c₁) (h₂ : secondCuts ρ U x c₂) :
    secondCuts ρ (J U) x (4*c₂+16*c₁^2) := by
  let j := J U x
  let D := ρ • fderiv ℝ U x
  let E := ((compL ℝ (V I) (V I) (V I)).flip j).comp D
  have hE (v : V I) : E v=(D v).comp j := by rfl
  have hEs (v : V I) : E v=ρ • (inverseD₁ U x v*j) := by
    exact (hE v).trans (by ext1 z; rfl)
  have hj : ‖j‖≤2 := J_norm_le_two U x (hSmall x) norm_id_le
  have hJm : splitBound (linearMatrix j) 2 := by
    intro u v
    exact (linearMatrix_splitBound j u v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hj (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hEc : twoCuts (jacobianCoeff E) (c₁*2) := by
    rw [jacobianCoeff_comp_right j D E hE]
    exact twoCuts_rightMul (by norm_num) hc₁ hJm h₁
  let P := coeff₂ (fun v w=>j*(ρ^2 • inverseD₂ U x v w)*j)
  have hP : twoCuts₂ P (4*c₂) := by
    have hh := twoCuts₂_rightMul (by norm_num : (0:ℝ)≤2) (mul_nonneg (by norm_num) hc₂)
      hJm (twoCuts₂_leftMul (by norm_num) hc₂ hJm h₂)
    simpa only [P,coeff₂_mul_right,coeff₂_mul_left,show 2*c₂*2=4*c₂ by ring] using hh
  let X := coeff₂ (fun v w=>j*(E v*E w))
  have hXeq : coeff₂ (fun v w=>E v*E w)=crossed (jacobianCoeff E) (jacobianCoeff E) := by
    funext i m k l
    exact (crossed_actualCoeff E E i m k l).symm
  have hX : twoCuts₂ X (8*c₁^2) := by
    have hc := mul_nonneg hc₁ (by norm_num : (0:ℝ)≤2)
    have hh := twoCuts₂_leftMul (by norm_num : (0:ℝ)≤2) (mul_nonneg hc hc)
      hJm (crossed_twoCuts₂ hc hc hEc hEc)
    simpa only [X,coeff₂_mul_left,hXeq,show 2*(c₁*2*(c₁*2))=8*c₁^2 by ring] using hh
  have hSum := twoCuts₂_add (twoCuts₂_add hP hX) (twoCuts₂_swapDirections hX)
  rw [show 4*c₂+8*c₁^2+8*c₁^2=4*c₂+16*c₁^2 by ring] at hSum
  have hScale (v w : V I) : j*(E v*E w)=
      ρ^2 • (j*inverseD₁ U x v*j*inverseD₁ U x w*j) := by
    simp only [hEs,smul_mul_assoc,mul_smul_comm,smul_smul,← pow_two,mul_assoc]
    exact Algebra.mul_smul_comm (ρ^2) j _
  have hPure (v w : V I) :
      ρ^2 • (j*inverseD₂ U x v w*j)=j*(ρ^2 • inverseD₂ U x v w)*j := by
    symm
    calc
      _ = (ρ^2 • (j*inverseD₂ U x v w))*j :=
        congrArg (fun A : Endo I=>A*j) (Algebra.mul_smul_comm (ρ^2) j (inverseD₂ U x v w))
      _ = _ := Algebra.smul_mul_assoc _ _ _
  have hExact (v w : V I) :
      ρ^2 • inverseD₂ (J U) x v w=j*(ρ^2 • inverseD₂ U x v w)*j+j*(E v*E w)+j*(E w*E v) := by
    have hIJ : inverseD₂ (J U) x v w =
        j*inverseD₂ U x v w*j+j*inverseD₁ U x v*j*inverseD₁ U x w*j+
          j*inverseD₁ U x w*j*inverseD₁ U x v*j :=
      J_second U hU (fun y=>(hSmall y).trans_lt (by norm_num)) x w v
    rw [hIJ]
    simp only [smul_add]
    change ρ^2 • (j*inverseD₂ U x v w*j) + ρ^2 • (j*inverseD₁ U x v*j*inverseD₁ U x w*j) +
      ρ^2 • (j*inverseD₁ U x w*j*inverseD₁ U x v*j)=_
    rw [hPure,← hScale v w,← hScale w v]
  have he : coeff₂ (fun v w=>ρ^2 • inverseD₂ (J U) x v w) =
      fun i m k l=>P i m k l+X i m k l+X i m l k := by
    funext i m k l
    have h := congrArg (fun A : Endo I=>A (basisDir m) i) (hExact (basisDir l) (basisDir k))
    simpa only [P,X,coeff₂,add_apply,PiLp.add_apply] using h
  rw [secondCuts,he]
  exact hSum

/-- Exact numerical inverse step in the source precision regime,
conditional on both genuine prefix cuts. In particular this does not
supply the second cut of a signed prefix integral. -/
theorem scheduledScale_secondCuts_inverse (U : V I→Endo I) (hU : ContDiff ℝ ω U)
    (hSmall : ∀ y,‖U y‖≤1/2) (ρ : ℝ) (x : V I) {a r : ℝ}
    (ha : 0≤a) (ha₁ : a≤1/128) (hr : 0≤r) (hr₁ : r≤1)
    (h₁ : firstCuts ρ U x (4096*a*r^2)) (h₂ : secondCuts ρ U x (393216*a*r^2)) :
    secondCuts ρ (J U) x 28672 := by
  have hu1 : 0≤4096*a*r^2 := by positivity
  have hu2 : 0≤393216*a*r^2 := by positivity
  have hAr : a*r^2≤1/128 :=
    (mul_le_of_le_one_right ha (pow_le_one₀ hr hr₁)).trans ha₁
  have hh1 : 4096*a*r^2≤32 := calc
    _ = 4096*(a*r^2) := by ring
    _ ≤ 4096*(1/128:ℝ) := mul_le_mul_of_nonneg_left hAr (by norm_num)
    _ = _ := by norm_num
  have hh2 : 393216*a*r^2≤3072 := calc
    _ = 393216*(a*r^2) := by ring
    _ ≤ 393216*(1/128:ℝ) := mul_le_mul_of_nonneg_left hAr (by norm_num)
    _ = _ := by norm_num
  have hn : 4*(393216*a*r^2)+16*(4096*a*r^2)^2≤28672 := calc
    _ ≤ 4*(3072:ℝ)+16*(32:ℝ)^2 :=
      add_le_add (mul_le_mul_of_nonneg_left hh2 (by norm_num))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu1 hh1 2) (by norm_num))
    _ = _ := by norm_num
  exact twoCuts₂_mono hn (secondCuts_inverse U hU hSmall ρ x hu1 hu2 h₁ h₂)

end
end ColdStartV13.V13GainCSecondInverseCuts
