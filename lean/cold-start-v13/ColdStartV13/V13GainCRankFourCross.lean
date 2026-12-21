import ColdStartV13.V13GainCFirstTensor

/-!
# Exact two end cuts for a rank-four crossed derivative product

Only the output and matrix-input flattenings are preserved.
The two genuine derivative directions and their order are retained.
No dimension-dependent coordinate summation estimate is used.
-/
namespace ColdStartV13.V13GainCRankFourCross

open Finset ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowContractions ColdStartV13.ImplicitRowStarCML
open ColdStartV13.V13GainCFirstTensor
open private ColdStartV13.ImplicitRowStarCML.basisDir_sum from ColdStartV13.ImplicitRowStarCML

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev RankFour (I : Type*) := I→I→I→I→ℝ
abbrev DerivColumn2 (I : Type*) := (I×I)×I

def outputSplit₂ (T : RankFour I) (i : I) (q : DerivColumn2 I) : ℝ :=
  T i q.2 q.1.1 q.1.2

def inputSplit₂ (T : RankFour I) (j : I) (q : DerivColumn2 I) : ℝ :=
  T q.2 j q.1.1 q.1.2

def twoCuts₂ (T : RankFour I) (c : ℝ) : Prop :=
  splitBound (outputSplit₂ T) c ∧ splitBound (inputSplit₂ T) c

/-- First factor receives the outer derivative l, second factor the
inner derivative k; j is the true input matrix column. -/
def crossed (F G : RankThree I) : RankFour I :=
  fun i j k l=>∑ q,F i q l*G q j k

def toCrossDomain : DerivColumn2 I ≃ I×(I×I) where
  toFun q := (q.1.2,(q.1.1,q.2))
  invFun q := ((q.2.1,q.1),q.2.2)
  left_inv := by rintro ⟨⟨k,l⟩,j⟩; rfl
  right_inv := by rintro ⟨l,⟨k,j⟩⟩; rfl

def swapDirections : DerivColumn2 I ≃ DerivColumn2 I :=
  Equiv.prodCongr (Equiv.prodComm I I) (Equiv.refl I)

/-- The exact Kronecker factor is the identity on the untouched
outer derivative slot tensor the output flattening of G. -/
theorem crossed_output_factorization (F G : RankThree I) :
    outputSplit₂ (crossed F G) =
      mm (outputSplit F) (fun p q=>kron (delta (I:=I)) (outputSplit G) p (toCrossDomain q)) := by
  funext i q
  unfold outputSplit₂ crossed mm
  rw [Fintype.sum_prod_type]
  symm
  rw [sum_eq_single q.1.2]
  · exact sum_congr rfl (fun j _=>by simp [kron,delta,outputSplit,toCrossDomain])
  · intro l _ hl
    simp [kron,delta,outputSplit,toCrossDomain,hl]
  · simp

private theorem crossed_bound_out {F G : RankThree I} {a b : ℝ}
    (ha : 0≤a) (hb : 0≤b)
    (hF : splitBound (outputSplit F) a) (hG : splitBound (outputSplit G) b) :
    splitBound (outputSplit₂ (crossed F G)) (a*b) := by
  have hk : splitBound (kron (delta (I:=I)) (outputSplit G)) b := by
    simpa only [one_mul] using splitBound_kron zero_le_one hb splitBound_delta hG
  rw [crossed_output_factorization]
  exact splitBound_mm ha hb hF
    (splitBound_reindex hk (Equiv.refl (I×I)) toCrossDomain)

omit [DecidableEq I] in
/-- Transpose the two factors, reverse their order, and exchange the
two derivative labels. Their actual numeric product is unchanged. -/
theorem crossed_input_factorization (F G : RankThree I) :
    inputSplit₂ (crossed F G) =
      fun i q=>outputSplit₂ (crossed (swapEnds G) (swapEnds F)) i (swapDirections q) := by
  funext i q
  obtain ⟨⟨k,l⟩,j⟩ := q
  unfold inputSplit₂ outputSplit₂ crossed swapEnds swapDirections
  exact sum_congr rfl (fun z _=>mul_comm _ _)

theorem crossed_twoCuts₂ {F G : RankThree I} {a b : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hF : twoCuts F a) (hG : twoCuts G b) :
    twoCuts₂ (crossed F G) (a*b) := by
  refine ⟨crossed_bound_out ha hb hF.1 hG.1,?_⟩
  rw [crossed_input_factorization,mul_comm]
  exact splitBound_reindex (crossed_bound_out (F:=swapEnds G) (G:=swapEnds F)
    hb ha hG.2 hF.2) (Equiv.refl I) swapDirections

/-- The sum over the single internal coordinate is the actual
operator composition of the two first Fréchet maps, in source order. -/
theorem crossed_actualCoeff (F G : V I→L[ℝ]V I→L[ℝ]V I) (i j k l : I) :
    crossed (jacobianCoeff F) (jacobianCoeff G) i j k l=
      F (basisDir l) (G (basisDir k) (basisDir j)) i := by
  let u := G (basisDir k) (basisDir j)
  let P := (PiLp.proj (𝕜:=ℝ) 2 (fun _ : I=>ℝ) i).comp (F (basisDir l))
  have h := congrArg P (ColdStartV13.ImplicitRowStarCML.basisDir_sum u)
  simpa only [P,u,comp_apply,map_sum,map_smul,PiLp.proj_apply,smul_eq_mul,
    crossed,jacobianCoeff,mul_comm] using h

/-- Apply the rank-four bound to the original crossed mixed
coefficient term, without estimating separately for any direction. -/
theorem actual_crossed_twoCuts₂ (F G : V I→L[ℝ]V I→L[ℝ]V I) {a b : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hF : twoCuts (jacobianCoeff F) a) (hG : twoCuts (jacobianCoeff G) b) :
    twoCuts₂ (fun i j k l=>F (basisDir l) (G (basisDir k) (basisDir j)) i) (a*b) := by
  have he : (fun i j k l=>F (basisDir l) (G (basisDir k) (basisDir j)) i) =
      crossed (jacobianCoeff F) (jacobianCoeff G) := by
    funext i j k l
    exact (crossed_actualCoeff F G i j k l).symm
  rw [he]
  exact crossed_twoCuts₂ ha hb hF hG

end
end ColdStartV13.V13GainCRankFourCross
