import ColdStartV13.VisitAdjointAlgebra
import ColdStartV13.WeightedRowBochner

/-! Compact smooth instance of the Appendix B polarized position-adjoint inequality. -/

namespace ColdStartV13.VisitTiltedPositionAdjoint

open Finset MeasureTheory InnerProductSpace
open GaussianGibbsIBP VisitAdjointAlgebra
open ColdStartV13.GaussianSobolev (V partialD basisDir)
open private weighted_adjoint_pair_cross adjoint_C1 adjoint_support
  from ColdStartV13.WeightedRowBochner
open private partial_contDiff partial_compact partial_mul
  from ColdStartV13.GaussianSobolev

noncomputable section

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]

abbrev MatrixField (ι A : Type*) [Fintype ι] := A → ι → V ι → ℝ

def values (R : MatrixField ι A) (z : V ι) : Rows ι A := fun a i => R a i z

def jets (R : MatrixField ι A) (z : V ι) : Jet ι A :=
  fun j a i => partialD j (R a i) z

def posGradient (W : V ι → ℝ) (z : V ι) : ι → ℝ :=
  fun i => partialD i W z

def hessEnergy (W : V ι → ℝ) (R S : MatrixField ι A) (z : V ι) : ℝ :=
  ∑ a, ∑ i, ∑ j, R a i z*(partialD i (partialD j W) z*S a j z)

def divProduct (W : V ι → ℝ) (R S : MatrixField ι A) (z : V ι) : ℝ :=
  ∑ a, divergence (posGradient W z) (values R z) (jets R z) a *
       divergence (posGradient W z) (values S z) (jets S z) a

theorem polarized_matrix_gibbs (W : V ι → ℝ) (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun z => Real.exp (-W z)) (volume : Measure (V ι)))
    (R S : MatrixField ι A) (hR : ∀ a i, ContDiff ℝ 2 (R a i))
    (hS : ∀ a i, ContDiff ℝ 2 (S a i))
    (hRc : ∀ a i, HasCompactSupport (R a i)) (hSc : ∀ a i, HasCompactSupport (S a i)) :
    Integrable (divProduct W R S) (gibbs W) ∧
    Integrable (hessEnergy W R S) (gibbs W) ∧
    Integrable (fun z => crossJet (jets R z) (jets S z)) (gibbs W) ∧
    (∫ z, divProduct W R S z ∂gibbs W) =
      (∫ z, hessEnergy W R S z ∂gibbs W)+
        (∫ z, crossJet (jets R z) (jets S z) ∂gibbs W) := by
  let : IsProbabilityMeasure (gibbs W) := isProbabilityMeasure_tilted hZ
  let B (a : A) (i j : ι) := fun z =>
    WeightedRowBochner.adjoint W i (R a i) z * WeightedRowBochner.adjoint W j (S a j) z
  let H (a : A) (i j : ι) := fun z => R a i z*(partialD i (partialD j W) z*S a j z)
  let D (a : A) (i j : ι) := fun z => partialD j (R a i) z * partialD i (S a j) z
  have hb a i j : Integrable (B a i j) (gibbs W) :=
    ((adjoint_C1 hW (hR a i) i).continuous.mul
      (adjoint_C1 hW (hS a j) j).continuous).integrable_of_hasCompactSupport
        (adjoint_support (hRc a i) i).mul_right
  have hd a i j : Integrable (D a i j) (gibbs W) :=
    ((partial_contDiff (k:=1) (hR a i) j).continuous.mul
      (partial_contDiff (k:=1) (hS a j) i).continuous).integrable_of_hasCompactSupport
        (partial_compact (hRc a i) j).mul_right
  have hh a i j : Integrable (H a i j) (gibbs W) := by
    refine ((hR a i).continuous.mul ?_).integrable_of_hasCompactSupport (hRc a i).mul_right
    exact ((partial_contDiff (k:=0) (partial_contDiff (k:=1) hW j) i).continuous).mul
      (hS a j).continuous
  have hiSum (F : A → ι → ι → V ι → ℝ) (hI : ∀ a i j, Integrable (F a i j) (gibbs W)) :
      Integrable (fun z => ∑ a, ∑ i, ∑ j, F a i j z) (gibbs W) :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      hI a i j
  have sumIntegral (F : A → ι → ι → V ι → ℝ) (hI : ∀ a i j, Integrable (F a i j) (gibbs W)) :
      (∫ z, ∑ a, ∑ i, ∑ j, F a i j z ∂gibbs W) =
        ∑ a, ∑ i, ∑ j, ∫ z, F a i j z ∂gibbs W := by
    rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => hI a i j)]
    have ha (a : A) : (∫ z, ∑ i, ∑ j, F a i j z ∂gibbs W) =
        ∑ i, ∑ j, ∫ z, F a i j z ∂gibbs W := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hI a i j)]
      exact sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hI a i j)
    exact sum_congr rfl fun a _ => ha a
  have hB : divProduct W R S = fun z => ∑ a, ∑ i, ∑ j, B a i j z := by
    funext z
    unfold divProduct divergence values jets posGradient B WeightedRowBochner.adjoint
    simp_rw [sum_mul,mul_sum]
  have hH : hessEnergy W R S = fun z => ∑ a, ∑ i, ∑ j, H a i j z := rfl
  have hD : (fun z => crossJet (jets R z) (jets S z)) = fun z => ∑ a, ∑ i, ∑ j, D a i j z := rfl
  refine ⟨by rw [hB]; exact hiSum B hb,by rw [hH]; exact hiSum H hh,
    by rw [hD]; exact hiSum D hd,?_⟩
  change (∫ z, divProduct W R S z ∂gibbs W) =
    (∫ z, hessEnergy W R S z ∂gibbs W)+(∫ z, (fun z => crossJet (jets R z) (jets S z)) z ∂gibbs W)
  simp only [hB,hH,hD]
  rw [sumIntegral B hb,sumIntegral H hh,sumIntegral D hd]
  simp_rw [← sum_add_distrib]
  exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    (weighted_adjoint_pair_cross W hW hZ i j (hR a i) (hS a j) (hRc a i) (hSc a j)).trans (add_comm _ _)

def tiltScore (h : V ι → ℝ) (z : V ι) : ι → ℝ :=
  fun i => partialD i h z/h z

omit [Fintype A] in
private theorem product_jets_exact (h : V ι → ℝ) (hh : ContDiff ℝ 2 h)
    (hhp : ∀ z, 0 < h z) (R : MatrixField ι A)
    (hR : ∀ a i, ContDiff ℝ 2 (R a i)) (z : V ι) :
    jets (fun a i z => h z*R a i z) z =
      productJet (h z) (tiltScore h z) (values R z) (jets R z) := by
  funext i a j
  unfold jets productJet tiltScore values
  rw [partial_mul (hh.differentiable (by norm_num) z) ((hR a j).differentiable (by norm_num) z)]
  field_simp [(hhp z).ne']
  ring

set_option maxHeartbeats 900000 in
theorem compact_tilted_position_adjoint (W : V ι → ℝ) (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun z => Real.exp (-W z)) (volume : Measure (V ι)))
    (R : MatrixField ι A) (hR : ∀ a i, ContDiff ℝ 2 (R a i))
    (hRc : ∀ a i, HasCompactSupport (R a i))
    (h : V ι → ℝ) (hh : ContDiff ℝ 2 h) (hhp : ∀ z, 0 < h z) :
    let J := posGradient W
    let u := tiltScore h
    (∫ z, weightedDivergenceSquare J (values R) (jets R) h z ∂gibbs W) ≤
      (∫ z, weightedCurvature h (hessEnergy W R R) z ∂gibbs W) +
      (∫ z, weightedSquaredJet (jets R) h z ∂gibbs W) +
      ∫ z, weightedError J u (values R) (jets R) h z ∂gibbs W := by
  dsimp only
  let : IsProbabilityMeasure (gibbs W) := isProbabilityMeasure_tilted hZ
  let J := posGradient W
  let u := tiltScore h
  let S : MatrixField ι A := fun a i z => h z*R a i z
  have hS a i : ContDiff ℝ 2 (S a i) := hh.mul (hR a i)
  have hSc a i : HasCompactSupport (S a i) := (hRc a i).mul_left
  obtain ⟨hpD,hpH,hpJ,hpB⟩ := polarized_matrix_gibbs W hW hZ R S hR hS hRc hSc
  have hProd z : values S z = productRows (h z) (values R z) := rfl
  have hJets z : jets S z = productJet (h z) (u z) (values R z) (jets R z) :=
    product_jets_exact h hh hhp R hR z
  have hp :
      paired J u (values R) (jets R) h =
        fun z => divProduct W R S z-crossJet (jets R z) (jets S z) := by
    funext z
    unfold paired divProduct J
    rw [hProd,hJets]
  have hc : weightedCurvature h (hessEnergy W R R) = hessEnergy W R S := by
    funext z
    unfold weightedCurvature hessEnergy S
    simp_rw [mul_sum]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have hPaired : Integrable (paired J u (values R) (jets R) h) (gibbs W) := by
    rw [hp]
    exact hpD.sub hpJ
  have hCurv : (∫ z, paired J u (values R) (jets R) h z ∂gibbs W) =
      ∫ z, weightedCurvature h (hessEnergy W R R) z ∂gibbs W := by
    rw [hp,hc,integral_sub hpD hpJ,hpB,add_sub_cancel_right]
  have hI a i j : Integrable (fun z => h z*(jets R z j a i)^2) (gibbs W) :=
    (hh.continuous.mul ((partial_contDiff (k:=1) (hR a i) j).continuous.pow 2)).integrable_of_hasCompactSupport
      (by simpa only [pow_two] using ((partial_compact (hRc a i) j).mul_right).mul_left)
  have hDS : Integrable (weightedSquaredJet (jets R) h) (gibbs W) := by
    unfold weightedSquaredJet
    simp_rw [mul_sum]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => hI a i j
  have hIJ a i j : Integrable (fun z => h z*(jets R z j a i*jets R z i a j)) (gibbs W) :=
    (hh.continuous.mul ((partial_contDiff (k:=1) (hR a i) j).continuous.mul
      (partial_contDiff (k:=1) (hR a j) i).continuous)).integrable_of_hasCompactSupport
        ((partial_compact (hRc a i) j).mul_right).mul_left
  have hJ : Integrable (weightedJet (jets R) h) (gibbs W) := by
    unfold weightedJet crossJet
    simp_rw [mul_sum]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => hIJ a i j
  have hA (a : A) : Continuous (fun z => divergence (J z) (values R z) (jets R z) a) := by
    unfold divergence J posGradient values jets
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((partial_contDiff (k:=1) hW i).continuous.mul (hR a i).continuous).sub
      (partial_contDiff (k:=1) (hR a i) i).continuous
  have hAC (a : A) : HasCompactSupport (fun z => divergence (J z) (values R z) (jets R z) a) := by
    unfold divergence J posGradient values jets
    have hs (s : Finset ι) :
        HasCompactSupport (fun z => ∑ i ∈ s, (partialD i W z*R a i z-partialD i (R a i) z)) := by
      induction s using Finset.induction_on with
      | empty => simp only [sum_empty]; exact HasCompactSupport.zero
      | insert i s hi ih =>
        simp only [sum_insert hi]
        exact (((hRc a i).mul_left).sub (partial_compact (hRc a i) i)).add ih
    exact hs univ
  have hAS (a : A) : Integrable (fun z => h z*(divergence (J z) (values R z) (jets R z) a)^2)
      (gibbs W) :=
    (hh.continuous.mul ((hA a).pow 2)).integrable_of_hasCompactSupport
      (by simpa only [pow_two] using (hAC a).mul_right.mul_left)
  have hAInt : Integrable (weightedDivergenceSquare J (values R) (jets R) h) (gibbs W) := by
    unfold weightedDivergenceSquare
    simp_rw [mul_sum]
    exact integrable_finsetSum _ (fun a _ => hAS a)
  have hE : Integrable (weightedError J u (values R) (jets R) h) (gibbs W) := by
    have heq : weightedError J u (values R) (jets R) h =
        weightedDivergenceSquare J (values R) (jets R) h -
          (paired J u (values R) (jets R) h + weightedJet (jets R) h) := by
      funext z
      have hi := polarized_identity (J z) (u z) (values R z) (jets R z) (h z)
      change weightedDivergenceSquare J (values R) (jets R) h z =
        paired J u (values R) (jets R) h z + weightedJet (jets R) h z +
        weightedError J u (values R) (jets R) h z at hi
      simp only [Pi.add_apply,Pi.sub_apply]
      linarith
    rw [heq]
    exact hAInt.sub (hPaired.add hJ)
  exact weighted_position_adjoint_bound _ J u (values R) (jets R) h (hessEnergy W R R)
    (ae_of_all _ fun z => (hhp z).le) hPaired hJ hDS hE hCurv

end
end ColdStartV13.VisitTiltedPositionAdjoint
