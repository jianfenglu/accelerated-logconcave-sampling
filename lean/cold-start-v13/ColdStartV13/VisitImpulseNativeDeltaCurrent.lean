import ColdStartV13.VisitImpulseNativeDeltaColumn

namespace ColdStartV13.VisitImpulseNativeDeltaCurrent
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap Finset
open ColdStartV13.GaussianSobolev (V basisDir partialD divergence)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitProjectionWeights
open ColdStartV13.VisitCoefficientZeroSkewOrbit ColdStartV13.VisitCoefficientActualAngular
open ColdStartV13.VisitCoefficientSkewNativeRead ColdStartV13.VisitImpulseNativeDeltaColumn
open ColdStartV13.VisitImpulseClockWeightedSkew ColdStartV13.LocalZeroGainLag
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ClockActualJointSkew
open private ColdStartV13.VisitCoefficientActualAngular.entry_apply from ColdStartV13.VisitCoefficientActualAngular
open private ColdStartV13.ClockFittedAllSlots.basisDir_sum_local from ColdStartV13.ClockFittedAllSlots
open scoped RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "Z" => V (Bool×Fin d)

def cutEquiv : Z≃L[ℝ]B where
  toLinearEquiv :=
    { cut.toLinearMap with
      invFun := join
      left_inv := join_cut
      right_inv := cut_join }
  continuous_toFun := cut.continuous
  continuous_invFun := join.continuous

def pairBasis (j : Bool×Fin d) : B := cut (basisDir j)

def K (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) (x : X)
    (i j : Bool×Fin d) (w : B) : ℝ :=
  skew (fun z=>(1/2:ℝ) • matV C x hr hr₁ z) i j (join w)

private theorem pairBasis_read (k : Fin d) :
    pairBasis (false,k) = (basisDir k,(0:X)) ∧
    pairBasis (true,k) = ((0:X),basisDir k) := by
  constructor <;> apply Prod.ext <;> simp [pairBasis,cut,projectBlock_basis]

private theorem ref_read (w : B) (i : Bool×Fin d) :
    referenceCovector w (pairBasis i)=join w i := by
  rcases i with ⟨b,k⟩
  cases b
  · rw [(pairBasis_read k).1]
    simp [referenceCovector,join,includeBlock_apply,basisDir,EuclideanSpace.inner_single_right]
  · rw [(pairBasis_read k).2]
    simp [referenceCovector,join,includeBlock_apply,basisDir,EuclideanSpace.inner_single_right]

private theorem score_read (v : X) (i : Bool×Fin d) :
    ((innerSL ℝ v).comp (ContinuousLinearMap.snd ℝ X X)) (pairBasis i) =
      if i.1 then v i.2 else 0 := by
  rcases i with ⟨b,k⟩
  cases b
  · rw [(pairBasis_read k).1]
    simp
  · rw [(pairBasis_read k).2]
    simp [basisDir,EuclideanSpace.inner_single_right]

/-- Actual nonzero-score fibre current: the native Gaussian
stationary current minus the actual skew applied to the physical
G-score. All derivatives act on the original frozen W,G pair. -/
theorem weighted (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) (x : X)
    (w : B) (v : X) (U : B→ℝ)
    (hU : fderiv ℝ U w=referenceCovector w-(innerSL ℝ v).comp (ContinuousLinearMap.snd ℝ X X)) :
    VisitImpulseClockWeightedSkew.velocity pairBasis U (K C hr hr₁ x) w =
      VisitCoefficientZeroSkewOrbit.velocity C x hr hr₁ w-skewScore C hr hr₁ x w v := by
  let M := fun z:X=>(1/2:ℝ) • matV C x hr hr₁ z
  let G := fun z:X=>(1/2:ℝ) • driftV C x hr hr₁ z
  let V := VisitCoefficientZeroSkewOrbit.velocity C x hr hr₁
  let h := skewScore C hr hr₁ x w v
  let q := fun j:Bool×Fin d=>divergence (skew M j) (join w)
  have hV : ∀ y,V y=(M y.1 y.2,G y.1) := fun _=>rfl
  have hstat := genuine_velocity C hr hr₁ x
  have hG := gaussian_velocity M G V hstat.1 hV hstat.2 (join w)
  rw [cut_join] at hG
  have hG' : V w=∑ i,q i • pairBasis i := by
    have H := congrArg (cut (ι:=Fin d)) hG
    simpa only [cut_join,map_sum,map_smul,q,pairBasis] using H
  have hD (i j : Bool×Fin d) :
      fderiv ℝ (K C hr hr₁ x i j) w (pairBasis j)=partialD j (skew M i j) (join w) := by
    change fderiv ℝ (skew M i j ∘ cutEquiv.symm) w (pairBasis j)=_
    rw [cutEquiv.symm.comp_right_fderiv]
    change fderiv ℝ (skew M i j) (join w) (join (cut (basisDir j)))=_
    rw [join_cut]
    rfl
  let S := (innerSL ℝ v).comp (ContinuousLinearMap.snd ℝ X X)
  have hload (i : Bool×Fin d) :
      (∑ j,S (pairBasis j)*K C hr hr₁ x i j w)=join h i := by
    simp_rw [S,score_read]
    change (∑ j,(if j.1 then v j.2 else 0)*skew M i j (join w))=join h i
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    rcases i with ⟨b,k⟩
    cases b
    · have hs : projectBlock false (join w)=w.1 := congrArg Prod.fst (cut_join w)
      simp only [Bool.false_eq_true,ite_false,ite_true,zero_mul,Finset.sum_const_zero,add_zero,
        skew,hs]
      rw [ColdStartV13.VisitCoefficientActualAngular.entry_apply]
      simp [h,skewScore,join,includeBlock_apply,M]
    · simp [skew,h,skewScore,join,includeBlock_apply]
  have hfactor (i : Bool×Fin d) :
      (∑ j,(fderiv ℝ U w (pairBasis j)*K C hr hr₁ x i j w-
        fderiv ℝ (K C hr hr₁ x i j) w (pairBasis j)))=q i-join h i := by
    rw [←hload]
    simp_rw [hU,sub_apply,sub_mul,hD]
    change (∑ j,(referenceCovector w (pairBasis j)*K C hr hr₁ x i j w-S (pairBasis j)*K C hr hr₁ x i j w-
      partialD j (skew M i j) (join w)))=_
    simp_rw [ref_read]
    have H (j : Bool×Fin d) :
        join w j*K C hr hr₁ x i j w-S (pairBasis j)*K C hr hr₁ x i j w-
          partialD j (skew M i j) (join w) =
        (join w j*skew M i j (join w)-partialD j (skew M i j) (join w))-
          S (pairBasis j)*K C hr hr₁ x i j w := by
      change _=(join w j*K C hr hr₁ x i j w-_)-_
      ring
    simp_rw [H]
    rw [Finset.sum_sub_distrib]
    rfl
  unfold VisitImpulseClockWeightedSkew.velocity
  simp_rw [←Finset.sum_smul,hfactor,sub_smul]
  rw [Finset.sum_sub_distrib,←hG']
  have hh : (∑ i,join h i • pairBasis i)=h := by
    simp only [pairBasis,←map_smul,←map_sum,ColdStartV13.ClockFittedAllSlots.basisDir_sum_local,cut_join]
  rw [hh]

end
end ColdStartV13.VisitImpulseNativeDeltaCurrent
#print axioms ColdStartV13.VisitImpulseNativeDeltaCurrent.weighted
