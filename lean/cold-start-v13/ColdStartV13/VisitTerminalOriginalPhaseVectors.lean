import ColdStartV13.VisitTerminalActualWindowFourth
namespace ColdStartV13.VisitTerminalOriginalPhaseVectors
open Set Real MeasureTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalNativeLikelihood
open ColdStartV13.VisitTerminalOriginalRead
open ColdStartV13.VisitTerminalOriginalMarks (dirB raw pos bx_eq)
open ColdStartV13.VisitPostChartFourthTransport (absScore fourth)
open ColdStartV13.VisitTerminalRowMarkMoments (idFour)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open scoped RealInnerProductSpace Gradient
noncomputable section
set_option maxHeartbeats 850000

def dir {m d:ℕ}(r:C m):Space d→L[ℝ]B m d:=
  (0:Space d→L[ℝ]Space d).prod (ContinuousLinearMap.smulRightL ℝ (C m) (Space d) (innerSL ℝ r))

def reshape {m d:ℕ}(T:Space d→L[ℝ]B m d):
    (State d (m+1)→L[ℝ]ℝ)→L[ℝ]Space d:=
  let A:=((ContinuousLinearMap.fst ℝ (State d (m+1)) (Space d)).comp (bc m d).symm.toContinuousLinearMap).comp T
  (toDual ℝ (Space d)).symm.toContinuousLinearMap.comp ((compL ℝ (Space d) (State d (m+1)) ℝ).flip A)

def rawBank {m d:ℕ}(r:C m):State d (m+1)→L[ℝ]Space d:=
  (ContinuousLinearMap.apply ℝ (Space d) r).comp ((bank m d).comp
    ((ContinuousLinearMap.inl ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _)))

def momentum {m d:ℕ}(f:State d (m+1)→ℝ)(r:C m)(z:State d (m+1)):Space d:=
  reshape (dir r) (absScore f z)+rawBank r z

def absolute {m d:ℕ}(f:State d (m+1)→ℝ)(z:State d (m+1)):Space d:=
  reshape (ContinuousLinearMap.inl ℝ _ _) (absScore f z)

def position {m d:ℕ}(f:State d (m+1)→ℝ)(J:Space d→ℝ)(z:State d (m+1)):Space d:=
  absolute f z+gradient J z.1

/-- The literal raw momentum row from original (Y,A′,S), not an ancestor
mark and not the noisy spare. The vector test agrees with every existing
typed scalar physical mark, including the two impulse directions. -/
theorem momentum_test {m d:ℕ}(f:State d (m+1)→ℝ)(r:C m)(z:State d (m+1))(q:Space d):
    ⟪momentum f r z,q⟫_ℝ=raw f r q z:=by
  unfold momentum
  rw [inner_add_left,real_inner_comm q (rawBank r z)]
  change ⟪(toDual ℝ (Space d)).symm _,q⟫_ℝ+_=_
  rw [toDual_symm_apply]
  rfl

theorem position_test {m d:ℕ}(f:State d (m+1)→ℝ)(J:Space d→ℝ)(z:State d (m+1))(q:Space d):
    ⟪position f J z,q⟫_ℝ=pos f q (fun y=>⟪gradient J y,q⟫_ℝ) z:=by
  unfold position
  rw [inner_add_left]
  change ⟪(toDual ℝ (Space d)).symm _,q⟫_ℝ+_=_
  rw [toDual_symm_apply]
  rfl

/-- This vector is literally the old native spatial score, so the strict
same-law global fourth bound can be used without changing score versions. -/
theorem absolute_id {m d:ℕ}(f:State d (m+1)→ℝ)(hf:ContDiff ℝ 2 f)
    (hp:∀z,0<f z)(z:State d (m+1)):
    absolute f z=gradient (fun y:Space d=>log (f (y,z.2))) z.1:=by
  let k:=ContinuousLinearMap.inl ℝ (Space d) (ArraySpace (m+1) d)
  have h:=VisitPostChartSpatialLaw.identity f (hf.differentiable (by norm_num)) hp
    (fun _ : Space d=>0) (differentiable_const _) z 0 0
  have hEq : absolute f z=(toDual ℝ (Space d)).symm ((absScore f z).comp k):=by
    change (toDual ℝ (Space d)).symm _=(toDual ℝ (Space d)).symm _
    congr 1
    ext q
    change absScore f z (((bc m d).symm (q,0)).1)=absScore f z (q,0)
    rw [show ((bc m d).symm (q,0)).1=(q,0) by rw [bx_eq]; rfl]
  rw [hEq]
  simpa only [add_zero,sub_zero,gradient_fun_const] using h.symm

/-- The true vector marks have finite fourth on the same original source.
The manuscript's sharper averaged L² prices are still obtained by the
original observed B_{p+2} factor, not by substituting this crude bound. -/
theorem actual {m d:ℕ}(μ:Measure (State d (m+1)))[IsProbabilityMeasure μ](hM:HasMoment μ)
    (f:State d (m+1)→ℝ)(hf:ContDiff ℝ 2 f)(hpos:∀z,0<f z)(h4:fourth μ f≠⊤)
    (J:Space d→ℝ){K:NNReal}(hJ:LipschitzWith K (gradient J)) :
    (∀r,Continuous (momentum f r) ∧ MemLp (momentum f r) 4 μ) ∧
    Continuous (absolute f) ∧ MemLp (absolute f) 4 μ ∧
    Continuous (position f J) ∧ MemLp (position f J) 4 μ:=by
  have cF:Continuous (absScore f):=(hf.log (fun x=>(hpos x).ne')).continuous_fderiv (by norm_num)
  have iF:=VisitTerminalRowMarkMoments.gradient μ f hf hpos h4
  have cA:Continuous (absolute f):=(reshape (ContinuousLinearMap.inl ℝ _ _)).continuous.comp cF
  have iA:MemLp (absolute f) 4 μ:=iF.continuousLinearMap_comp (reshape (ContinuousLinearMap.inl ℝ _ _))
  have hJ₀:LipschitzWith K (fun x=>gradient J x-gradient J 0):=by
    intro x y
    simpa only [edist_sub_right] using hJ x y
  have iJ₀:MemLp (fun z:State d (m+1)=>gradient J z.1-gradient J 0) 4 μ:=
    hJ₀.comp_memLp (by simp) ((idFour hM).continuousLinearMap_comp (ContinuousLinearMap.fst ℝ _ _))
  have iJ:MemLp (fun z:State d (m+1)=>gradient J z.1) 4 μ:=
    (iJ₀.add (memLp_const (gradient J 0))).ae_eq (ae_of_all _ (fun _=>by simp))
  exact ⟨fun r=>⟨((reshape (dir r)).continuous.comp cF).add (rawBank r).continuous,
      (iF.continuousLinearMap_comp (reshape (dir r))).add ((idFour hM).continuousLinearMap_comp (rawBank r))⟩,
    cA,iA,cA.add (hJ.continuous.comp continuous_fst),iA.add iJ⟩
end
end ColdStartV13.VisitTerminalOriginalPhaseVectors
#print axioms ColdStartV13.VisitTerminalOriginalPhaseVectors.actual
