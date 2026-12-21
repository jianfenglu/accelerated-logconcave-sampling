import ColdStartV13.VisitStackMixedScaledJetEnergy

namespace ColdStartV13.VisitStackPhysicalJetField
open ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGramGeometry ColdStartV13.VisitStackFlatRows
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramLinearRoutes
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackArrayScale ColdStartV13.VisitStackMixedScale
open ColdStartV13.VisitStackMixedCorrection ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackRawObservedEquation ColdStartV13.VisitStackMixedChronology
open ColdStartV13.VisitStackMixedScaledJetEnergy
open scoped NNReal ContDiff
noncomputable section
variable {d n : ℕ}
local notation "E" => V (Fin d)
local notation "A" => VisitStackProgramRoutes.Array E n
local notation "R" => Reads E n

theorem smooth_mono {k l : Reg} (hkl : k≤l) (P : Program E n) (h : smooth l P) :
    smooth k P := by
  induction P with
  | root a f => exact h.of_le hkl
  | block P a b f ih => exact ⟨ih h.1,h.2.of_le hkl⟩

def nativeRead (scale : Radii n) (P : Program E n) (y : E×A) : R :=
  let p := scaled scale P
  let S : A→L[ℝ]A := forward scale
  routed (Lx p) ((La p).comp S) ((Lb p).comp S) (observedArray P) y

def liftField (P : Program E n) (v : A) (y : E×A) : A :=
  fderiv ℝ (fun b=>observedArray P (y.1,b)) y.2 v-v

theorem nativeRead_reg {k : Reg} (scale : Radii n) (P : Program E n) (h : smooth k P) :
    ContDiff ℝ k (nativeRead scale P) := by
  let p := scaled scale P
  let S : A→L[ℝ]A := forward scale
  have h₁ := (Lx p).contDiff.comp (contDiff_fst : ContDiff ℝ k (Prod.fst : E×A→E))
  have h₂ := ((La p).comp S).contDiff.comp (contDiff_snd : ContDiff ℝ k (Prod.snd : E×A→A))
  have h₃ := ((Lb p).comp S).contDiff.comp (observed_reg P h)
  exact (h₁.add h₂).add h₃

theorem liftField_reg (P : Program E n) (h : smooth 2 P) (v : A) :
    ContDiff ℝ 1 (liftField P v) := by
  let F := observedArray P
  have hs := observed_reg P h
  have hD : ContDiff ℝ 1 (fderiv ℝ F) := hs.fderiv_right (by norm_num)
  have hEq : liftField P v=(fun y : E×A=>fderiv ℝ F y (0,v)-v) := by
    funext y
    change fderiv ℝ (fun b=>F (y.1,b)) y.2 v-v=_
    have hx := ((hs.differentiable (by norm_num) y).hasFDerivAt.comp y.2
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) y.1 y.2)).fderiv
    change fderiv ℝ (fun b=>F (y.1,b)) y.2 = (fderiv ℝ F y).comp (inr ℝ E A) at hx
    exact congrArg (fun c : A→L[ℝ]A=>c v-v) hx
  rw [hEq]
  exact (((ContinuousLinearMap.apply ℝ A ((0:E),v)).contDiff.comp hD).sub contDiff_const)

/-- The physical array lift depends on position through the actual
chronological read at the raw input α. The resulting derivative is
the exact preparation for holding the observed array fixed by taking
α to be the native chart inverse. -/
theorem selected_probe_scaled_jet {K : Type*} [Fintype K] (e : OrthonormalBasis K ℝ E)
    (scale : Radii n) (P : Program E n) {B : NNReal} (hp : smooth 2 P)
    (hR : unitRadii scale) (hw : weightsOk (scaled scale P)) (hb : mixedBlocks B scale P)
    (cap : (B:ℝ)*(2+2*(n:ℝ))≤1/4) (α : E→A) (x : E) (hα : DifferentiableAt ℝ α x) (v : A) :
    let p := scaled scale P
    let S : A→L[ℝ]A := forward scale
    let r := fun y=>nativeRead scale P (y,α y)
    let W := fun y=>liftField P v (y,α y)
    let D := fun y=>fderiv ℝ (primitive scale P) (r y)
    let Z := (La p+Lb p) (S v)+Lb p (S (W x))
    hsSq e ((flatten (d:=d)).comp (S.comp (fderiv ℝ W x)))≤4*(2*(n:ℝ)+1)*
      hsSq e ((flatten (d:=d)).comp (S.comp ((ContinuousLinearMap.apply ℝ A Z).comp (fderiv ℝ D x)))) := by
  intro p S r W D Z
  have hp₁ : smooth 1 P := smooth_mono (by norm_num) P hp
  have hm : DifferentiableAt ℝ (fun y : E=>(y,α y)) x := differentiableAt_id.prodMk hα
  have hD₀ : ContDiff ℝ 1 (fderiv ℝ (primitive scale P)) :=
    (primitive_reg scale P hp).fderiv_right (by norm_num)
  have hr : DifferentiableAt ℝ r x := by
    change DifferentiableAt ℝ ((nativeRead scale P) ∘ (fun y : E=>(y,α y))) x
    exact ((nativeRead_reg scale P hp₁).differentiable one_ne_zero (x,α x)).comp x hm
  have hd : DifferentiableAt ℝ D x := (hD₀.differentiable one_ne_zero (r x)).comp x hr
  have hW : DifferentiableAt ℝ W x := by
    change DifferentiableAt ℝ ((liftField P v) ∘ (fun y : E=>(y,α y))) x
    exact ((liftField_reg P hp v).differentiable one_ne_zero (x,α x)).comp x hm
  have hEq (y : E) : W y=D y (((La p+Lb p).comp S) v+Lb p (S (W y))) := by
    have h := derivative_native_equation scale P hp₁
      ((primitive_reg scale P hp₁).differentiable one_ne_zero) y (α y) v
    change W y=D y (((La p).comp S+(Lb p).comp S) v)+(D y).comp ((Lb p).comp S) (W y) at h
    have hComp : (La p).comp S+(Lb p).comp S=(La p+Lb p).comp S := by
      ext z
      rfl
    rw [hComp] at h
    rw [map_add]
    exact h
  exact physical_scaled_jet e scale P hR hw hb cap r W v hd.hasFDerivAt hW.hasFDerivAt hEq

#print axioms selected_probe_scaled_jet
end
end ColdStartV13.VisitStackPhysicalJetField
