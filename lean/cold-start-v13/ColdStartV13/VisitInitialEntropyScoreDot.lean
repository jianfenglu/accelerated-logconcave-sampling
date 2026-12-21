import ColdStartV13.VisitInitialEntropyMaterial
import ColdStartV13.VisitInitialPhysicalCotangent
import ColdStartV13.VisitTestedScorePrice
import ColdStartV13.VisitCoefficientInitialPiolaLift
import ColdStartV13.VisitInitialEntropyOriginalFibre

namespace ColdStartV13.VisitInitialEntropyScoreSplit
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitChartContinuity ColdStartV13.VisitChartDivergence
open ColdStartV13.VisitTimeChartJacobi ColdStartV13.VisitInitialEntropyMaterial
open ColdStartV13.VisitInitialReferencePDE ColdStartV13.VisitMovingRelativeNativeScore
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitFullArrayChart
open scoped RealInnerProductSpace
noncomputable section

variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "E" => State d n

theorem raw_pull (P : Measure X) [IsProbabilityMeasure P] (R : X→L[ℝ]A)
    (T : ℝ×E→E) (hT : Differentiable ℝ T) (t : ℝ) (ht : 0<1-t^2)
    (C : E≃E) (he : ∀y,C y=T (t,y)) (hC : Differentiable ℝ C) (hi : Differentiable ℝ C.symm)
    (f : E→ℝ) (hf : ∀y,0<f y) :
    (fun y=>Real.log (obs C f (C y)/rdens P R t (C y)))=
      fun y=>Real.log (f y/rdens P R 0 y)+j P R T t y := by
  have hP (r : ℝ) (hr : 0<1-r^2) (y : E) : 0<rdens P R r y :=
    (VisitTestedScorePrice.reference_ratio P hr (r • R.adjoint)).pos y
  have hObs (y) : 0<obs C f (C y) := mul_pos
    (abs_pos.mpr (det_inverse hi hC (C y)).1) (hf _)
  funext y
  have h := congrFun (log_pull hC hi f (fun y=>(hf y).ne')) y
  change Real.log (obs C f (C y))=Real.log (f y)-logdet C y at h
  have hJ : fderiv ℝ C y=jac T t y := by rw [show ⇑C=(fun z=>T (t,z)) from funext he,jac_slice hT]
  rw [Real.log_div (hObs y).ne' (hP t ht (C y)).ne',
    Real.log_div (hf y).ne' (hP 0 (by norm_num) y).ne',h]
  simp only [j,logdet,hJ,←he]
  ring

theorem active (R : X→L[ℝ]A) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (G : X×X→X) (hG : Differentiable ℝ G) (y : E) (v : X) :
    fderiv ℝ (replaceRow R (fun x z=>G (x,z))) y (0,R v)=
      (0,R (fderiv ℝ (fun z=>G (y.1,z)) (R.adjoint y.2) v)) := by
  let K : E→L[ℝ](X×X) := (fst ℝ X A).prod (R.adjoint.comp (snd ℝ X A))
  let P := fderiv ℝ G (K y)
  have hx : R.adjoint (R v)=v := DFunLike.congr_fun hR v
  have hIns : HasFDerivAt (fun a : X=>((K y).1,a)) (inr ℝ X X) (K y).2 :=
    hasFDerivAt_prodMk_right (𝕜:=ℝ) (K y).1 (K y).2
  have hZ := ((hG (K y)).hasFDerivAt.comp (K y).2 hIns).fderiv
  change fderiv ℝ (fun a=>G (y.1,a)) (R.adjoint y.2)=P.comp (inr ℝ X X) at hZ
  have hJ := (((fst ℝ X A).hasFDerivAt).prodMk ((snd ℝ X A).hasFDerivAt.add
    (R.hasFDerivAt.comp y (((hG (K y)).hasFDerivAt.comp y K.hasFDerivAt).sub
      (R.adjoint.comp (snd ℝ X A)).hasFDerivAt)))).fderiv
  change fderiv ℝ (replaceRow R (fun x z=>G (x,z))) y =
    (fst ℝ X A).prod (snd ℝ X A+R.comp (P.comp K-R.adjoint.comp (snd ℝ X A))) at hJ
  rw [hJ]
  change (0,R v+R (P (0,R.adjoint (R v))-R.adjoint (R v)))=
    (0,R (fderiv ℝ (fun z=>G (y.1,z)) (R.adjoint y.2) v))
  rw [hx,hZ]
  change (0,R v+R (P (0,v)-v))=(0,R (P (0,v)))
  rw [←map_add]
  congr 2
  abel

theorem inverse_active (R : X→L[ℝ]A) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (D : X→X≃X) (hD : Differentiable ℝ (fun z : X×X=>D z.1 z.2))
    (hiD : Differentiable ℝ (fun z : X×X=>(D z.1).symm z.2))
    (C : E≃E) (hC : Differentiable ℝ C) (hi : Differentiable ℝ C.symm)
    (he : ∀y,C y=replaceRow R (fun x z=>D x z) y) (y : E) (v : X) :
    let w := fderiv ℝ (D y.1).symm (D y.1 (R.adjoint y.2)) v
    fderiv ℝ C.symm (C y) (0,R v)=(0,R w) := by
  intro w
  have hD' : Differentiable ℝ (D y.1) :=
    hD.comp ((contDiff_const.prodMk contDiff_id : ContDiff ℝ 1 (fun z : X=>(y.1,z))).differentiable_one)
  have hiD' : Differentiable ℝ (D y.1).symm :=
    hiD.comp ((contDiff_const.prodMk contDiff_id : ContDiff ℝ 1 (fun z : X=>(y.1,z))).differentiable_one)
  have hd := DFunLike.congr_fun (pointwise_inverse (D y.1) hD' hiD' (R.adjoint y.2)).1 v
  change fderiv ℝ (D y.1) (R.adjoint y.2) w=v at hd
  have ha := active R hR (fun z=>D z.1 z.2) hD y w
  rw [←show ⇑C=replaceRow R (fun x z=>D x z) from funext he] at ha
  change fderiv ℝ C y (0,R w)=(0,R (fderiv ℝ (D y.1) (R.adjoint y.2) w)) at ha
  rw [hd] at ha
  have hh := DFunLike.congr_fun (pointwise_inverse C hC hi y).2 ((0,R w):E)
  change fderiv ℝ C.symm (C y) (fderiv ℝ C y (0,R w))=(0,R w) at hh
  rwa [ha] at hh

theorem split (R : X→L[ℝ]A) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (D : X→X≃X) (hD : Differentiable ℝ (fun z : X×X=>D z.1 z.2))
    (hiD : Differentiable ℝ (fun z : X×X=>(D z.1).symm z.2))
    (C : E≃E) (hC : Differentiable ℝ C) (hi : Differentiable ℝ C.symm)
    (he : ∀y,C y=replaceRow R (fun x z=>D x z) y)
    (L L₀ J : E→ℝ) (hL : Differentiable ℝ L) (hL₀ : Differentiable ℝ L₀) (hJ : Differentiable ℝ J)
    (HP : L ∘ C=fun z=>L₀ z+J z) (y : E) (v z : X) (s : ℝ)
    (hRaw : ∀ w,fderiv ℝ L₀ y (0,R w)=s*inner ℝ z w) :
    let w := fderiv ℝ (D y.1).symm (D y.1 (R.adjoint y.2)) v
    fderiv ℝ L (C y) (0,R v)=s*inner ℝ z v+
      (fderiv ℝ J y (0,R w)+s*inner ℝ z (w-v)) := by
  intro w
  have hLeft := ((hL (C y)).hasFDerivAt.comp y (hC y).hasFDerivAt).fderiv
  have hRight := ((hL₀ y).hasFDerivAt.add (hJ y).hasFDerivAt).fderiv
  have hh : fderiv ℝ (L ∘ C) y=(fderiv ℝ L₀ y)+(fderiv ℝ J y) := by
    rw [HP]; exact hRight
  have H := DFunLike.congr_fun (hLeft.symm.trans hh) ((0,R w):E)
  have hi' := inverse_active R hR D hD hiD C hC hi he y v
  have hv := DFunLike.congr_fun (pointwise_inverse C hC hi y).1 ((0,R v):E)
  change fderiv ℝ C y (fderiv ℝ C.symm (C y) (0,R v))=(0,R v) at hv
  rw [hi'] at hv
  change fderiv ℝ L (C y) (fderiv ℝ C y (0,R w))=fderiv ℝ L₀ y (0,R w)+fderiv ℝ J y (0,R w) at H
  rw [hv,hRaw] at H
  rw [H,inner_sub_right]
  ring

#print axioms raw_pull
#print axioms active
#print axioms inverse_active
#print axioms split
end
end ColdStartV13.VisitInitialEntropyScoreSplit


namespace ColdStartV13.VisitInitialEntropyDot
open Finset ContinuousLinearMap
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.ImplicitRowBlockLift (projectBlock_basis)
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitCoefficientInitialPiolaLift
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Y" => (X×X)

/-- Contract exactly the marked momentum coordinates in the native
finite dimension, with no change of basis or auxiliary hypothesis. -/
theorem actual (M : Y→L[ℝ]ℝ) (K : Y→L[ℝ]Y) (zβ Δ : X) (s : ℝ) :
    let A := fun j : Fin d=>VisitCoefficientInitialPiolaLift.split (basisDir (true,j))
    M (K (0,Δ))+s*inner ℝ zβ ((K (0,Δ)).2-Δ)
      =∑ j : Fin d, (M (K (A j))+s*inner ℝ zβ ((K (A j)).2-(A j).2))*Δ j := by
  intro A
  let I := ContinuousLinearMap.inr ℝ X X
  let S := ContinuousLinearMap.snd ℝ X X
  let L := M.comp K+s • (innerSL ℝ zβ).comp (S.comp K-S)
  have hA (j : Fin d) : A j=I (basisDir j) := by
    change (ColdStartV13.ImplicitRowBlockLift.projectBlock false (basisDir (true,j)),
      ColdStartV13.ImplicitRowBlockLift.projectBlock true (basisDir (true,j)))=(0,basisDir j)
    simp [projectBlock_basis]
  have hX : ∑ j : Fin d, Δ j • basisDir j=Δ := by
    simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,basisDir] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr Δ
  have hY : ∑ j : Fin d, Δ j • A j=(0,Δ) := by
    simpa only [map_sum,map_smul,hA,I,ContinuousLinearMap.inr_apply] using congrArg I hX
  have hL (v : Y) : L v=M (K v)+s*inner ℝ zβ ((K v).2-v.2) := by
    simp [L,S,innerSL_apply_apply,inner_sub_right,smul_eq_mul]
  have h := congrArg L hY
  simp only [map_sum,map_smul] at h
  simp only [hL,smul_eq_mul] at h
  rw [←h]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

#print axioms actual
end
end ColdStartV13.VisitInitialEntropyDot


namespace ColdStartV13.VisitInitialEntropyScoreDot
open Set Finset ContinuousLinearMap
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitFullArrayChart ColdStartV13.VisitChartContinuity
open ColdStartV13.VisitInitialEntropyScoreSplit ColdStartV13.VisitInitialEntropyDot
open ColdStartV13.VisitCoefficientInitialPiolaLift ColdStartV13.VisitFreshOutputEnergy
open ColdStartV13.VisitFreshPiola ColdStartV13.VisitInitialEntropyOriginalFibre
open ColdStartV13.VisitCoefficientInitialNativeLag ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitInitialLagMarkedEnergy
open scoped ENNReal
noncomputable section

variable {d n : ℕ}
local notation "X" => Space d
local notation "E" => State d n

/-- On the vertical physical block, the very lifted derivative used
by the retained array adjoint equals the native inverse root row. -/
theorem lift_vertical (D : X→X≃X)
    (hD : Differentiable ℝ (fun y : X×X=>D y.1 y.2))
    (hi : Differentiable ℝ (fun y : X×X=>(D y.1).symm y.2)) (x z v : X) :
    liftMap (fun y : X×X=>D y.1 y.2) (x,z) (0,v)=
      (0,fderiv ℝ (D x).symm (D x z) v) := by
  let ψ := fun y : X×X=>D y.1 y.2
  have hD' : Differentiable ℝ (D x) :=
    hD.comp ((contDiff_const.prodMk contDiff_id : ContDiff ℝ 1 (fun a : X=>(x,a))).differentiable_one)
  have hi' : Differentiable ℝ (D x).symm :=
    hi.comp ((contDiff_const.prodMk contDiff_id : ContDiff ℝ 1 (fun a : X=>(x,a))).differentiable_one)
  have hJac : jac ψ (x,z)=fderiv ℝ (D x) z := by
    have h := ((hD (x,z)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right (𝕜:=ℝ) x z)).fderiv
    exact h.symm
  have hInv := VisitChartDivergence.pointwise_inverse (D x) hD' hi' z
  let J := fderiv ℝ (D x) z
  let I := fderiv ℝ (D x).symm (D x z)
  let G : (X→L[ℝ]X)ˣ := ⟨J,I,hInv.1,hInv.2⟩
  have hR : Ring.inverse (jac ψ (x,z))=I := by
    rw [hJac]
    exact Ring.inverse_unit G
  rw [liftMap_apply]
  change (0,Ring.inverse (jac ψ (x,z)) (v-(fderiv ℝ ψ (x,z)) (0,0)))=
    (0,I v)
  rw [hR,show ((0,0):X×X)=0 from rfl,map_zero,sub_zero]

/-- Split the actual Eulerian score action on the same physical
velocity into p_A·Δ and the full true marked dot product. The
gauge input is just the native literal chart identity, not a
new analytical bound. -/
theorem actual (C₀ : Data d) (t : ℝ) (θ : X→X≃ᵐX)
    (R : X→L[ℝ]ArraySpace n d) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (D : X→X≃X) (hθ : ∀x z,D x z=θ x z)
    (hD : Differentiable ℝ (fun y : X×X=>D y.1 y.2))
    (hiD : Differentiable ℝ (fun y : X×X=>(D y.1).symm y.2))
    (C : E≃E) (hC : Differentiable ℝ C) (hi : Differentiable ℝ C.symm)
    (he : ∀y,C y=replaceRow R (fun x z=>D x z) y)
    (L L₀ J : E→ℝ) (hL : Differentiable ℝ L) (hL₀ : Differentiable ℝ L₀)
    (hJ : Differentiable ℝ J) (HP : L ∘ C=fun y=>L₀ y+J y)
    (hGauge : ∀y,J y=logChart C₀ t θ (y.1,R.adjoint y.2))
    (hLog : Differentiable ℝ (logChart C₀ t θ)) (y : E) (zβ : X) (s : ℝ)
    (hRaw : ∀v,fderiv ℝ L₀ y (0,R v)=s*inner ℝ zβ v) :
    let z₀ := R.adjoint y.2
    let Δ := mark C₀.frame t y.1 z₀ .delta
    ENNReal.ofReal |fderiv ℝ L (C y) (0,R Δ)-s*inner ℝ zβ Δ|=
      slotProduct C₀ t y.1 s θ z₀ zβ := by
  intro z₀ Δ
  let ψ := fun w : X×X=>θ w.1 w.2
  let A := fun i : Fin d=>VisitCoefficientInitialPiolaLift.split (basisDir (true,i))
  let K := liftMap ψ (y.1,z₀)
  let M := fderiv ℝ (logChart C₀ t θ) (y.1,z₀)
  let P := (fst ℝ X (ArraySpace n d)).prod (R.adjoint.comp (snd ℝ X (ArraySpace n d)))
  let w := fderiv ℝ (D y.1).symm (D y.1 z₀) Δ
  have hLift := lift_vertical D hD hiD y.1 z₀ Δ
  rw [show (fun w : X×X=>D w.1 w.2)=ψ from funext (fun w=>hθ w.1 w.2)] at hLift
  change K (0,Δ)=(0,w) at hLift
  have hJv : fderiv ℝ J y (0,R w)=M (0,w) := by
    have hh := ((hLog (P y)).hasFDerivAt.comp y P.hasFDerivAt).fderiv
    change fderiv ℝ (logChart C₀ t θ ∘ P) y=M.comp P at hh
    rw [show J=logChart C₀ t θ ∘ P from funext hGauge,hh]
    change M (0,R.adjoint (R w))=_
    rw [←ContinuousLinearMap.comp_apply,hR,id_apply]
  have hSplit := VisitInitialEntropyScoreSplit.split R hR D hD hiD C hC hi he L L₀ J
    hL hL₀ hJ HP y Δ zβ s hRaw
  change fderiv ℝ L (C y) (0,R Δ)=s*inner ℝ zβ Δ+(fderiv ℝ J y (0,R w)+s*inner ℝ zβ (w-Δ)) at hSplit
  rw [hSplit,hJv,add_sub_cancel_left]
  have hh := VisitInitialEntropyDot.actual M K zβ Δ s
  dsimp only at hh
  rw [hLift] at hh
  change ENNReal.ofReal |M (0,w)+s*inner ℝ zβ (w-Δ)|=
    ENNReal.ofReal |∑ j : Fin d,(M (K (A j))+s*inner ℝ zβ ((K (A j)).2-(A j).2))*Δ j|
  exact congrArg (fun x : ℝ=>ENNReal.ofReal |x|) hh

#print axioms lift_vertical
#print axioms actual
end
end ColdStartV13.VisitInitialEntropyScoreDot
