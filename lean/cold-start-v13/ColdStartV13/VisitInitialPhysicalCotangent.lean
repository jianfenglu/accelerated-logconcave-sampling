import ColdStartV13.VisitInitialPositionCotangent
import ColdStartV13.VisitInitialOutputMarkedEnergy
import ColdStartV13.VisitFullArrayThirdChart
import ColdStartV13.VisitLiteralTimeVelocity
import ColdStartV13.VisitInitialTrueMarkPrices

namespace ColdStartV13.VisitInitialPhysicalCotangent
open ColdStartV13.VisitInitialPositionCotangent ColdStartV13.VisitChartDivergence
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitFullArrayChart ColdStartV13.VisitLiteralTimeVelocity
open ColdStartV13.VisitRootMomentumInverse ColdStartV13.VisitInitialTrueMarkPrices
open ColdStartV13.VisitInitialOutputMarkedEnergy ColdStartV13.VisitInitialPhysicalMarks
open ColdStartV13.VisitInitialMarkedReadWeights ColdStartV13.VisitFreshPhysicalSplit
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableBounds ColdStartV13.VisitGrid
open ContinuousLinearMap
open scoped ContDiff BigOperators
noncomputable section
variable {d n m : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => State d n

theorem initial_is_b (F : Frame m q L X) (hm : 1≤m) (t : ℝ) (x z : X) :
    initialMomentumAt F hm ((2*t,x),z)=B F t x z := by
  have h := congrFun (is_mark F hm t false) (x,z)
  simp [term,VisitInitialPhysicalMarks.read,twoBlock_fst,twoBlock_snd] at h
  change -(∑ j,primitiveWeight m hm (2*t) j • F.force (rootRadius m j) (F.rootSolve x z j)) =
    B F t x z-z at h
  change z-(∑ j,primitiveWeight m hm (2*t) j • F.force (rootRadius m j) (F.rootSolve x z j)) =
    B F t x z
  rw [sub_eq_add_neg,h]
  abel

/-- Exact inverse position correction in the physically replaced row,
not the raw-X derivative or an inverse computed after dropping the spare. -/
theorem row_correction (C : S≃S) (hC : Differentiable ℝ C) (hi : Differentiable ℝ C.symm)
    (R : X→L[ℝ]A) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (G : X×X→X) (hG : Differentiable ℝ G)
    (hChart : ∀ z,C z=replaceRow R (fun x a=>G (x,a)) z)
    (z : S) (v a : X)
    (ha : fderiv ℝ (fun w=>G (z.1,w)) (R.adjoint z.2) a =
      fderiv ℝ (fun x=>G (x,R.adjoint z.2)) z.1 v) :
    correction C (v,0) z=(0,R a) := by
  let M := R.adjoint
  let K : S→L[ℝ](X×X) := (fst ℝ X A).prod (M.comp (snd ℝ X A))
  let P := fderiv ℝ G (K z)
  let u : S := (v,-R a)
  have hZ := ((hG (K z)).hasFDerivAt.comp (K z).2
    (hasFDerivAt_prodMk_right (𝕜:=ℝ) (K z).1 (K z).2)).fderiv
  have hX := ((hG (K z)).hasFDerivAt.comp (K z).1
    (hasFDerivAt_prodMk_left (𝕜:=ℝ) (K z).1 (K z).2)).fderiv
  have eZ : fderiv ℝ (fun w=>G (z.1,w)) (M z.2) a = P (0,a) :=
    congrArg (fun E : X→L[ℝ]X=>E a) hZ
  have eX : fderiv ℝ (fun x=>G (x,M z.2)) z.1 v = P (v,0) :=
    congrArg (fun E : X→L[ℝ]X=>E v) hX
  rw [eZ,eX] at ha
  have hP : P (v,-a)=0 := by
    rw [show (v,-a)=((v,0):(X×X))-(0,a) by simp,map_sub,ha,sub_self]
  have hRa : M (R a)=a := DFunLike.congr_fun hR a
  have hGC := ((hG (K z)).hasFDerivAt.comp z K.hasFDerivAt)
  have hMa := (M.comp (snd ℝ X A)).hasFDerivAt (x:=z)
  have hV := (R.hasFDerivAt.comp z (hGC.sub hMa))
  have hd := ((fst ℝ X A).hasFDerivAt.prodMk
    ((snd ℝ X A).hasFDerivAt.add hV)).fderiv
  change fderiv ℝ (fun y : S=>replaceRow R (fun x b=>G (x,b)) y) z =
    (fst ℝ X A).prod (snd ℝ X A+R.comp (P.comp K-M.comp (snd ℝ X A))) at hd
  rw [show (fun y : S=>replaceRow R (fun x b=>G (x,b)) y)=⇑C from funext (fun y=>(hChart y).symm)] at hd
  have hu : fderiv ℝ C z u=(v,0) := by
    rw [hd]
    change (v,-R a+R (P (v,M (-R a))-M (-R a)))=(v,0)
    rw [map_neg,hRa,hP,zero_sub,neg_neg,neg_add_cancel]
  have hInv := DFunLike.congr_fun (pointwise_inverse C hC hi z).2 u
  change fderiv ℝ C.symm (C z) (fderiv ℝ C z u)=u at hInv
  rw [hu] at hInv
  change ((v,0):S)-fderiv ℝ C.symm (C z) (v,0)=(0,R a)
  rw [hInv]
  simp [u]

theorem actual_row_correction (F : Frame m q L X) (hm : 1≤m) (t : ℝ)
    (C : S≃S) (hC : Differentiable ℝ C) (hi : Differentiable ℝ C.symm)
    (R : X→L[ℝ]A) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (hG : Differentiable ℝ (Function.uncurry (B F t)))
    (hChart : ∀ z,C z=chartT F hm R (t,z)) (z : S) (v a : X)
    (ha : fderiv ℝ (B F t z.1) (R.adjoint z.2) a =
      fderiv ℝ (fun x=>B F t x (R.adjoint z.2)) z.1 v) :
    correction C (v,0) z=(0,R a) := by
  apply row_correction C hC hi R hR (Function.uncurry (B F t)) hG _ z v a ha
  intro y
  rw [hChart]
  change replaceRow R (fun x w=>initialMomentumAt F hm ((2*t,x),w)) y =
    replaceRow R (fun x w=>B F t x w) y
  rw [show (fun x w=>initialMomentumAt F hm ((2*t,x),w))=(fun x w=>B F t x w)
    from funext (fun x=>funext (initial_is_b F hm t x))]

#print axioms initial_is_b
#print axioms row_correction
#print axioms actual_row_correction
end
end ColdStartV13.VisitInitialPhysicalCotangent
