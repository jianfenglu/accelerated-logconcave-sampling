import ColdStartV13.V0808GainGridNonzeroAdjoint
import ColdStartV13.V0808GainGridNativeRead
import ColdStartV13.VisitCoefficientNativeChartData
import ColdStartV13.VisitCoefficientActiveBudget
import ColdStartV13.VisitStackAuxiliaryWeightedN

/-! The Gaussian part of the exact nonzero-gain material residual on
its original two retained W/G coordinates, and its direct specialization
to the signed fitted chart and the same compact chronological read. -/
namespace ColdStartV13.V0808GainGridPairGaussian
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree (radius radius_bounds)
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitCoefficientFreshRefresh ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitCoefficientBlockExtraction ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientActiveBudget
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientNativeTwoFields (Nrow)
open ColdStartV13.VisitCoefficientMaterialAdjoint (residual)
open ColdStartV13.VisitCoefficientQuietDirections (chart)
open ColdStartV13.VisitCoefficientFreshPhysicalCenter (center)
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.VisitScheduledPhysicalScore (physicalN)
open ColdStartV13.VisitStackAuxiliaryWeightedN (fittedRows physical_score)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitTerminalFullArrayPack (pack)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select)
open ColdStartV13.VisitSubarrayCoordinates (keep)
open ColdStartV13.VisitFiniteRayEnvelope (centerRay)
open ColdStartV13.VisitLocalActualRayEnvelope (actualW actualG)
open ColdStartV13.V0808GainGridNonzeroAdjoint (R phi gauss phi_smooth inc_adj local_residual pA)
open scoped ContDiff RealInnerProductSpace
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "W" => V (Option Bool×Fin d)
local notation "Y" => X×X

def I (d : ℕ) : (Space d×Space d)→L[ℝ]V (Option Bool×Fin d) :=
   (includeBlock (some false)).comp (ContinuousLinearMap.fst ℝ (Space d) (Space d))+
   (includeBlock (some true)).comp (ContinuousLinearMap.snd ℝ (Space d) (Space d))
def slots (w g : X) : W := includeBlock (some false) w+includeBlock (some true) g

def Y0 (r : ℝ) (x w g : X) : W := includeBlock none (r⁻¹ • x)+slots w g

def tape (F : W→W→L[ℝ]W) (k : Option Bool×Fin d) (r : ℝ) (x : X) (a : Y) :=
   R d (phi F k (Y0 r x a.1 a.2))

theorem readport {m : ℕ} (i j : Fin m) (x : X) : readBlock i (port j x) = if i=j then x else 0 := by
  ext k
  change port j x (i,k) = _
  rw [port_at]
  split_ifs <;> rfl

theorem projection {p H : ℕ} (j : Fin (size p H)) : (localP (d:=d) j).comp (localP j).adjoint=(I d).comp (R d) := by
  let a := (noise j).castSucc
  let b := (active j).castSucc
  have hab : a≠b := fun h=>noise_ne_active j (Fin.castSucc_injective _ h)
  have ha : (readBlock (d:=d) a).adjoint=port a := by rw [←port_adj,ContinuousLinearMap.adjoint_adjoint]
  have hb : (readBlock (d:=d) b).adjoint=port b := by rw [←port_adj,ContinuousLinearMap.adjoint_adjoint]
  have hP : (localP (d:=d) j).adjoint=(port a).comp (projectBlock (some false))+(port b).comp (projectBlock (some true)) := by
    change (((includeBlock (some false)).comp (readBlock a)) + ((includeBlock (some true)).comp (readBlock b))).adjoint=_
    rw [map_add,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,inc_adj,inc_adj,ha,hb]
  ext1 z
  rw [ContinuousLinearMap.comp_apply,hP]
  change (includeBlock (some false)) (readBlock a (port a _+port b _))+(includeBlock (some true)) (readBlock b (port a _+port b _))=_
  simp only [map_add,readport,ite_eq_right hab,ite_eq_right hab.symm,zero_add,add_zero]
  rfl

theorem gaussian {p H : ℕ} (j : Fin (size p H)) (F : W→W→L[ℝ]W) (hF : ContDiff ℝ 2 F)
    (k : Option Bool×Fin d) (r : ℝ) (x : X) (a : Y) :
    let T := Y0 r x a.1 a.2
    gauss F (localP j) k T (slots a.1 a.2)=
      inner ℝ a.1 (tape F k r x a).1+inner ℝ a.2 (tape F k r x a).2-
        LinearMap.trace ℝ Y (fderiv ℝ (tape F k r x) a).toLinearMap := by
  intro T
  let D := fderiv ℝ (phi F k) T
  have hd : fderiv ℝ (tape F k r x) a=(R d).comp (D.comp (I d)) := by
    have hj := ((phi_smooth F hF k).differentiable (by decide) T).hasFDerivAt
    exact ((R d).hasFDerivAt.comp a (hj.comp a ((I d).hasFDerivAt.const_add (includeBlock none (r⁻¹ • x))))).fderiv
  have hi (v : W) : inner ℝ (slots a.1 a.2) v = inner ℝ a.1 ((R d) v).1 +inner ℝ a.2 ((R d) v).2 := by
    rw [slots,inner_add_left,←(includeBlock (ι:=Fin d) (some false)).adjoint_inner_right,←(includeBlock (ι:=Fin d) (some true)).adjoint_inner_right,inc_adj,inc_adj]
    rfl
  unfold gauss
  rw [projection,hd,hi]
  change _ -LinearMap.trace ℝ W ((D.comp (I d)).toLinearMap.comp (R d).toLinearMap)=_
  rw [LinearMap.trace_comp_comm']
  rfl

/-- The exact signed scheduled row, on a single original chronological
node: the Gaussian adjoint uses the true fitted Hessian, and the
momentum contraction uses the same compact raw rank-one covector. -/
theorem actual (C : Data d) (H : C.H=h+1) (w : N C.p h) (tm : Times)
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X) (ζ : Reduction C.p C.H)
    (s : ℝ) {p : ℝ} (hp : 10≤p) (g₀ h₀ : ℝ)
    (y : ArraySpace (Total C.p C.H+1) d) (k : Option Bool×Fin d)
    (B : ArraySpace (Total C.p C.H+1) d→ℝ)
    (K : ArraySpace (M C.p h) d→L[ℝ]ℝ) :
    let hA : Total C.p C.H+1=Total C.p (h+1)+1 := congrArg (fun j=>Total C.p j+1) H
    let y' : ArraySpace (Total C.p (h+1)+1) d := hA ▸ y
    let i := root C w
    let a := branch C H w
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let β := gain p
    let e := full β (retained C.p C.H ζ s)
    let e' : Fin (Total C.p (h+1)+1)→ℝ := hA ▸ e
    let I₀ := select (p:=C.p) (h:=h)
    let z₀ := draw g₀ h₀ (pack C.p h d (x,keep I₀ y'))
    let q := (centerRay C.frame g₀ h₀ w.val z₀,actualW w.val z₀,actualG g₀ h₀ w.val z₀)
    (∀ b,K b=inner ℝ (lift (e' ∘ I₀) (z μ β (normalizedRead β e' y'))) b) →
    let j := nodeSlot C i a
    let T := chart C.frame r x i.val l j
    let F := physicalN none r (fittedRows C.frame hr.1 hr.2 0 (pairWeights C.p r C.q C.L tm))
    let J := tape F k r q.1
    residual μ β e B (Nrow T (localP j) F k) y=B y-
      (inner ℝ q.2.1 (J q.2).1+inner ℝ q.2.2 (J q.2).2-
         LinearMap.trace ℝ Y (fderiv ℝ J q.2).toLinearMap)+
      (K.comp (V0808GainGridNativeRead.compactPair w)) (J q.2) := by
  intro hA y' i a l r hr β e e' I₀ z₀ q hK j T F J
  have hQ : q=(center C.frame x i.val l y,readBlock (noise j).castSucc y,
      readBlock (active j).castSucc y) :=
    V0808GainGridNativeRead.triple C H w g₀ h₀ x y
  have read_cast {n m : ℕ} (q : n=m) (aa : Fin n→ℝ) (b : ArraySpace n d) :
      normalizedRead β (q ▸ aa : Fin m→ℝ) (q ▸ b : ArraySpace m d)=normalizedRead β aa b := by
    subst m
    rfl
  have hRead : normalizedRead β e' y'=normalizedRead β e y := read_cast hA e y
  have hs (b : ArraySpace (M C.p h) d) :
      K b=inner ℝ (lift (e' ∘ I₀) (z μ β (normalizedRead β e y))) b := by
    rw [←hRead]
    exact hK b
  have hPA : K.comp (V0808GainGridNativeRead.compactPair w)=pA μ β e j y :=
    V0808GainGridNativeRead.covector C H w e (z μ β (normalizedRead β e y)) K hs
  obtain ⟨hT,_,_,hclosed,_,_,_⟩ := VisitCoefficientNativeChartData.native C x r i.val l j
    (slot_at C i a) ζ β s 1
  have hcl : (fderiv ℝ T y).comp (localP j).adjoint=(localP j).comp (localP j).adjoint :=
    ContinuousLinearMap.ext (hclosed y)
  have h₉₀ : 90≤C.A := by have := C.hA; omega
  obtain ⟨f,hf,hd,hiD⟩ := (physical_score h₉₀ C.k16 rfl C.cut C.hk hr.1 hr.2 C.hU C.hsc C.hlip
    C.x₀ C.hmode (0:X) tm (0:W)).1
  have hF : ContDiff ℝ 2 F :=
    (VisitCoefficientScoreSmooth.physical none r _ f hf hd hiD).of_le (by simp)
  rw [local_residual μ (physical_gain hp).2.2 e B T j F k y (hT.differentiable (by simp) y) hF hcl]
  let u := center C.frame x i.val l y
  let b : Y := (readBlock (noise j).castSucc y,readBlock (active j).castSucc y)
  have hT₀ : T y=Y0 r u b.1 b.2 := rfl
  have hP₀ : localP j y=slots b.1 b.2 := rfl
  have hq : q=(u,b) := hQ
  dsimp only [J]
  rw [hq,hPA,hT₀,hP₀,gaussian j F hF k r u b]
  rfl

end
end ColdStartV13.V0808GainGridPairGaussian
