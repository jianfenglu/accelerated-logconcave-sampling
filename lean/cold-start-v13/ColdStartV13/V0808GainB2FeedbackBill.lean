import ColdStartV13.ImplicitRowBlockHessian
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainB2JetTools
import ColdStartV13.VisitStackBlockEnergySplit
import ColdStartV13.VisitStackLocalNativeHessian
import ColdStartV13.VisitStackMixedBlockJet
import ColdStartV13.VisitStackNativeLeaves
import ColdStartV13.VisitStackProgramLinearRoutes
import ColdStartV13.VisitStackPureLocalRowPrice
import ColdStartV13.VisitStackRoutedSmall

/-! The chronological Hessian estimate on the actual Lb ∘ S feedback range. Its root is identically zero; each remaining physical padded row has the original scheduled cube cap. Adapted from the pinned native sources at 0624dece without importing the independent pure estimate. -/
namespace ColdStartV13.V0808GainB2FeedbackBill.BlockReferenceCap
open Finset ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
noncomputable section
universe u
variable {B I : Type u} [Fintype B] [Fintype I]

/-- Orthogonal block projection decomposes the native Euclidean
energy exactly. This prevents a within-block dimension penalty
when the actual error feeds back through the stack. -/
theorem project_energy (w : V (B×I)) :
    (∑ b, ‖projectBlock b w‖^2)=‖w‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,projectBlock_apply,Fintype.sum_prod_type]

/-- Uniform actual curvature bound on each shared spatial block
transfers without a new slot-dependent coefficient. -/
theorem reference_bound (H : (I→ℝ)→ℝ) {M : ℝ}
    (h : ∀ x,H x≤M*‖WithLp.toLp 2 x‖^2) (w : V (B×I)) :
    blockReference H (fun j=>w j)≤M*‖w‖^2 := by
  unfold blockReference
  rw [←project_energy w,mul_sum]
  apply Finset.sum_le_sum
  intro b _
  have eq : WithLp.toLp 2 (fun i=>w (b,i))=projectBlock b w := by
    apply PiLp.ext
    intro i
    exact (projectBlock_apply b w i).symm
  exact (h _).trans_eq (by rw [eq])

#print axioms reference_bound
end
end ColdStartV13.V0808GainB2FeedbackBill.BlockReferenceCap

namespace ColdStartV13.V0808GainB2FeedbackBill.RootReadPart
open ContinuousLinearMap
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramLinearRoutes
open ColdStartV13.VisitStackScaledPath
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Initial slice of the physical source-read stack, even in a
long ancestry. Its local block cannot read any observed ancestor. -/
def rootRead : {n : ℕ}→Reads E n→E×E
  | 0, z=>z
  | _n+1, z=>rootRead z.1

theorem readInputs_root {n : ℕ} (P : Program E n) (x : E) (a b : Array E n) :
    rootRead (readInputs P x a b)=rootRead (readInputs P x a 0) := by
  induction P with
  | root r f => rfl
  | block P a₀ b₀ f ih => exact ih a.1 b.1

theorem Lb_root_zero {n : ℕ} (P : Program E n) (v : Array E n) :
    rootRead (Lb P v)=0 := by
  change rootRead (allReads P (0,0,v))=0
  rw [allReads_eq,readInputs_root,←allReads_eq]
  have he : allReads P (0,0,0)=0 := map_zero _
  rw [he]
  clear he P v
  induction n with
  | zero => rfl
  | succ n ih => exact ih

#print axioms Lb_root_zero
end
end ColdStartV13.V0808GainB2FeedbackBill.RootReadPart

namespace ColdStartV13.V0808GainB2FeedbackBill.RoughLocalSecond
open Set Finset MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGramGeometry ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.ForceMixing
open ColdStartV13.VisitLocalAugmentedReadoutJets ColdStartV13.VisitLocalAugmentedClockRows
open ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshPhysicalTriple
open ColdStartV13.VisitStackLocalNativeHessian ColdStartV13.VisitStackLocalBankMatch
open ColdStartV13.VisitStackPureLocalRowPrice ColdStartV13.VisitScheduledInverseScore
open ColdStartV13.V0808GainB2FeedbackBill.BlockReferenceCap ColdStartV13.V0808GainB2JetTools.ProjectedJet
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "S" => Triple (Fin d)

/-- The actual weighted local derivative may also test the
propagated non-pure correction. The exact comparison-cube curvature
cap gives the ambient operator estimate; stored row radius is
still canceled and no basis cardinality is charged. -/
theorem rough_local {B K s : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : E→ℝ} {κ r : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) (u : Times) (b : Bool)
    {X I : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [CompleteSpace X] [Fintype I]
    (e : OrthonormalBasis I ℝ X) (α : X→S) (x : X) (hα : DifferentiableAt ℝ α x) (w : S) :
    let a := Precision.a B K
    let q := Precision.q B K
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let g := fun y : S=>includeBlock (some b) (onePair b (correction F hr hr1 u y.1 (r⁻¹ • y.2)))
    hsSq e (r • fderiv ℝ (fun y=>fderiv ℝ g (α y) w) x)≤
      81*(priceC q*a)^2*(Fintype.card (Cube (s*B)):ℝ)*‖fderiv ℝ α x‖^2*‖w‖^2 := by
  intro a q F g
  let μ := gibbs (scaledPotential U a)
  let H := localGram F hr hr1 μ u (α x)
  let P : S→L[ℝ]VisitLocalAugmentedReadoutJets.Joint (Fin d) := physicalPack r
  let G := fun j : Fin d→ℝ=>H (WithLp.toLp 2 j) (WithLp.toLp 2 j)
  let M := (Fintype.card (Cube (s*B)):ℝ)
  have ha : 0<a := Precision.a_pos (by omega)
  have hQ := scheduled_row_inputs hB hK hdy hCut
  have hqp : 0<q := hQ.2.1
  have hqh : q≤1/2 := hQ.2.2.1
  have hL : 2≤(Precision.bits B K s:ℝ) := hQ.2.2.2.1
  have hCurv (v : Fin d→ℝ) :
      0≤G v ∧ G v/a≤M*‖WithLp.toLp 2 v‖^2 := by
    let z : E := WithLp.toLp 2 v
    let Y := physicalReadRows F hr hr1 0 (pairWeights (s*B) r q (Precision.bits B K s) u)
    have hRow (i : Cube (s*B)) :
        0≤smoothHessian μ (physicalClockRadius (s*B) q (Precision.bits B K s) r (.inl i))
          (Y (P (α x)) (.inl i)) z z ∧
        smoothHessian μ (physicalClockRadius (s*B) q (Precision.bits B K s) r (.inl i))
          (Y (P (α x)) (.inl i)) z z≤a*‖z‖^2 := by
      have hq₂ : q^2≤1/2 := by nlinarith [sq_nonneg q]
      have hi := scale_bounds (p:=s*B) (sq_pos_of_pos hqp) hq₂ hL i
      let ρ := physicalClockRadius (s*B) q (Precision.bits B K s) r (.inl i)
      have hρ : 0<ρ := mul_pos hr hi.1
      have hρ' : ρ≤1 := (mul_le_mul_of_nonneg_left hi.2 hr.le).trans_eq (mul_one r) |>.trans hr1
      have hκ : 0<κ := by linarith
      have hh := (v13_normalized_posterior_curvature hk ha hρ hρ' hsc (hU.differentiable one_ne_zero)
        hLip x₀ hmode).2.1 (Y (P (α x)) (.inl i)) z
      exact ⟨(show 0≤a/(κ+a)*‖z‖^2 by positivity).trans hh.1,hh.2⟩
    change 0≤H z z ∧ H z z/a≤M*‖z‖^2
    rw [localGram_read]
    refine ⟨sum_nonneg (fun i _=>(hRow i).1),(div_le_iff₀ ha).2 ?_⟩
    have hh := sum_le_sum (fun i (_ : i ∈ Finset.univ)=>(hRow i).2)
    exact hh.trans_eq (by simp [M]; ring)
  have hR : 0≤blockReference (fun j=>G j/a) (P w) :=
    blockReference_nonneg _ (fun j=>div_nonneg (hCurv j).1 ha.le) _
  have hM : blockReference (fun j=>G j/a) (P w)≤M*‖P w‖^2 :=
    reference_bound _ (fun j=>(hCurv j).2) (P w)
  let G₁ : (Fin d→ℝ)→ℝ := fun j=>∑ i : Cube (s*B),smoothHessian μ
    (physicalClockRadius (s*B) q (Precision.bits B K s) r (.inl i))
    (physicalReadRows F hr hr1 0 (pairWeights (s*B) r q (Precision.bits B K s) u)
      (P (α x)) (.inl i)) (WithLp.toLp 2 j) (WithLp.toLp 2 j)
  have eG : G₁=G := funext fun j=>(localGram_read F hr hr1 μ u (α x) (WithLp.toLp 2 j)).symm
  let D := fderiv ℝ (fun y=>fderiv ℝ g (α y) w) x
  have h := (physical_rows hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode u b e α x hα w).2
  change hsSq e D≤9*(priceC q*a)^2*‖fderiv ℝ α x‖^2*
    (Real.sqrt (blockReference (fun j=>G₁ j/a) (P w)))^2 at h
  rw [eG,Real.sq_sqrt hR] at h
  have hp : ‖P w‖≤(3*r⁻¹)*‖w‖ := (P.le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (physicalPack_norm hr) (norm_nonneg _))
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) hp 2).trans_eq (mul_pow _ _ 2)
  have hM' := hM.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hUp := h.trans (mul_le_mul_of_nonneg_left hM' (by positivity))
  change hsSq e (r • D)≤_
  rw [scale_hs]
  refine (mul_le_mul_of_nonneg_left hUp (sq_nonneg _)).trans_eq ?_
  field_simp [hr.ne']; ring

#print axioms rough_local
end
end ColdStartV13.V0808GainB2FeedbackBill.RoughLocalSecond

namespace ColdStartV13.V0808GainB2FeedbackBill.NativeLeafRough
open Set Finset MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGramGeometry ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.VisitStackMixedBlockJet ColdStartV13.V0808GainB2JetTools.ProjectedJet
open ColdStartV13.V0808GainB2FeedbackBill.RoughLocalSecond ColdStartV13.VisitStackLocalBankMatch
open ColdStartV13.VisitScheduledInverseScore
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "S" => E×(E×E)

/-- Ambient upper bound on the genuinely propagated correction
test at one native primitive. Like the pure weighted estimate,
this uses the true padded Hessian and the original row radius. -/
theorem leaf_rough {B K s : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : E→ℝ} {κ r : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) (u : Times) (b : Bool)
    (f : S→E×E) (hf : ContDiff ℝ 2 f)
    (he : ∀ x,f x=x.2+correction (posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode)
      hr hr1 u x.1 x.2)
    {X I : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [CompleteSpace X] [Fintype I]
    (e : OrthonormalBasis I ℝ X) (ψ : X→ S) (x : X) (hψ : DifferentiableAt ℝ ψ x)
    (w : S) :
    let a := Precision.a B K
    let q := Precision.q B K
    let D := fderiv ℝ (fun y=>fderiv ℝ (leaf r f) (ψ y) w) x
    hsSq e (r • ((onePair b).comp D))≤
      81*(priceC q*a)^2*(Fintype.card (Cube (s*B)):ℝ)*‖fderiv ℝ ψ x‖^2*‖w‖^2 := by
  intro a q D
  let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
  let Q := (includeBlock (ι:=Fin d) (some b)).comp (onePair (d:=d) b)
  let φ := fun y : S=> includeBlock (some b) (onePair b (correction F hr hr1 u y.1 (r⁻¹ • y.2)))
  have hLeaf (y : S) : leaf r f y=correction F hr hr1 u y.1 (r⁻¹ • y.2) := by
    unfold leaf
    rw [he]
    abel
  have hEq : φ=Q∘leaf r f := by
    funext y
    change includeBlock (some b) (onePair b (correction F hr hr1 u y.1 (r⁻¹ • y.2))) =
      includeBlock (some b) (onePair b (leaf r f y))
    rw [hLeaf]
  have h := rough_local hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode u b e ψ x hψ w
  change hsSq e (r • fderiv ℝ (fun y=>fderiv ℝ φ (ψ y) w) x)≤_ at h
  rw [hEq,post_row Q (leaf r f) (leaf_smooth r hf) w ψ x hψ] at h
  change hsSq e (r • (Q.comp D))≤_ at h
  rw [show Q.comp D=(includeBlock (ι:=Fin d) (some b)).comp ((onePair b).comp D) by
    exact ContinuousLinearMap.comp_assoc ..,padded_hs] at h
  exact h

#print axioms leaf_rough
end
end ColdStartV13.V0808GainB2FeedbackBill.NativeLeafRough

namespace ColdStartV13.V0808GainB2FeedbackBill.RoughGlobalSecond
open Set Finset MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitStackProgramLinearRoutes
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature
open ColdStartV13.VisitGramGeometry ColdStartV13.VisitFreshLocalRows
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackArrayScale ColdStartV13.VisitStackMixedCorrection
open ColdStartV13.VisitStackNativeLeaves ColdStartV13.VisitStackMixedBlockJet
open ColdStartV13.VisitStackBlockEnergySplit ColdStartV13.V0808GainB2JetTools.ProbeNorm
open ColdStartV13.V0808GainB2FeedbackBill.RootReadPart ColdStartV13.V0808GainB2FeedbackBill.NativeLeafRough
open ColdStartV13.VisitStackLocalBankMatch ColdStartV13.VisitStackFlatRows
open ColdStartV13.VisitScheduledInverseScore
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

/-- Rough test of the propagated correction through the physical
radius-weighted Hessian. The root read of an observed-ancestor
correction is exactly zero. All other rows use the actual local
quadratic parameter, with no ambient-direction count. -/
theorem rough_all {B K s n : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : E→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : E) (hmode : ∀ x,U x₀≤U x)
    (R : Radii n) (P : Program E n) (hs : smooth 2 P)
    (hP : Realized (posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode)
      (scheduled_row_inputs hB hK hdy hCut).1 R P) :
    let q₀ := Precision.q B K
    let a := Precision.a B K
    ∀ {X I : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
      [FiniteDimensional ℝ X] [CompleteSpace X] [Fintype I]
      (e : OrthonormalBasis I ℝ X) (ψ : X→Reads E n) (x : X)
      (_hψ : DifferentiableAt ℝ ψ x) (w : Reads E n) (_hw : rootRead w=0),
      let D := fderiv ℝ (fun y=>fderiv ℝ (primitive R P) (ψ y) w) x
      hsSq e ((flatten (d:=d)).comp ((forward R).comp D))≤
        162*(priceC q₀*a)^2*(Fintype.card (Cube (s*B)):ℝ)*(n:ℝ)*‖fderiv ℝ ψ x‖^2*‖w‖^2 := by
  intro q₀ a
  let C := (priceC q₀*a)^2*(Fintype.card (Cube (s*B)):ℝ)
  have hC : 0≤C := by dsimp [C]; positivity
  induction hP with
  | root v hv f hf =>
    intro X I _ _ _ _ _ e ψ x hψ w hw D
    change w=0 at hw
    have hEq : (fun y=>fderiv ℝ (primitive Radii.root (.root (v/2) f)) (ψ y) w) =
        fun _ : X=>0 := by
      funext y
      rw [hw,map_zero]
    have hD : D=0 := by
      change fderiv ℝ (fun y=>fderiv ℝ (primitive Radii.root (.root (v/2) f)) (ψ y) w) x=0
      rw [hEq]
      simp
    simp [hD,hsSq]
  | @append n R P hP r hr hr1 u b₀ b₁ f hf ih =>
    intro X I _ _ _ _ _ e ψ x hψ w hw D
    let ψ₀ : X→Reads E n := fun y=> (ψ y).1
    let ψ₁ : X→E×(E×E) := fun y=> (ψ y).2
    have hψ₀ : DifferentiableAt ℝ ψ₀ x := hψ.fst
    have hψ₁ : DifferentiableAt ℝ ψ₁ x := hψ.snd
    have hRoot : rootRead w.1=0 := hw
    let D₀ : X→L[ℝ]Array E n := fderiv ℝ (fun y=>fderiv ℝ (primitive R P) (ψ₀ y) w.1) x
    let D₁ : X→L[ℝ](E×E) := fderiv ℝ (fun y=>fderiv ℝ (leaf r f) (ψ₁ y) w.2) x
    have hSplit : hsSq e ((flatten (d:=d)).comp ((forward (R.append r hr)).comp D)) =
      hsSq e ((flatten (d:=d)).comp ((forward R).comp D₀))+
        hsSq e (r • ((onePair (d:=d) false).comp D₁))+hsSq e (r • ((onePair (d:=d) true).comp D₁)) :=
      derivative_energy (d:=d) R P (a:=b₀) (b:=b₁) hr hs.1 hs.2 e ψ x hψ w
    rw [hSplit]
    have hM₀ := pow_le_pow_left₀ (norm_nonneg (fderiv ℝ ψ₀ x)) (probe_fst_norm ψ x hψ) 2
    have hM₁ := pow_le_pow_left₀ (norm_nonneg (fderiv ℝ ψ₁ x)) (probe_snd_norm ψ x hψ) 2
    have hw₀ := pow_le_pow_left₀ (norm_nonneg w.1) (norm_fst_le w) 2
    have hw₁ := pow_le_pow_left₀ (norm_nonneg w.2) (norm_snd_le w) 2
    have hp := ih hs.1 e ψ₀ x hψ₀ w.1 hRoot
    have hp₀ : hsSq e ((flatten (d:=d)).comp ((forward R).comp D₀))≤
        162*C*(n:ℝ)*‖fderiv ℝ ψ₀ x‖^2*‖w.1‖^2 := by simpa only [C,mul_assoc] using hp
    have hA : hsSq e ((flatten (d:=d)).comp ((forward R).comp D₀))≤
        162*C*(n:ℝ)*‖fderiv ℝ ψ x‖^2*‖w‖^2 :=
      hp₀.trans (mul_le_mul (mul_le_mul_of_nonneg_left hM₀ (by positivity))
        hw₀ (sq_nonneg _) (by positivity))
    have hB' (b : Bool) : hsSq e (r • ((onePair (d:=d) b).comp D₁))≤
        81*C*‖fderiv ℝ ψ x‖^2*‖w‖^2 := by
      have h := leaf_rough hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode u b f hs.2 hf e ψ₁ x hψ₁ w.2
      have h' : hsSq e (r • ((onePair (d:=d) b).comp D₁))≤
        81*C*‖fderiv ℝ ψ₁ x‖^2*‖w.2‖^2 := by simpa only [C,mul_assoc] using h
      exact h'.trans (mul_le_mul (mul_le_mul_of_nonneg_left hM₁ (by positivity))
        hw₁ (sq_nonneg _) (by positivity))
    exact (add_le_add (add_le_add hA (hB' false)) (hB' true)).trans_eq (by push_cast; dsimp [C]; ring)

/-- The exact FeedbackBill consumed by SelectedNumerical. -/
theorem actual {B K s n : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : E→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : E) (hmode : ∀ x,U x₀≤U x)
    (R : Radii n) (P : Program E n) (hs : smooth 2 P)
    (hP : Realized (posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode)
      (scheduled_row_inputs hB hK hdy hCut).1 R P) :
    ∀ {I : Type} [Fintype I] (ε : OrthonormalBasis I ℝ E)
      (ψ : E→Reads E n) (x : E), DifferentiableAt ℝ ψ x →
      ∀ (v₀ : Array E n),
        let w := Lb (scaled R P) (forward R v₀)
        let D := fderiv ℝ (fun y=>fderiv ℝ (primitive R P) (ψ y) w) x
        hsSq ε ((flatten (d:=d)).comp ((forward R).comp D))≤
          162*(priceC (Precision.q B K)*Precision.a B K)^2*
            (Fintype.card (Cube (s*B)):ℝ)*(n:ℝ)*‖fderiv ℝ ψ x‖^2*‖w‖^2 := by
  intro I hI ε ψ x hψ v₀
  let w := Lb (scaled R P) (forward R v₀)
  have h₀ : rootRead w=0 := Lb_root_zero (scaled R P) (forward R v₀)
  exact rough_all hB hK hdy hCut hk hU hsc hLip x₀ hmode R P hs hP ε ψ x hψ w h₀

#print axioms rough_all
end
end ColdStartV13.V0808GainB2FeedbackBill.RoughGlobalSecond


#assert_standard_axioms ColdStartV13.V0808GainB2FeedbackBill.RootReadPart.Lb_root_zero
#assert_standard_axioms ColdStartV13.V0808GainB2FeedbackBill.RoughLocalSecond.rough_local
#assert_standard_axioms ColdStartV13.V0808GainB2FeedbackBill.RoughGlobalSecond.rough_all
#assert_standard_axioms ColdStartV13.V0808GainB2FeedbackBill.RoughGlobalSecond.actual
