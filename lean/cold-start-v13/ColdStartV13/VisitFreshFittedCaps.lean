import ColdStartV13.VisitFreshFittedClock
open Set MeasureTheory ProbabilityTheory Real
namespace ColdStartV13.VisitFreshFittedCaps
open ColdStartV13.GaussianSobolev ColdStartV13.ComparisonTableTree ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ForceMixing ColdStartV13.GibbsCurvature ColdStartV13.VisitFreshPhysicalTriple
open ColdStartV13.VisitLocalPositionClockEnergy ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitLocalAugmentedClockRows ColdStartV13.VisitLocalAugmentedReadoutJets
open ColdStartV13.VisitGrid
open scoped ContDiff
noncomputable section
open ColdStartV13.VisitFreshFittedClock ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTensorPadding
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowTaylor
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.ComparisonTableBounds ColdStartV13.VisitClockMarkPolynomial
variable {d p : ℕ} {q L r : ℝ}
def tape : W d→L[ℝ]VisitLocalAugmentedReadoutJets.Joint (Fin d) :=
   threeBlock.comp (ContinuousLinearMap.inr ℝ (V (Fin d)) (W d))
private theorem tape_norm : ‖tape (d:=d)‖≤3 := by
  have hi : ‖ContinuousLinearMap.inr ℝ (V (Fin d)) (W d)‖≤1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x=>by simp)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul threeBlock_norm hi (norm_nonneg _) (by norm_num)).trans_eq (mul_one _))

def rowcap (F : Frame p q L (V (Fin d))) (hr : 0<r) (hr1 : r≤1) (b terminal : Bool)
  (x : V (Fin d)) (u : ℝ) (z : W d) := physicalClockRows terminal F hr hr1 x u (tape z) (.inr b)

theorem clock_eq (F : Frame p q L (V (Fin d))) (hr : 0<r) (hr1 : r≤1) (b terminal : Bool)
    (x : V (Fin d)) (u : ℝ) (z : W d) :
    clock b terminal F hr hr1 x u z = coord b z + rowcap F hr hr1 b terminal x u z := by
  have h := actual_augmented_clock_readouts terminal F hr hr1 x u (tape z)
  cases b
  · have hh := h.1
    simp only [tape,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,threeBlock_none,threeBlock_W,threeBlock_G,smul_zero,add_zero] at hh
    change rowcap F hr hr1 false terminal x u z=clock false terminal F hr hr1 x u z-z.1 at hh
    rw [hh];change _=z.1+(_-z.1);abel
  · have hh := h.2
    simp only [tape,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,threeBlock_none,threeBlock_W,threeBlock_G,smul_zero,add_zero] at hh
    change rowcap F hr hr1 true terminal x u z=clock true terminal F hr hr1 x u z-z.2 at hh
    rw [hh];change _=z.2+(_-z.2);abel
theorem caps {B K s d : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x) (b terminal : Bool) (x : V (Fin d))
    {u : ℝ} (hu : u∈Icc (0:ℝ) 1) (z : W d) {n : ℕ} (hn : 0<n) :
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let p := s*B
    let q := Precision.q B K
    let a := Precision.a B K
    let L := (Precision.bits B K s:ℝ)
    let σ := r*(q^2/2)
    let C := a*rowBound p q*(16*r)^n*σ/σ^n
    let dΦ := fun z=>deriv (fun v=>clock b terminal F hr hr1 x v z) u
    ‖iteratedFDeriv ℝ n (rowcap F hr hr1 b terminal x u) z‖≤n.factorial*C*(3:ℝ)^n ∧
      ‖iteratedFDeriv ℝ n dΦ z‖≤n.factorial*(velocityScale p q L*C)*(3:ℝ)^n := by
  intro F p q a L σ C dΦ
  let Y := physicalClockRows terminal F hr hr1 x u
  let f := fun v => Y v (.inr b)
  let g := fun v=>localVelocity terminal F hr hr1 x u v b
  obtain ⟨hY,hR⟩ := scheduled_augmented_clock_row_jets_with_smooth hB hK hdy hCut hk hr hr1 hU hsc hLip
    x₀ hmode terminal x hu (tape z) none hn
  obtain ⟨hg,hV⟩ := scheduled_raw_clock_velocity_jets hB hK hdy hCut hk hr hr1 hU hsc hLip
    x₀ hmode terminal x hu (tape z) none hn
  have he : (fun v=>Y v (.inr b)-affineRead (affineBlocks p q L r (.inr b)) (affineOffset (p:=p) x (.inr b)) v)=f := by
    funext v; simp [f,affineRead,scalarRead,affineBlocks,affineOffset]
  have hf := (hR.2 (.inr b)).1
  change allSplits (padTensor (rowEmbedding (none : Option Bool) n) (mixedCoeff (jet
    (fun v=>Y v (.inr b)-affineRead (affineBlocks p q L r (.inr b)) (affineOffset (p:=p) x (.inr b)) v) (tape z) n))) C at hf
  rw [he] at hf
  have hcf : ContDiff ℝ ω f := contDiff_pi.mp hY (.inr b)
  have hev : dΦ = g ∘ tape := by
    funext v
    cases b <;> simp only [dΦ,clock,coord,g,localClock,localVelocity,Function.comp_def,tape,
       ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,threeBlock_none,threeBlock_W,threeBlock_G,
       smul_zero,add_zero,WithLp.ofLp_toLp,Bool.false_eq_true,ite_false,ite_true]
  rw [hev]
  exact ⟨physical_split_to_native' (none : Option Bool) tape tape_norm hn f hcf z hR.1 hf,
    physical_split_to_native' (none : Option Bool) tape tape_norm hn g (hg b) z hV.1 ((hV.2 b).1)⟩
#print axioms caps
end
end ColdStartV13.VisitFreshFittedCaps
