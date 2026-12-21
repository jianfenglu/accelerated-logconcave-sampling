import ColdStartV13.VisitLocalAugmentedClockRows
import ColdStartV13.ImplicitRowLinearSplit
import ColdStartV13.ImplicitRowTensorSums
import ColdStartV13.V13GainCSecondDifferential

open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open private ColdStartV13.ImplicitRowStarCML.basisDir_sum from ColdStartV13.ImplicitRowStarCML
open private ColdStartV13.ImplicitRowTensorSlots.splitFor from ColdStartV13.ImplicitRowTensorSlots

namespace ColdStartV13.VisitLocalInverseJetAssembly
open Set Finset MeasureTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.VisitCoefficients
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitLocalPositionClockEnergy ColdStartV13.VisitLocalAugmentedClockRows
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowTensorPadding ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowTaylor
open ColdStartV13.RegSpaceFiniteRows ColdStartV13.V13PosteriorForce
open ColdStartV13.CumulantMajorant ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowLinearSplit
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowTensorSums ColdStartV13.V13GainBoundedInverse
open ColdStartV13.V13GainCSecondDifferential
open scoped ContDiff InnerProduct NNReal

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {p : ℕ} {q L r : ℝ}

/-- The actual chart in physical orthonormal coordinates (centre/r,W,G). -/
def correction (terminal : Bool) (F : Frame p q L (V ι)) (hr : 0<r) (hr1 : r≤1)
    (x : V ι) (u : ℝ) (v : Joint ι) : Joint ι :=
  includeBlock (some false) (physicalClockRows terminal F hr hr1 x u v (.inr false)) +
  includeBlock (some true) (physicalClockRows terminal F hr hr1 x u v (.inr true))

def chart (terminal : Bool) (F : Frame p q L (V ι)) (hr : 0<r) (hr1 : r≤1)
    (x : V ι) (u : ℝ) (v : Joint ι) : Joint ι :=
  v + correction terminal F hr hr1 x u v

def bare (terminal : Bool) (F : Frame p q L (V ι)) (hr : 0<r) (hr1 : r≤1)
    (x : V ι) (u : ℝ) (v : Joint ι) : Joint ι→L[ℝ]Joint ι :=
  -fderiv ℝ (correction terminal F hr hr1 x u) v

def sourceN (terminal : Bool) (F : Frame p q L (V ι)) (hr : 0<r) (hr1 : r≤1)
    (x : V ι) (u : ℝ) (v : Joint ι) : Joint ι→L[ℝ]Joint ι :=
  (J (bare terminal F hr hr1 x u) v).adjoint-1

omit [DecidableEq ι] in
theorem chart_physical (terminal : Bool) (F : Frame p q L (V ι)) (hr : 0<r) (hr1 : r≤1)
    (x : V ι) (u : ℝ) (v : Joint ι) :
    let C := chart terminal F hr hr1 x u v
    let A := WithLp.toLp 2 (projectBlock (some false) v,projectBlock (some true) v)
    let obs := localClock terminal F hr hr1 (x+r • projectBlock none v) u A
    projectBlock none C=projectBlock none v ∧
      projectBlock (some false) C=obs.fst ∧ projectBlock (some true) C=obs.snd := by
  intro C A obs
  have h := actual_augmented_clock_readouts terminal F hr hr1 x u v
  refine ⟨?_,?_,?_⟩
  all_goals
    apply PiLp.ext
    intro i
    simp only [C,chart,correction,projectBlock_apply,PiLp.add_apply,includeBlock_apply]
    norm_num
  · change projectBlock (some false) v i + physicalClockRows terminal F hr hr1 x u v (.inr false) i = obs.fst i
    rw [h.1,PiLp.sub_apply]
    change A.fst i + (obs.fst i-A.fst i)=obs.fst i
    ring
  · change projectBlock (some true) v i + physicalClockRows terminal F hr hr1 x u v (.inr true) i = obs.snd i
    rw [h.2,PiLp.sub_apply]
    change A.snd i + (obs.snd i-A.snd i)=obs.snd i
    ring

omit [DecidableEq ι] in
theorem actual_augmented_smooth (terminal : Bool) (F : Frame p q L (V ι)) (hr : 0<r)
    (hr1 : r≤1) (x : V ι) (u : ℝ) (hF : ∀ t : ℝ, 0<t → ContDiff ℝ ω (F.force t)) :
    ContDiff ℝ ω (physicalClockRows terminal F hr hr1 x u) := by
  let R := physicalClockRadius p q L r
  let Y := physicalClockRows terminal F hr hr1 x u
  have hAn (i : ClockRows p) : ContDiff ℝ ω (F.force (R i)) :=
    hF _ ((show 0<r*(q^2/2) by positivity [F.q_pos]).trans_le (physicalClockRadius_lower F hr i))
  have hYbase (j : Cube p) : ContDiff ℝ ω (fun v : Joint ι=>Y v (.inl j)) := by
    have hAff : ContDiff ℝ ω (fun v : Joint ι=>
        localRight p q L r (x+r • projectBlock none v) (projectBlock (some false) v) (projectBlock (some true) v)) := by
      apply contDiff_pi.mpr
      intro k
      exact ((contDiff_const.add ((projectBlock (ι:=ι) (none : Option Bool)).contDiff.const_smul _)).add
        ((projectBlock (ι:=ι) (some false)).contDiff.const_smul _)).add
        ((projectBlock (ι:=ι) (some true)).contDiff.const_smul _)
    have hS := ImplicitRowMap.solve_contDiff (localMatrix p q L r)
      (fun j=>F.force (R (.inl j))) (F.local_force_lip hr hr1) (fun j=>hAn (.inl j))
      (by simp) (F.local_row r hr hr1) F.local_contract
    exact (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Cube p=>V ι) j).contDiff.comp (hS.comp hAff)
  apply contDiff_pi.mpr
  intro i
  cases i with
  | inl i => exact hYbase i
  | inr b =>
    change ContDiff ℝ ω (fun v : Joint ι=>∑ j, clockWeight terminal b p q L r u j • F.force (R (.inl j)) (Y v (.inl j)))
    exact ContDiff.sum fun j _ => ((hAn (.inl j)).comp (hYbase j)).const_smul _

omit [DecidableEq ι] in
theorem correction_smooth (terminal : Bool) (F : Frame p q L (V ι)) (hr : 0<r)
    (hr1 : r≤1) (x : V ι) (u : ℝ) (hF : ∀ t : ℝ, 0<t → ContDiff ℝ ω (F.force t)) :
    ContDiff ℝ ω (correction terminal F hr hr1 x u) :=
  ((includeBlock (ι:=ι) (some false)).contDiff.comp
    (contDiff_pi.mp (actual_augmented_smooth terminal F hr hr1 x u hF) (.inr false))).add
    ((includeBlock (ι:=ι) (some true)).contDiff.comp
      (contDiff_pi.mp (actual_augmented_smooth terminal F hr hr1 x u hF) (.inr true)))

omit [DecidableEq ι] in
theorem chart_fderiv (terminal : Bool) (F : Frame p q L (V ι)) (hr : 0<r)
    (hr1 : r≤1) (x : V ι) (u : ℝ) (hF : ∀ t : ℝ, 0<t → ContDiff ℝ ω (F.force t))
    (v : Joint ι) :
    fderiv ℝ (chart terminal F hr hr1 x u) v=1-bare terminal F hr hr1 x u v := by
  change fderiv ℝ (fun z=>id z+correction terminal F hr hr1 x u z) v=_
  rw [fderiv_fun_add differentiableAt_id ((correction_smooth terminal F hr hr1 x u hF).differentiable (by simp) v),
    fderiv_id, bare, sub_neg_eq_add]
  rfl

private theorem coeffTensor_jet_add {E : Type} [Fintype E] [DecidableEq E] {f g : V E→V E}
    (hf : ContDiff ℝ ω f) (hg : ContDiff ℝ ω g) (v : V E) (n : ℕ) :
    coeffTensor (jet (fun y=>f y+g y) v n) =
      (fun w=>coeffTensor (jet f v n) w+coeffTensor (jet g v n) w) := by
  funext w
  simp only [coeffTensor,jet,smul_apply]
  change ((n.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ n (f+g) v (fun j=>GaussianSobolev.basisDir (w (.inr j)))) (w (.inl PUnit.unit)) = _
  rw [iteratedFDeriv_add_apply (hf.of_le (show (n : WithTop ℕ∞) ≤ ω by simp)).contDiffAt
    (hg.of_le (show (n : WithTop ℕ∞) ≤ ω by simp)).contDiffAt]
  simp only [add_apply,smul_add,PiLp.add_apply]

theorem actual_correction_coeff (terminal : Bool) (F : Frame p q L (V ι)) (hr : 0<r)
    (hr1 : r≤1) (x : V ι) (u : ℝ) (hF : ∀ t : ℝ, 0<t → ContDiff ℝ ω (F.force t))
    (v : Joint ι) (n : ℕ) :
    let Y := physicalClockRows terminal F hr hr1 x u
    coeffTensor (jet (correction terminal F hr hr1 x u) v n) =
      fun w=>padTensor (rowEmbedding (some false) n) (mixedCoeff (jet (fun z=>Y z (.inr false)) v n)) w +
        padTensor (rowEmbedding (some true) n) (mixedCoeff (jet (fun z=>Y z (.inr true)) v n)) w := by
  intro Y
  let f : Joint ι→Joint ι := includeBlock (some false) ∘ fun z=>Y z (.inr false)
  let g : Joint ι→Joint ι := includeBlock (some true) ∘ fun z=>Y z (.inr true)
  have hY (b : Bool) : ContDiff ℝ ω (fun z=>Y z (.inr b)) :=
    contDiff_pi.mp (actual_augmented_smooth terminal F hr hr1 x u hF) (.inr b)
  change coeffTensor (jet (fun z=>f z+g z) v n)=_
  rw [coeffTensor_jet_add ((includeBlock (some false)).contDiff.comp (hY false))
    ((includeBlock (some true)).contDiff.comp (hY true))]
  simp only [lifted_output_coeffTensor _ _ (hY false),lifted_output_coeffTensor _ _ (hY true)]

omit [DecidableEq ι] in
private theorem bare_smooth (terminal : Bool) (F : Frame p q L (V ι)) (hr : 0<r)
    (hr1 : r≤1) (x : V ι) (u : ℝ) (hF : ∀ t : ℝ, 0<t → ContDiff ℝ ω (F.force t)) :
    ContDiff ℝ ω (bare terminal F hr hr1 x u) :=
  ((correction_smooth terminal F hr hr1 x u hF).fderiv_right (by simp)).neg

omit [DecidableEq ι] in
theorem sourceN_marks (terminal : Bool) (F : Frame p q L (V ι)) (hr : 0<r)
    (hr1 : r≤1) (x : V ι) (u : ℝ) (hF : ∀ t : ℝ, 0<t → ContDiff ℝ ω (F.force t))
    (hSmall : ∀ v,‖bare terminal F hr hr1 x u v‖<1)
    (v z w : Joint ι) :
    let U := bare terminal F hr hr1 x u
    let j := J U v
    d₁ (sourceN terminal F hr hr1 x u) v z=(j*d₁ U v z*j).adjoint ∧
    d₂ (sourceN terminal F hr hr1 x u) v z w=
      (j*d₂ U v z w*j+j*d₁ U v z*j*d₁ U v w*j+j*d₁ U v w*j*d₁ U v z*j).adjoint := by
  intro U j
  have hU := bare_smooth terminal F hr hr1 x u hF
  have hJ := J_contDiff U hU hSmall
  let T := fun v=>(J U v).adjoint
  have hT : ContDiff ℝ ω T :=
    (ColdStartV13.V13GainCFirstCalculus.realAdjoint (I:=Option Bool×ι)).contDiff.comp hJ
  have h1 (y z : Joint ι) : d₁ (sourceN terminal F hr hr1 x u) y z=d₁ T y z := by
    change fderiv ℝ (fun u=>T u-1) y z=fderiv ℝ T y z
    rw [fderiv_sub_const]
  constructor
  · rw [h1,show d₁ T v z=(d₁ (J U) v z).adjoint from d₁_adjoint (hJ.differentiable (by simp)) v z]
    exact congrArg (fun A : Joint ι→L[ℝ]Joint ι=>A.adjoint)
      (J_first U (hU.differentiable (by simp)) hSmall v z)
  · have he : d₂ (sourceN terminal F hr hr1 x u) v z w=d₂ T v z w := by
      unfold d₂
      congr 2
      exact funext fun y=>h1 y w
    rw [he,show d₂ T v z w=(d₂ (J U) v z w).adjoint from d₂_adjoint hJ v z w,
      d₂_prefixInverse U hU hSmall]


set_option maxHeartbeats 1600000 in
theorem scheduled_force_analytic {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (t : ℝ) (ht : 0<t) :
    ContDiff ℝ ω ((ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode).force t) := by
  let a := Precision.a B K
  have ha : 0<a := Precision.a_pos (by omega)
  let a₀ : NNReal := ⟨a,ha.le⟩
  let f := scaledPotential U a
  let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
  have hForce : F.force=fun t=>meanForce (gibbs f) f t := by
    unfold F ScheduledComparisonLaw.posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hB hK hdy hCut = hData
    rcases hData with ⟨hp,hq,hQ,hL,hα,hM,hcon⟩
    rfl
  have hFc : ContDiff ℝ 1 f := hU.comp (contDiff_id.const_smul (Real.sqrt a))
  have hgrad := GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip a₀
  have hZ := scaled_integrable ha (gibbs_integrable_of_mode
    (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  have hf : F.force t=posteriorForce f t := by
    rw [hForce]
    funext w
    exact meanForce_eq_gradient_smoothed hFc hgrad hZ ht w
  change ContDiff ℝ ω (F.force t)
  rw [hf]
  exact posteriorForce_contDiff f (show 0<a₀ from ha) hFc
    (ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz (hU.differentiable one_ne_zero) a₀ hLip) hZ ht

set_option maxHeartbeats 1700000 in
/-- The clock's full, unscaled Taylor tensors, not two detached output
bounds. Every split and every physical tested slot is retained. -/
theorem scheduled_correction_jets {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (terminal : Bool) (x : V (Fin d)) {u : ℝ} (hu : u∈Icc (0:ℝ) 1)
    (Z : Joint (Fin d)) {n : ℕ} (hn : 0<n) :
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let L := (Precision.bits B K s:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let R := physicalClockRadius p q L r
    let Y := physicalClockRows terminal F hr hr1 x u
    let H := fun w => ∑ j : Cube p, smoothHessian μ (R (.inl j)) (Y Z (.inl j))
      (WithLp.toLp 2 w) (WithLp.toLp 2 w)
    let s₀ := r*(q^2/2)
    let C := 2*(a*rowBound p q*(16*r)^n*s₀/s₀^n)
    let T := coeffTensor (jet (correction terminal F hr hr1 x u) Z n)
    allSplits T C ∧ allTests T (fun _ w=>Real.sqrt (blockReference (fun w=>H w/a) w)) C := by
  intro p a q L F μ R Y H s₀ C T
  let c := a*rowBound p q*(16*r)^n*s₀/s₀^n
  let G := fun w : Option Bool×Fin d→ℝ=>Real.sqrt (blockReference (fun w=>H w/a) w)
  let Fl := fun b : Bool=>padTensor (rowEmbedding (some b) n) (mixedCoeff (jet (fun z=>Y z (.inr b)) Z n))
  have h (b : Bool) : allSplits (Fl b) c ∧ allTests (Fl b) (fun _ w=>G w) c := by
    have hh := scheduled_augmented_clock_row_jets hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode
      terminal x hu Z (some b) hn
    have hp := hh.2 (.inr b)
    have he : (fun v => Y v (.inr b)-affineRead (affineBlocks p q L r (.inr b)) (affineOffset (p:=p) x (.inr b)) v) =
        fun v=>Y v (.inr b) := by
      funext v
      simp [affineRead,affineBlocks,affineOffset,ImplicitRowBlockHessian.scalarRead]
    change allSplits (padTensor (rowEmbedding (some b) n) (mixedCoeff (jet (fun v=>Y v (.inr b)-affineRead (affineBlocks p q L r (.inr b)) (affineOffset (p:=p) x (.inr b)) v) Z n))) c ∧
      allTests (padTensor (rowEmbedding (some b) n) (mixedCoeff (jet (fun v=>Y v (.inr b)-affineRead (affineBlocks p q L r (.inr b)) (affineOffset (p:=p) x (.inr b)) v) Z n))) (fun _ w=>G w) c at hp
    rw [he] at hp
    exact hp
  have he : T=linearCombination (fun _ : Bool=>1) Fl := by
    have hForce := scheduled_force_analytic hB hK hdy hCut hk hU hsc hLip x₀ hmode
    change coeffTensor (jet (correction terminal F hr hr1 x u) Z n)=_
    rw [actual_correction_coeff terminal F hr hr1 x u hForce]
    funext w
    simp only [linearCombination,Fintype.sum_bool,one_mul,Fl,Y,add_comm]
  rw [he]
  constructor
  · simpa only [Fintype.sum_bool,abs_one,one_mul,C,← two_mul] using
      allSplits_linearCombination (fun _ : Bool=>1) (fun _=>c) Fl (fun b=>(h b).1)
  · intro i w
    have hh := allTests_linearCombination (fun _ : Bool=>1) Fl (fun _ _ w=>G w) (fun _=>c) (fun b=>(h b).2)
    exact (hh i w).trans_eq (by simp only [Fintype.sum_bool,abs_one,one_mul,C,G,c]; ring)

omit [DecidableEq ι] in
/-- Every bare-Jacobian derivative is the non-normalized next
derivative of the same literal chart displacement. -/
theorem bare_iterated_apply (terminal : Bool) (F : Frame p q L (V ι)) (hr : 0<r)
    (hr1 : r≤1) (x : V ι) (u : ℝ) (hF : ∀ t : ℝ, 0<t → ContDiff ℝ ω (F.force t))
    (Z : Joint ι) (n : ℕ) (z : Fin n→Joint ι) (w : Joint ι) :
    iteratedFDeriv ℝ n (bare terminal F hr hr1 x u) Z z w =
      -iteratedFDeriv ℝ (n+1) (correction terminal F hr hr1 x u) Z (Fin.snoc z w) := by
  let T := correction terminal F hr hr1 x u
  have hT := correction_smooth terminal F hr hr1 x u hF
  have hD : ContDiff ℝ ω (fderiv ℝ T) := hT.fderiv_right (by simp)
  change iteratedFDeriv ℝ n (-fderiv ℝ T) Z z w = _
  rw [iteratedFDeriv_neg_apply, neg_apply, neg_apply,
    iteratedFDeriv_succ_apply_right,Fin.init_snoc,Fin.snoc_last,
    ← iteratedFDeriv_clm_apply_const_apply hD (by simp)]

end
end ColdStartV13.VisitLocalInverseJetAssembly

#print axioms ColdStartV13.VisitLocalInverseJetAssembly.chart_physical
#print axioms ColdStartV13.VisitLocalInverseJetAssembly.actual_correction_coeff
#print axioms ColdStartV13.VisitLocalInverseJetAssembly.sourceN_marks

#print axioms ColdStartV13.VisitLocalInverseJetAssembly.scheduled_correction_jets
#print axioms ColdStartV13.VisitLocalInverseJetAssembly.bare_iterated_apply
