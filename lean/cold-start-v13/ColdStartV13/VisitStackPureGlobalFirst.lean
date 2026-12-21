import ColdStartV13.VisitStackNativeLeaves
import ColdStartV13.VisitStackBlockEnergySplit
import ColdStartV13.VisitStackScalarRouting
import ColdStartV13.VisitStackPureLocalRowPrice
import ColdStartV13.VisitStackPureInitialRowPrice

namespace ColdStartV13.VisitStackPureGlobalFirst
open Set Finset MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.ForceMixing ColdStartV13.VisitFreshLocalRows
open ColdStartV13.VisitLocalAugmentedClockRows ColdStartV13.VisitLocalAugmentedReadoutJets
open ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitInitialPhysicalMarks ColdStartV13.VisitFreshPhysicalSplit
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian ColdStartV13.VisitStackLocalBankMatch
open ColdStartV13.VisitStackPureLocalRowPrice ColdStartV13.VisitStackPureInitialRowPrice
open ColdStartV13.VisitStackColumnCurvature ColdStartV13.VisitScheduledInverseScore
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackMixedCorrection ColdStartV13.VisitStackNativeLeaves
open ColdStartV13.VisitStackMixedBlockJet ColdStartV13.VisitStackBlockEnergySplit
open ColdStartV13.VisitStackFlatRows ColdStartV13.VisitStackScalarColumn
open scoped ContDiff
noncomputable section
variable {d p : ℕ} {q L : ℝ}
local notation "E" => V (Fin d)
local notation "S" => E×(E×E)

/-- Exact discrete comparison contribution to H_* for this native
path. Each term is at the chart's own primitive raw read point.
No time-integrated or boundary term is removed from the manuscript:
those positive contributions can separately enlarge this sum. -/
inductive DiscreteH (F : Frame p q L E) (μ : Measure E) :
    {n : ℕ}→Radii n→(Reads E n→E→ℝ)→Prop
  | root : DiscreteH F μ .root (fun z w=>initialGram F μ z w w)
  | append {n : ℕ} {R : Radii n} {H : Reads E n→E→ℝ}
      (hh : DiscreteH F μ R H) (r : ℝ) (hr : 0<r) (hr1 : r≤1) (u : Times) :
      DiscreteH F μ (R.append r hr) (fun z w=>H z.1 w+localGram F hr hr1 μ u z.2 w w)

theorem init_nonneg {U : E→ℝ} {κ a : ℝ} (hk : 1≤κ) (ha : 0<a)
    (hU : Differentiable ℝ U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) (F : Frame p q L E) (u : E×E) (z : E) :
    0 ≤ initialGram F (gibbs (scaledPotential U a)) u z z := by
  rw [initialGram_read]
  apply sum_nonneg
  intro i _
  have h := rootRadius_bounds p i
  have hκ : 0<κ := by linarith
  have hp := (v13_normalized_posterior_curvature hk ha h.1 h.2 hsc hU hLip x₀ hmode).2.1
    (F.rootSolve u.1 u.2 i) z
  exact (show 0≤a/(κ+a)*‖z‖^2 by positivity).trans hp.1

theorem local_nonneg {U : E→ℝ} {κ a r : ℝ} (hk : 1≤κ) (ha : 0<a)
    (hr : 0<r) (hr1 : r≤1) (hq : 0<q) (hq' : q≤1/2) (hL : 2≤L)
    (hU : Differentiable ℝ U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) (F : Frame p q L E)
    (u : Times) (y : S) (z : E) :
    0 ≤ localGram F hr hr1 (gibbs (scaledPotential U a)) u y z z := by
  rw [localGram_read]
  apply sum_nonneg
  intro j _
  have hq₂ : q^2≤1/2 := by nlinarith [sq_nonneg q]
  obtain ⟨ho,hh⟩ := scale_bounds (p:=p) (sq_pos_of_pos hq) hq₂ hL j
  have hP : 0<physicalClockRadius p q L r (.inl j) := mul_pos hr ho
  have hP' : physicalClockRadius p q L r (.inl j)≤1 := (mul_le_of_le_one_right hr.le hh).trans hr1
  have hκ : 0<κ := by linarith
  have hh₀ := (v13_normalized_posterior_curvature hk ha hP hP' hsc hU hLip x₀ hmode).2.1
     (physicalReadRows F hr hr1 0 (pairWeights p r q L u) (physicalPack r y) (.inl j)) z
  exact (show 0≤a/(κ+a)*‖z‖^2 by positivity).trans hh₀.1

theorem pair_coeff_mass (c : ℝ×ℝ) : c.1^2+c.2^2≤2*‖c‖^2 := by
  have h₁ := pow_le_pow_left₀ (norm_nonneg c.1) (norm_fst_le c) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg c.2) (norm_snd_le c) 2
  rw [Real.norm_eq_abs,sq_abs] at h₁ h₂
  linarith only [h₁,h₂]

theorem triple_coeff_mass (c : ℝ×(ℝ×ℝ)) : c.1^2+c.2.1^2+c.2.2^2≤3*‖c‖^2 := by
  have h₁ := pow_le_pow_left₀ (norm_nonneg c.1) (norm_fst_le c) 2
  have h₂ := (pair_coeff_mass c.2).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg c.2) (norm_snd_le c) 2) (by norm_num))
  rw [Real.norm_eq_abs,sq_abs] at h₁
  linarith only [h₁,h₂]

/-- Aggregate exact first tested primitive coefficient over all
original chronological leaves, before absorbing their observed
feedback. This is the fixed-column source of the manuscript stack
estimate; its curvature counts the original comparison rows. -/
theorem native_first {B K s n : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : E→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : E) (hmode : ∀ x,U x₀≤U x)
    (R : Radii n) (P : Program E n) (hs : smooth 1 P)
    (hP : Realized (posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode)
      (scheduled_row_inputs hB hK hdy hCut).1 R P) :
    let q₀ := Precision.q B K
    let a := Precision.a B K
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    ∃ H : Reads E n→E→ℝ,DiscreteH F μ R H ∧
      (∀ z w,0≤H z w) ∧ ∀ z w (c : Reads ℝ n),
        ‖flatten (d:=d) (fderiv ℝ (primitive R P) z (colReads c w))‖^2 ≤
          6*(priceC q₀)^2*a*‖c‖^2*H z w := by
  intro q₀ a F μ
  let C := (priceC q₀)^2*a
  have ha : 0<a := Precision.a_pos (by omega)
  have hC : 0≤C := by dsimp [C]; positivity
  have hscd := hU.differentiable one_ne_zero
  have hQ := scheduled_row_inputs hB hK hdy hCut
  induction hP with
  | root v hv f hf =>
    refine ⟨_,.root,init_nonneg hk ha hscd hsc hLip x₀ hmode F,?_⟩
    intro z w c
    have ht := (VisitStackPureInitialRowPrice.initial_prices hB hK hdy hCut hk hU hsc hLip
      x₀ hmode hv (stdOrthonormalBasis ℝ ℝ) (fun _ : ℝ=>z) 0 (differentiableAt_const z) c w).1
    let z₀ : E×E := z
    let c₀ : ℝ×ℝ := c
    let f₀ : E×E→E := primitive Radii.root (Program.root (v/2) f)
    let g := fun y : E×E=>includeBlock true (f₀ y)
    have he : g=(fun y : E×E=>includeBlock true (VisitInitialPhysicalMarks.read F (v/2) false (twoBlock y))) := by
      funext y
      exact congrArg (fun z : E=>includeBlock true z) (root_primitive F hQ.1 v f hf y)
    change ‖fderiv ℝ (fun y : E×E=>includeBlock true (VisitInitialPhysicalMarks.read F (v/2) false (twoBlock y)))
      z₀ (colReads c w)‖^2≤C*(c₀.1^2+c₀.2^2)*initialGram F μ z₀ w w at ht
    rw [←he] at ht
    have hDiff : DifferentiableAt ℝ f₀ z₀ :=
      (primitive_reg Radii.root (Program.root (v/2) f) hs).differentiable one_ne_zero z
    have hder := ((includeBlock (ι:=Fin d) true).hasFDerivAt.comp z₀ hDiff.hasFDerivAt).fderiv
    change fderiv ℝ g z₀=(includeBlock (ι:=Fin d) true).comp (fderiv ℝ f₀ z₀) at hder
    rw [hder] at ht
    change ‖includeBlock true (fderiv ℝ f₀ z₀ (colReads c w))‖^2≤_ at ht
    rw [includeBlock_norm] at ht
    have hn := init_nonneg hk ha hscd hsc hLip x₀ hmode F z w
    have hMass := pair_coeff_mass c
    rw [flatten_energy]
    change (∑ i : Unit,‖fderiv ℝ f₀ z (colReads c w)‖^2)≤_
    simp only [Fintype.sum_unique]
    refine ht.trans ?_
    have hCL := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hMass hC) hn
    change C * (c.1 ^ 2 + c.2 ^ 2) * initialGram F μ z w w ≤
      6 * priceC q₀^2*a*‖c‖^2*initialGram F μ z w w
    refine hCL.trans ?_
    have hNN : 0≤C*‖c‖^2*initialGram F μ z w w := by positivity
    change C * (2*‖c‖^2) * initialGram F μ z w w ≤ _
    calc
      _ = 2*(C*‖c‖^2*initialGram F μ z w w) := by ring
      _ ≤ 6*(C*‖c‖^2*initialGram F μ z w w) :=
        mul_le_mul_of_nonneg_right (by norm_num) hNN
      _ = _ := by dsimp [C]; ring
  | @append n R P hP r hr hr1 u b₀ b₁ f hf ih =>
    obtain ⟨H,hH,hpos,hprev⟩ := ih hs.1
    refine ⟨_,.append hH r hr hr1 u,?_,?_⟩
    · intro z w
      exact add_nonneg (hpos z.1 w)
        (local_nonneg hk ha hr hr1 hQ.2.1 hQ.2.2.1 hQ.2.2.2.1
          hscd hsc hLip x₀ hmode F u z.2 w)
    · intro z w c
      rw [first_energy R P hr hs.1 hs.2]
      let Y := localGram F hr hr1 μ u z.2
      let V₀ := colReads c.1 w
      let V₁ := scalarTriple c.2 w
      let g₁ := fderiv ℝ (leaf r f) z.2 V₁
      have hLeaf : leaf r f=(fun y : S=>correction F hr hr1 u y.1 (r⁻¹ • y.2)) := by
        funext y
        unfold leaf
        rw [hf]
        abel
      have hLoc (b : Bool) :
          ‖onePair b g₁‖^2≤C*(c.2.1^2+c.2.2.1^2+c.2.2.2^2)*Y w w := by
        have h := local_first hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode u b z.2 c.2 w
        change ‖fderiv ℝ (fun y : S=>includeBlock (some b) (onePair b
          (correction F hr hr1 u y.1 (r⁻¹ • y.2)))) z.2 V₁‖^2≤
          C*(c.2.1^2+c.2.2.1^2+c.2.2.2^2)*Y w w at h
        have heq : (fun y : S=>includeBlock (some b) (onePair b (correction F hr hr1 u y.1 (r⁻¹ • y.2))))=
          (fun y : S=>includeBlock (some b) (onePair b (leaf r f y))) :=
          funext fun y=>congrArg (fun w=>includeBlock (ι:=Fin d) (some b) (onePair b w))
            (congrFun hLeaf y).symm
        rw [heq] at h
        let L₀ := (includeBlock (ι:=Fin d) (some b)).comp (onePair (d:=d) b)
        have hD := ((L₀.hasFDerivAt).comp z.2
          (((leaf_smooth r hs.2).differentiable one_ne_zero z.2).hasFDerivAt)).fderiv
        change ‖fderiv ℝ (L₀ ∘ leaf r f) z.2 V₁‖^2≤_ at h
        rw [hD,comp_apply,comp_apply,includeBlock_norm] at h
        exact h
      have htr := triple_coeff_mass c.2
      have hv := hprev z.1 w c.1
      have hposY := local_nonneg hk ha hr hr1 hQ.2.1 hQ.2.2.1 hQ.2.2.2.1 hscd hsc hLip x₀ hmode F u z.2 w
      have hCL := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htr hC) hposY
      have h1 := (hLoc false).trans hCL
      have h2 := (hLoc true).trans hCL
      change ‖flatten (d:=d) (fderiv ℝ (primitive R P) z.1 V₀)‖^2+‖onePair false g₁‖^2+‖onePair true g₁‖^2≤_
      have hc₁ := pow_le_pow_left₀ (norm_nonneg c.1) (norm_fst_le c) 2
      have hc₂ := pow_le_pow_left₀ (norm_nonneg c.2) (norm_snd_le c) 2
      change ‖flatten (d:=d) (fderiv ℝ (primitive R P) z.1 V₀)‖^2+‖onePair false g₁‖^2+‖onePair true g₁‖^2≤
        6*priceC q₀^2*a*‖c‖^2*(H z.1 w+Y w w)
      have hV : ‖flatten (d:=d) (fderiv ℝ (primitive R P) z.1 V₀)‖^2≤6*C*‖c‖^2*H z.1 w :=
        (show _ ≤ 6*C*‖c.1‖^2*H z.1 w by simpa only [C,mul_assoc] using hv).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc₁ (by positivity)) (hpos z.1 w))
      have hA₁ : ‖onePair false g₁‖^2≤C*(3*‖c‖^2)*Y w w :=
        h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hc₂ (by norm_num)) hC) hposY)
      have hA₂ : ‖onePair true g₁‖^2≤C*(3*‖c‖^2)*Y w w :=
        h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hc₂ (by norm_num)) hC) hposY)
      exact (add_le_add (add_le_add hV hA₁) hA₂).trans_eq (by dsimp [C]; ring)

#print axioms native_first
end
end ColdStartV13.VisitStackPureGlobalFirst
