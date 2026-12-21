import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainB2JetTools
import ColdStartV13.VisitStackColumnCurvature
import ColdStartV13.VisitStackNativeLeaves
import ColdStartV13.VisitStackPureGlobalFirst
import ColdStartV13.VisitStackPureLocalRowPrice

/-! The chronological Hessian estimate on the actual single spatial scalar-routed column. The curvature is the same native discrete H_* and each output uses its literal radius. Adapted from the pinned native sources at 0624dece. -/
namespace ColdStartV13.V0808GainB2PureBill.PureLocalSecondPrice
open Set Finset MeasureTheory
open ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGramGeometry ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.ForceMixing
open ColdStartV13.VisitLocalAugmentedReadoutJets ColdStartV13.VisitLocalAugmentedClockRows
open ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshPhysicalTriple
open ColdStartV13.VisitStackLocalNativeHessian ColdStartV13.VisitStackLocalBankMatch
open ColdStartV13.VisitStackColumnCurvature ColdStartV13.VisitScheduledInverseScore
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.VisitStackPureLocalRowPrice
open scoped ContDiff
noncomputable section
variable {d p : ℕ} {q L r : ℝ}
local notation "E" => V (Fin d)
local notation "S" => Triple (Fin d)

theorem local_second {B K s : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : E→ℝ} {κ : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) (u : Times) (b : Bool)
    {X J : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [CompleteSpace X] [Fintype J]
    (e : OrthonormalBasis J ℝ X) (α : X→S) (x : X) (hα : DifferentiableAt ℝ α x)
    (c : ℝ×(ℝ×ℝ)) (z : E) :
    let a := Precision.a B K
    let q := Precision.q B K
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let H := localGram F hr hr1 μ u (α x)
    let φ := fun y : S=>includeBlock (some b) (onePair b (correction F hr hr1 u y.1 (r⁻¹ • y.2)))
    hsSq e (r • fderiv ℝ (fun y=>fderiv ℝ φ (α y) (scalarTriple c z)) x)≤
      9*(priceC q)^2*a*‖fderiv ℝ α x‖^2*(c.1^2+c.2.1^2+c.2.2^2)*H z z := by
  intro a q F μ H φ
  let P := physicalPack (d:=d) r
  let G := fun j : Fin d→ℝ=>H (WithLp.toLp 2 j) (WithLp.toLp 2 j)
  have ha : 0<a := Precision.a_pos (by omega)
  have h := (physical_rows hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode u b
    e α x hα (scalarTriple c z)).2
  have hR : 0≤blockReference (fun j=>G j/a) (P (scalarTriple c z)) := by
    unfold G
    apply blockReference_nonneg
    intro j
    apply div_nonneg _ ha.le
    rw [localGram_read]
    apply Finset.sum_nonneg
    intro i _
    let ρ := physicalClockRadius (s*B) q (Precision.bits B K s) r (.inl i)
    have hschedule := scheduled_row_inputs hB hK hdy hCut
    have hq : 0<q := hschedule.2.1
    have hq' : q≤1/2 := hschedule.2.2.1
    have hL : 2≤(Precision.bits B K s:ℝ) := hschedule.2.2.2.1
    have hq₂ : q^2≤1/2 := by nlinarith [sq_nonneg q]
    obtain ⟨hρ,hρ'⟩ := scale_bounds (p:=s*B) (sq_pos_of_pos hq) hq₂ hL i
    let y := physicalReadRows F hr hr1 0 (pairWeights (s*B) r q (Precision.bits B K s) u) (P (α x)) (.inl i)
    have hP : 0<ρ := mul_pos hr hρ
    have hP' : ρ≤1 := (mul_le_of_le_one_right hr.le hρ').trans hr1
    have hκ : 0<κ := by linarith
    have hh := (v13_normalized_posterior_curvature hk ha hP hP' hsc
      (hU.differentiable one_ne_zero) hLip x₀ hmode).2.1 y (WithLp.toLp 2 j)
    exact (show 0≤a/(κ+a)*‖WithLp.toLp 2 j‖^2 by positivity).trans hh.1
  let G₁ : (Fin d→ℝ)→ℝ := fun j=>∑ i : Cube (s*B),
    smoothHessian μ (physicalClockRadius (s*B) q (Precision.bits B K s) r (.inl i))
      (physicalReadRows F hr hr1 0 (pairWeights (s*B) r q (Precision.bits B K s) u)
        (P (α x)) (.inl i)) (WithLp.toLp 2 j) (WithLp.toLp 2 j)
  have eG : G₁=G := funext fun j=>(localGram_read F hr hr1 μ u (α x) (WithLp.toLp 2 j)).symm
  change hsSq e (fderiv ℝ (fun y=>fderiv ℝ φ (α y) (scalarTriple c z)) x)≤
    9*(priceC q*a)^2*‖fderiv ℝ α x‖^2*
      (Real.sqrt (blockReference (fun j=>G₁ j/a) (P (scalarTriple c z))))^2 at h
  rw [eG,Real.sq_sqrt hR] at h
  have hNorm : blockReference (fun j=>G j/a) (P (scalarTriple c z)) =
      r⁻¹^2*(c.1^2+c.2.1^2+c.2.2^2)*H z z/a := by
    unfold blockReference
    rw [←Finset.sum_div]
    exact congrArg (fun t=>t/a) (physical_column_gram r H c z)
  let D := fderiv ℝ (fun y=>fderiv ℝ φ (α y) (scalarTriple c z)) x
  have hscale : hsSq e (r • D)=r^2*hsSq e D := by
    unfold hsSq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  change hsSq e (r • D)≤_
  rw [hscale]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg r)).trans_eq ?_
  rw [hNorm]
  field_simp [hr.ne',ha.ne']

#print axioms local_second
end
end ColdStartV13.V0808GainB2PureBill.PureLocalSecondPrice

namespace ColdStartV13.V0808GainB2PureBill.NativeLeafSecond
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGramGeometry ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.VisitStackMixedBlockJet ColdStartV13.V0808GainB2JetTools.ProjectedJet
open ColdStartV13.V0808GainB2PureBill.PureLocalSecondPrice ColdStartV13.VisitStackPureLocalRowPrice
open ColdStartV13.VisitStackLocalBankMatch ColdStartV13.VisitStackColumnCurvature
open ColdStartV13.VisitScheduledInverseScore
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "S" => E×(E×E)

/-- One output component in its literal unpadded local row. This is
the checked local Hessian shape needed for adding actual blocks, not
just the padded joint row representation. -/
theorem leaf_second {B K s : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : E→ℝ} {κ r : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) (u : Times) (b : Bool)
    (f : S→E×E) (hf : ContDiff ℝ 2 f)
    (he : ∀ x,f x=x.2+correction (posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode)
      hr hr1 u x.1 x.2)
    {X I : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [CompleteSpace X] [Fintype I]
    (e : OrthonormalBasis I ℝ X) (ψ : X→S) (x : X) (hψ : DifferentiableAt ℝ ψ x)
    (c : ℝ×(ℝ×ℝ)) (z : E) :
    let a := Precision.a B K
    let q := Precision.q B K
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let H := localGram F hr hr1 (gibbs (scaledPotential U a)) u (ψ x)
    let D := fderiv ℝ (fun y=>fderiv ℝ (leaf r f) (ψ y) (scalarTriple c z)) x
    hsSq e (r • ((onePair b).comp D))≤
      9*(priceC q)^2*a*‖fderiv ℝ ψ x‖^2*(c.1^2+c.2.1^2+c.2.2^2)*H z z := by
  intro a q F H D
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
  have h := local_second hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode u b e ψ x hψ c z
  change hsSq e (r • fderiv ℝ (fun y=>fderiv ℝ φ (ψ y) (scalarTriple c z)) x)≤_ at h
  rw [hEq,post_row Q (leaf r f) (leaf_smooth r hf) (scalarTriple c z) ψ x hψ] at h
  change hsSq e (r • (Q.comp D))≤_ at h
  rw [show Q.comp D=(includeBlock (ι:=Fin d) (some b)).comp ((onePair b).comp D) by
    exact ContinuousLinearMap.comp_assoc ..,padded_hs] at h
  exact h

#print axioms leaf_second
end
end ColdStartV13.V0808GainB2PureBill.NativeLeafSecond

namespace ColdStartV13.V0808GainB2PureBill.PureGlobalSecond
open Set Finset MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature
open ColdStartV13.VisitGramGeometry ColdStartV13.VisitFreshLocalRows
open ColdStartV13.VisitInitialPhysicalMarks ColdStartV13.VisitFreshPhysicalSplit
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.VisitStackPureLocalRowPrice ColdStartV13.VisitStackPureInitialRowPrice
open ColdStartV13.VisitStackPureGlobalFirst ColdStartV13.V0808GainB2PureBill.NativeLeafSecond
open ColdStartV13.VisitStackColumnCurvature ColdStartV13.VisitScheduledInverseScore
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackArrayScale ColdStartV13.VisitStackMixedCorrection ColdStartV13.VisitStackNativeLeaves
open ColdStartV13.VisitStackMixedBlockJet ColdStartV13.VisitStackBlockEnergySplit
open ColdStartV13.V0808GainB2JetTools.ProjectedJet ColdStartV13.V0808GainB2JetTools.ProbeNorm
open ColdStartV13.VisitStackFlatRows ColdStartV13.VisitStackScalarColumn ColdStartV13.VisitStackLocalBankMatch
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

set_option maxHeartbeats 700000

/-- Radius-weighted tested second derivatives of all actual primitive
rows, with the same native discrete H_* as the first derivative.
The test curve ψ is arbitrary; specializing it to the fixed-observed
read trajectory does not change either the fitted law or the weight. -/
theorem native_second {B K s n : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : E→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : E) (hmode : ∀ x,U x₀≤U x)
    (R : Radii n) (P : Program E n) (hs : smooth 2 P)
    (hP : Realized (posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode)
      (scheduled_row_inputs hB hK hdy hCut).1 R P) :
    let q₀ := Precision.q B K
    let a := Precision.a B K
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    ∃ H : Reads E n→E→ℝ,DiscreteH F μ R H ∧ (∀ z w,0≤H z w) ∧
      ∀ {X I : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
        [FiniteDimensional ℝ X] [CompleteSpace X] [Fintype I]
        (e : OrthonormalBasis I ℝ X) (ψ : X→Reads E n) (x : X)
        (_hψ : DifferentiableAt ℝ ψ x) (z : E) (c : Reads ℝ n),
        let D := fderiv ℝ (fun y=>fderiv ℝ (primitive R P) (ψ y) (colReads c z)) x
        hsSq e ((flatten (d:=d)).comp ((forward R).comp D))≤
          54*(priceC q₀)^2*a*‖fderiv ℝ ψ x‖^2*‖c‖^2*H (ψ x) z := by
  intro q₀ a F μ
  let C := (priceC q₀)^2*a
  have ha : 0<a := Precision.a_pos (by omega)
  have hC : 0≤C := by dsimp [C]; positivity
  have hscd := hU.differentiable one_ne_zero
  have hQ := scheduled_row_inputs hB hK hdy hCut
  induction hP with
  | root v hv f hf =>
    refine ⟨_,.root,init_nonneg hk ha hscd hsc hLip x₀ hmode F,?_⟩
    intro X I _ _ _ _ _ e ψ x hψ z c D
    let f₀ := primitive Radii.root (Program.root (v/2) f)
    let g := fun y : E×E=>includeBlock true (f₀ y)
    let Q := includeBlock (ι:=Fin d) true
    have hInput : ContDiff ℝ 2 f₀ := primitive_reg Radii.root (.root (v/2) f) hs
    have he : g=(fun y : E×E=>includeBlock true (VisitInitialPhysicalMarks.read F (v/2) false (twoBlock y))) := by
      funext y
      exact congrArg (fun z : E=>includeBlock true z) (root_primitive F hQ.1 v f hf y)
    have h := (initial_prices hB hK hdy hCut hk hU hsc hLip x₀ hmode hv e ψ x hψ c z).2
    change hsSq e (fderiv ℝ (fun y=>fderiv ℝ
      (fun b : E×E=>includeBlock true (VisitInitialPhysicalMarks.read F (v/2) false (twoBlock b)))
      (ψ y) (colReads c z)) x)≤4*(priceC q₀)^2*a*‖fderiv ℝ ψ x‖^2*(c.1^2+c.2^2)*initialGram F μ (ψ x) z z at h
    rw [←he] at h
    change hsSq e (fderiv ℝ (fun y=>fderiv ℝ (Q∘f₀) (ψ y) (colReads c z)) x)≤_ at h
    rw [post_row Q f₀ hInput (colReads c z) ψ x hψ] at h
    change hsSq e (Q.comp D)≤_ at h
    let Droot : X→L[ℝ]E := D
    have e₁ : hsSq e (Q.comp D)=hsSq e Droot := by
      unfold hsSq
      apply Finset.sum_congr rfl
      intro j _
      change ‖includeBlock true (Droot (e j))‖^2=‖Droot (e j)‖^2
      rw [includeBlock_norm]
    have e₂ : hsSq e ((flatten (d:=d)).comp ((forward Radii.root).comp D))=hsSq e Droot := by
      unfold hsSq
      apply Finset.sum_congr rfl
      intro j _
      change ‖(flatten (d:=d) (n:=0)) (D (e j))‖^2=_
      rw [flatten_energy]
      change (∑ i : Unit,‖D (e j)‖^2)=_
      simp only [Fintype.sum_unique]
      rfl
    rw [e₁] at h
    rw [e₂]
    have hn := init_nonneg hk ha hscd hsc hLip x₀ hmode F (ψ x) z
    have hM := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pair_coeff_mass c)
        (show 0≤4*C*‖fderiv ℝ ψ x‖^2 by positivity)) hn
    have h' : hsSq e Droot≤4*C*‖fderiv ℝ ψ x‖^2*(c.1^2+c.2^2)*initialGram F μ (ψ x) z z :=
      by simpa only [C,mul_assoc] using h
    change _ ≤ 4*C*‖fderiv ℝ ψ x‖^2*(2*‖c‖^2)*initialGram F μ (ψ x) z z at hM
    have hh := h'.trans hM
    have hnon : 0≤C*‖fderiv ℝ ψ x‖^2*‖c‖^2*initialGram F μ (ψ x) z z := by positivity
    have hOut : hsSq e Droot≤54*C*‖fderiv ℝ ψ x‖^2*‖c‖^2*initialGram F μ (ψ x) z z := by
      calc
        _ ≤ _ := hh
        _ = 8*(C*‖fderiv ℝ ψ x‖^2*‖c‖^2*initialGram F μ (ψ x) z z) := by ring
        _ ≤ 54*(C*‖fderiv ℝ ψ x‖^2*‖c‖^2*initialGram F μ (ψ x) z z) :=
          mul_le_mul_of_nonneg_right (by norm_num) hnon
        _ = _ := by ring
    simpa only [C,mul_assoc] using hOut
  | @append n R P hP r hr hr1 u b₀ b₁ f hf ih =>
    obtain ⟨H,hH,hpos,hPrev⟩ := ih hs.1
    refine ⟨_,.append hH r hr hr1 u,?_,?_⟩
    · intro z w
      exact add_nonneg (hpos z.1 w)
        (local_nonneg hk ha hr hr1 hQ.2.1 hQ.2.2.1 hQ.2.2.2.1 hscd hsc hLip x₀ hmode F u z.2 w)
    · intro X I _ _ _ _ _ e ψ x hψ z c D
      let ψ₀ : X→Reads E n := fun y=> (ψ y).1
      let ψ₁ : X→E×(E×E) := fun y=> (ψ y).2
      have hψ₀ : DifferentiableAt ℝ ψ₀ x := hψ.fst
      have hψ₁ : DifferentiableAt ℝ ψ₁ x := hψ.snd
      let w₀ : Reads E n := colReads c.1 z
      let w₁ : E×(E×E) := scalarTriple c.2 z
      let D₀ : X→L[ℝ]Array E n := fderiv ℝ (fun y=>fderiv ℝ (primitive R P) (ψ₀ y) w₀) x
      let D₁ : X→L[ℝ](E×E) := fderiv ℝ (fun y=>fderiv ℝ (leaf r f) (ψ₁ y) w₁) x
      let Y := localGram F hr hr1 μ u (ψ₁ x)
      have hW : colReads c z = (w₀,w₁) := rfl
      have hD : D = fderiv ℝ (fun y=>fderiv ℝ (primitive (R.append r hr)
          (.block P b₀ b₁ f)) (ψ y) (w₀,w₁)) x := by
        dsimp only [D]
        rw [hW]
      have hSplit : hsSq e ((flatten (d:=d)).comp ((forward (R.append r hr)).comp D)) =
        hsSq e ((flatten (d:=d)).comp ((forward R).comp D₀))+
          hsSq e (r • ((onePair (d:=d) false).comp D₁))+hsSq e (r • ((onePair (d:=d) true).comp D₁)) := by
        rw [hD]
        exact derivative_energy (d:=d) R P (a:=b₀) (b:=b₁) hr hs.1 hs.2 e ψ x hψ (w₀,w₁)
      rw [hSplit]
      have hn := local_nonneg hk ha hr hr1 hQ.2.1 hQ.2.2.1 hQ.2.2.2.1 hscd hsc hLip x₀ hmode F u (ψ₁ x) z
      have hM₀ := pow_le_pow_left₀ (norm_nonneg (fderiv ℝ ψ₀ x)) (probe_fst_norm ψ x hψ) 2
      have hM₁ := pow_le_pow_left₀ (norm_nonneg (fderiv ℝ ψ₁ x)) (probe_snd_norm ψ x hψ) 2
      have hc₀ := pow_le_pow_left₀ (norm_nonneg c.1) (norm_fst_le c) 2
      have hc₁ := (triple_coeff_mass c.2).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg c.2) (norm_snd_le c) 2) (by norm_num))
      have h₀ := hPrev e ψ₀ x hψ₀ z c.1
      have h₀' : hsSq e ((flatten (d:=d)).comp ((forward R).comp D₀))≤
         54*C*‖fderiv ℝ ψ₀ x‖^2*‖c.1‖^2*H (ψ₀ x) z := by
        simpa only [C,mul_assoc] using h₀
      have hu (b : Bool) := leaf_second hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode u b f hs.2 hf
        e ψ₁ x hψ₁ c.2 z
      have hA : hsSq e ((flatten (d:=d)).comp ((forward R).comp D₀))≤
          54*C*‖fderiv ℝ ψ x‖^2*‖c‖^2*H (ψ₀ x) z := by
        refine h₀'.trans (mul_le_mul_of_nonneg_right ?_ (hpos _ _))
        exact mul_le_mul (mul_le_mul_of_nonneg_left hM₀ (by positivity)) hc₀ (sq_nonneg _) (by positivity)
      have hB' (b : Bool) : hsSq e (r • ((onePair (d:=d) b).comp D₁))≤
         9*C*‖fderiv ℝ ψ x‖^2*(3*‖c‖^2)*Y z z := by
        have hLeaf : hsSq e (r • ((onePair (d:=d) b).comp D₁))≤
            9*C*‖fderiv ℝ ψ₁ x‖^2*(c.2.1^2+c.2.2.1^2+c.2.2.2^2)*Y z z := by
          simpa only [C,mul_assoc] using hu b
        have hC₉ : 0≤9*C := by positivity
        have hB₁ : 0≤9*C*‖fderiv ℝ ψ x‖^2 := mul_nonneg hC₉ (sq_nonneg _)
        have hB₂ : 0≤c.2.1^2+c.2.2.1^2+c.2.2.2^2 := by positivity
        exact hLeaf.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hM₁ hC₉) hc₁ hB₂ hB₁) hn)
      have hOut : hsSq e ((flatten (d:=d)).comp ((forward R).comp D₀))+
        hsSq e (r • ((onePair (d:=d) false).comp D₁))+hsSq e (r • ((onePair (d:=d) true).comp D₁))≤
          54*C*‖fderiv ℝ ψ x‖^2*‖c‖^2*(H (ψ₀ x) z+Y z z) :=
        (add_le_add (add_le_add hA (hB' false)) (hB' true)).trans_eq (by ring)
      simpa only [C,mul_assoc] using hOut

/-- The exact PureBill and same nonnegative DiscreteH consumed by SelectedNumerical. -/
theorem actual {B K s n : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : E→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : E) (hmode : ∀ x,U x₀≤U x)
    (R : Radii n) (P : Program E n) (hs : smooth 2 P)
    (hP : Realized (posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode)
      (scheduled_row_inputs hB hK hdy hCut).1 R P) :
    ∃ H : Reads E n→E→ℝ,
      DiscreteH (posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode)
        (gibbs (scaledPotential U (Precision.a B K))) R H ∧
      (∀ w z,0≤H w z) ∧
      ∀ {I : Type} [Fintype I] (ε : OrthonormalBasis I ℝ E)
        (ψ : E→Reads E n) (x : E), DifferentiableAt ℝ ψ x →
        ∀ (z : E) (c : Reads ℝ n),
          let D := fderiv ℝ (fun y=>fderiv ℝ (primitive R P) (ψ y) (colReads c z)) x
          hsSq ε ((flatten (d:=d)).comp ((forward R).comp D))≤
            54*(priceC (Precision.q B K))^2*Precision.a B K*
              ‖fderiv ℝ ψ x‖^2*‖c‖^2*H (ψ x) z := by
  obtain ⟨H,hH,hPos,hBill⟩ :=
    native_second hB hK hdy hCut hk hU hsc hLip x₀ hmode R P hs hP
  refine ⟨H,hH,hPos,?_⟩
  intro I hI ε ψ x hψ z c
  exact hBill ε ψ x hψ z c

#print axioms native_second
end
end ColdStartV13.V0808GainB2PureBill.PureGlobalSecond


#assert_standard_axioms ColdStartV13.V0808GainB2PureBill.PureLocalSecondPrice.local_second
#assert_standard_axioms ColdStartV13.V0808GainB2PureBill.PureGlobalSecond.native_second
#assert_standard_axioms ColdStartV13.V0808GainB2PureBill.PureGlobalSecond.actual
