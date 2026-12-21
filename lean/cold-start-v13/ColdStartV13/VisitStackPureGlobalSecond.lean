import ColdStartV13.VisitStackPureGlobalFirst
import ColdStartV13.VisitStackNativeLeafSecond
import ColdStartV13.VisitStackProbeNorm

namespace ColdStartV13.VisitStackPureGlobalSecond
open Set Finset MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature
open ColdStartV13.VisitGramGeometry ColdStartV13.VisitFreshLocalRows
open ColdStartV13.VisitInitialPhysicalMarks ColdStartV13.VisitFreshPhysicalSplit
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.VisitStackPureLocalRowPrice ColdStartV13.VisitStackPureInitialRowPrice
open ColdStartV13.VisitStackPureGlobalFirst ColdStartV13.VisitStackNativeLeafSecond
open ColdStartV13.VisitStackColumnCurvature ColdStartV13.VisitScheduledInverseScore
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackArrayScale ColdStartV13.VisitStackMixedCorrection ColdStartV13.VisitStackNativeLeaves
open ColdStartV13.VisitStackMixedBlockJet ColdStartV13.VisitStackBlockEnergySplit
open ColdStartV13.VisitStackProjectedJet ColdStartV13.VisitStackProbeNorm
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

#print axioms native_second
end
end ColdStartV13.VisitStackPureGlobalSecond
