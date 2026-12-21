import ColdStartV13.HeatLawSemigroup
import ColdStartV13.HeatEntropyDrop

/-!
# Actual entropy comparison pair for the discrete Wasserstein current

Here `ρ` is the restored position law, obtained by filling in variance
`b²` from the pre-noise reference at the chosen length. The same joint
Gaussian fluctuation is used in Z and B; neither endpoint is resampled.
-/
namespace ColdStartV13.KineticReferencePair
open MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.HeatLawSemigroup ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open ColdStartV13.TauCetiPort
open scoped ENNReal ProbabilityTheory
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual pair (Z,B) from the phase (X+bW,W) and a common independent
Gaussian of variance u+b². -/
def endpointLaw (Λ : Measure (E×E)) (b u : ℝ) : Measure (E×E) :=
  (Λ.prod (stdGaussian E)).map (fun z : (E×E)×E =>
    let Z := z.1.1 + Real.sqrt (u+b^2) • z.2
    (Z,Z-b • z.1.2))

/-- The same endpoint pair built with the two independent physical
Gaussians, position noise bG₀ and auxiliary smoothing noise √uG₂. -/
def physicalEndpointLaw (Λ : Measure (E×E)) (b u : ℝ) : Measure (E×E) :=
  (Λ.prod ((stdGaussian E).prod (stdGaussian E))).map
    (fun z : (E×E)×(E×E) =>
      let Z := z.1.1+b • z.2.1+Real.sqrt u • z.2.2
      (Z,Z-b • z.1.2))

/-- Recover the input position from the unsmoothed shifted phase. -/
def undoShift (b : ℝ) (z : E×E) : E := z.1-b • z.2

/-- Reference transition ρᵤ(dz) γ_{b²}(dy−z). The std deviation b is
kept explicit to make the same minus sign in the physical pair visible. -/
def endpointReference (ρ : Measure E) (b u : ℝ) : Measure (E×E) :=
  ((heatLaw ρ u).prod (stdGaussian E)).map
    (fun z : E×E => (z.1,z.1+b • z.2))

private theorem map_neg_gaussian :
    (stdGaussian E).map (fun x : E => -x) = stdGaussian E :=
  stdGaussian_map (LinearIsometryEquiv.neg ℝ (E:=E))

/-- Undoing the shift under the exact pre-noise reference recovers
variance b², yielding the entropy floor H_X≤A_s. -/
theorem undoShift_reference (ρ₀ : Measure E) [IsProbabilityMeasure ρ₀] (b : ℝ) (hb : 0 ≤ b) :
    (ρ₀.prod (stdGaussian E)).map (undoShift b) = heatLaw ρ₀ (b^2) := by
  have hm : Measurable (fun z : E×E => (z.1,-z.2)) := by fun_prop
  have hm' : Measurable (fun z : E×E => z.1+b • z.2) := by fun_prop
  have hMap : ((ρ₀.prod (stdGaussian E)).map (fun z : E×E => (z.1,-z.2))) =
      ρ₀.prod (stdGaussian E) := by
    change (ρ₀.prod (stdGaussian E)).map (Prod.map id (fun z : E => -z)) = _
    rw [← Measure.map_prod_map ρ₀ (stdGaussian E) measurable_id (by fun_prop),
      Measure.map_id, map_neg_gaussian]
  unfold heatLaw
  rw [Real.sqrt_sq hb]
  conv_rhs => rw [← hMap, Measure.map_map hm' hm]
  apply congrArg (Measure.map · (ρ₀.prod (stdGaussian E)))
  funext z
  simp [undoShift, smul_neg, sub_eq_add_neg]

theorem position_entropy_floor (Λ : Measure (E×E)) [IsProbabilityMeasure Λ]
    (ρ₀ : Measure E) [IsProbabilityMeasure ρ₀] {b : ℝ} (hb : 0 ≤ b) :
    klDiv (Λ.map (undoShift b)) (heatLaw ρ₀ (b^2)) ≤
      klDiv Λ (ρ₀.prod (stdGaussian E)) := by
  rw [← undoShift_reference ρ₀ b hb]
  apply klDiv_map_le
  unfold undoShift
  fun_prop

/-- Independent Gaussian noises of variances b²,u combine, in their true
joint law, to a single Gaussian of variance b²+u. -/
private theorem two_gaussians_eq {b u : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u) :
    ((stdGaussian E).prod (stdGaussian E)).map (fun z : E×E => b • z.1 + Real.sqrt u • z.2) =
      (stdGaussian E).map (fun z : E => Real.sqrt (u+b^2) • z) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 : Measurable (fun x : E => b • x) := by fun_prop
  have h2 : Measurable (fun x : E => Real.sqrt u • x) := by fun_prop
  have h3 : Measurable (fun x : E×E => x.1+x.2) := by fun_prop
  have hEq : ((stdGaussian E).prod (stdGaussian E)).map
      (fun z : E×E => b • z.1 + Real.sqrt u • z.2) =
        ((stdGaussian E).map (fun x : E => b • x)) ∗
          ((stdGaussian E).map (fun x : E => Real.sqrt u • x)) := by
    rw [Measure.conv,Measure.map_prod_map _ _ h1 h2,Measure.map_map h3 (h1.prodMap h2)]
    rfl
  rw [hEq]
  apply Measure.ext_of_charFun
  funext x
  rw [charFun_conv]
  simp only [charFun_map_smul,charFun_stdGaussian,← Complex.exp_add]
  congr 1
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hb,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have h (r : ℝ) (hr : 0 ≤ r) : ((Real.sqrt r:ℝ):ℂ)^2 = (r:ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt hr]
  push_cast [mul_pow]
  rw [h u hu,h (u+b^2) (by positivity)]
  push_cast
  ring

theorem physicalEndpointLaw_eq (Λ : Measure (E×E)) [IsProbabilityMeasure Λ] {b u : ℝ}
    (hb : 0 ≤ b) (hu : 0 ≤ u) :
    physicalEndpointLaw Λ b u = endpointLaw Λ b u := by
  let J := fun z : (E×E)×E => (z.1.1+z.2,z.1.1+z.2-b • z.1.2)
  have hJ : Measurable J := by unfold J; fun_prop
  have hT : Measurable (fun z : E×E => b • z.1+Real.sqrt u • z.2) := by fun_prop
  have hS : Measurable (fun z : E => Real.sqrt (u+b^2) • z) := by fun_prop
  have hEq : Λ.prod (((stdGaussian E).prod (stdGaussian E)).map
      (fun z : E×E => b • z.1+Real.sqrt u • z.2)) =
      Λ.prod ((stdGaussian E).map (fun z : E => Real.sqrt (u+b^2) • z)) := by
    rw [two_gaussians_eq hb hu]
  rw [← Measure.map_id (μ:=Λ), Measure.map_prod_map _ _ measurable_id hT,
    Measure.map_prod_map _ _ measurable_id hS] at hEq
  have h := congrArg (Measure.map J) hEq
  rw [Measure.map_map hJ (measurable_id.prodMap hT),
    Measure.map_map hJ (measurable_id.prodMap hS)] at h
  change _ = endpointLaw Λ b u at h
  have hF : physicalEndpointLaw Λ b u = ((Λ.prod ((stdGaussian E).prod (stdGaussian E))).map
      (J ∘ Prod.map id (fun z : E×E => b • z.1+Real.sqrt u • z.2))) := by
    unfold physicalEndpointLaw
    apply congrArg (Measure.map · _)
    funext z
    change (z.1.1+b • z.2.1+Real.sqrt u • z.2.2,
      z.1.1+b • z.2.1+Real.sqrt u • z.2.2-b • z.1.2) =
      (z.1.1+(b • z.2.1+Real.sqrt u • z.2.2),
        z.1.1+(b • z.2.1+Real.sqrt u • z.2.2)-b • z.1.2)
    rw [add_assoc]
  exact hF.trans h

/-- Testing the physical pair on the product reference gives the exact
heat transition, not just the right two marginals. -/
theorem endpointLaw_reference (ρ₀ : Measure E) [IsProbabilityMeasure ρ₀]
    {b u : ℝ} (hu : 0 ≤ u) :
    endpointLaw (ρ₀.prod (stdGaussian E)) b u =
      endpointReference (heatLaw ρ₀ (b^2)) b u := by
  let γ := stdGaussian E
  let v := u+b^2
  let f := fun z : E×E => (z.1,z.1+b • z.2)
  let a := fun z : E×E => z.1 + Real.sqrt v • z.2
  have hfm : Measurable f := by unfold f; fun_prop
  have ham : Measurable a := by unfold a; fun_prop
  have hNeg : Measurable (fun x : E => -x) := by fun_prop
  have hSwap : Measurable (fun z : (E×E)×E => ((z.1.1,z.2),z.1.2)) := by fun_prop
  have hMaps : ((ρ₀.prod γ).prod γ).map (fun z : (E×E)×E => ((z.1.1,z.2),z.1.2)) =
      (ρ₀.prod γ).prod γ := by
    apply Measure.ext_of_lintegral
    intro g hg
    let G := fun z : (E×E)×E => g ((z.1.1,z.2),z.1.2)
    have hG : Measurable G := hg.comp hSwap
    rw [lintegral_map hg hSwap]
    change (∫⁻ z, G z ∂(ρ₀.prod γ).prod γ) = _
    rw [lintegral_prod _ hG.aemeasurable, lintegral_prod _ hg.aemeasurable,
      lintegral_prod _ hG.lintegral_prod_right'.aemeasurable,
      lintegral_prod _ hg.lintegral_prod_right'.aemeasurable]
    apply lintegral_congr
    intro x
    exact lintegral_lintegral_swap
      (f := fun w g₀ : E => g ((x,g₀),w))
      (hg.comp
        (((measurable_const.prodMk measurable_snd).prodMk measurable_fst) :
          Measurable (fun z : E×E => ((x,z.2),z.1)))).aemeasurable
  have hA : (ρ₀.prod γ).map a = heatLaw (heatLaw ρ₀ (b^2)) u := by
    change heatLaw ρ₀ v = _
    rw [heatLaw_add ρ₀ (sq_nonneg b) hu,add_comm]
  have hMap : (((ρ₀.prod γ).prod γ).map (fun z : (E×E)×E => (a z.1,-z.2))) =
      (heatLaw (heatLaw ρ₀ (b^2)) u).prod γ := by
    change (((ρ₀.prod γ).prod γ).map (Prod.map a (fun x : E => -x))) = _
    rw [← Measure.map_prod_map _ _ ham hNeg,hA]
    congr 1
    exact map_neg_gaussian
  change (((ρ₀.prod γ).prod γ).map _) = (((heatLaw (heatLaw ρ₀ (b^2)) u).prod γ).map f)
  conv_rhs =>
    rw [← hMap]
    change Measure.map f (Measure.map (Prod.map a (fun x : E => -x)) ((ρ₀.prod γ).prod γ))
    rw [Measure.map_map hfm (ham.prodMap hNeg),← hMaps,
      Measure.map_map (hfm.comp (ham.prodMap hNeg)) hSwap]
  apply congrArg (Measure.map · _)
  funext z
  simp [a,f,v,smul_neg,sub_eq_add_neg]

/-- The exact data-processing step from the shifted phase to (Z,B). -/
theorem physical_endpoint_entropy_le (Λ : Measure (E×E)) [IsProbabilityMeasure Λ]
    (ρ₀ : Measure E) [IsProbabilityMeasure ρ₀] {b u : ℝ}
    (hb : 0 ≤ b) (hu : 0 ≤ u) :
    klDiv (physicalEndpointLaw Λ b u) (endpointReference (heatLaw ρ₀ (b^2)) b u) ≤
      klDiv Λ (ρ₀.prod (stdGaussian E)) := by
  rw [physicalEndpointLaw_eq Λ hb hu,← endpointLaw_reference ρ₀ hu]
  unfold endpointLaw
  have hM : Measurable (fun z : (E×E)×E =>
      (z.1.1+Real.sqrt (u+b^2) • z.2,z.1.1+Real.sqrt (u+b^2) • z.2-b • z.1.2)) := by fun_prop
  have h := klDiv_map_le (Λ.prod (stdGaussian E)) ((ρ₀.prod (stdGaussian E)).prod (stdGaussian E)) hM
  have hKL : klDiv (Λ.prod (stdGaussian E))
      ((ρ₀.prod (stdGaussian E)).prod (stdGaussian E)) = klDiv Λ (ρ₀.prod (stdGaussian E)) := by
    rw [← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_left]
  exact h.trans_eq hKL


/-- In the shared-noise pair, the B marginal is precisely the original
position convolved with variance u+b², with the W shear canceled. -/
theorem endpointLaw_snd (Λ : Measure (E×E)) [IsProbabilityMeasure Λ] (b u : ℝ) :
    (endpointLaw Λ b u).snd = heatLaw (Λ.map (undoShift b)) (u+b^2) := by
  let γ := stdGaussian E
  let a := fun z : E×E => z.1 + Real.sqrt (u+b^2) • z.2
  have ha : Measurable a := by unfold a; fun_prop
  have hs : Measurable (undoShift (E:=E) b) := by unfold undoShift; fun_prop
  have hF : Measurable (fun z : (E×E)×E =>
      (z.1.1+Real.sqrt (u+b^2) • z.2,z.1.1+Real.sqrt (u+b^2) • z.2-b • z.1.2)) := by fun_prop
  change ((Λ.prod γ).map _).map Prod.snd = _
  rw [Measure.map_map measurable_snd hF]
  change _ = (((Λ.map (undoShift b)).prod γ).map a)
  have hmap : ((Λ.map (undoShift b)).prod γ) =
      (Λ.prod γ).map (Prod.map (undoShift b) id) := by
    conv_lhs => rw [← Measure.map_id (μ:=γ)]
    exact Measure.map_prod_map _ _ hs measurable_id
  rw [hmap,Measure.map_map ha (hs.prodMap measurable_id)]
  apply congrArg (Measure.map · _)
  funext z
  change z.1.1+Real.sqrt (u+b^2) • z.2-b • z.1.2 =
    (z.1.1-b • z.1.2)+Real.sqrt (u+b^2) • z.2
  abel

/-- The two reference marginals are exactly ρᵤ and ρ_{u+b²}. -/
theorem endpointReference_marginals (ρ : Measure E) [IsProbabilityMeasure ρ]
    {b u : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u) :
    (endpointReference ρ b u).fst = heatLaw ρ u ∧
    (endpointReference ρ b u).snd = heatLaw ρ (u+b^2) := by
  have hf : Measurable (fun z : E×E => (z.1,z.1+b • z.2)) := by fun_prop
  constructor
  · rw [endpointReference,Measure.fst,Measure.map_map measurable_fst hf]
    exact Measure.fst_prod (μ:=heatLaw ρ u) (ν:=stdGaussian E)
  · rw [endpointReference,Measure.snd,Measure.map_map measurable_snd hf,← heatLaw_add ρ hu (sq_nonneg b)]
    change ((heatLaw ρ u).prod (stdGaussian E)).map (fun z : E×E => z.1+b • z.2) =
      ((heatLaw ρ u).prod (stdGaussian E)).map (fun z : E×E => z.1+Real.sqrt (b^2) • z.2)
    rw [Real.sqrt_sq hb]

/-- The physical B marginal is heat smoothing of the original input
position law: the W shear cancels before the two noises are combined. -/
theorem physicalEndpointLaw_snd (Λ : Measure (E×E)) [IsProbabilityMeasure Λ]
    {b u : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u) :
    (physicalEndpointLaw Λ b u).snd = heatLaw (Λ.map (undoShift b)) (u+b^2) := by
  rw [physicalEndpointLaw_eq Λ hb hu,endpointLaw_snd]

end
end ColdStartV13.KineticReferencePair

#print axioms ColdStartV13.KineticReferencePair.position_entropy_floor
#print axioms ColdStartV13.KineticReferencePair.physicalEndpointLaw_eq
#print axioms ColdStartV13.KineticReferencePair.endpointLaw_reference
#print axioms ColdStartV13.KineticReferencePair.physical_endpoint_entropy_le
#print axioms ColdStartV13.KineticReferencePair.endpointReference_marginals
#print axioms ColdStartV13.KineticReferencePair.physicalEndpointLaw_snd
