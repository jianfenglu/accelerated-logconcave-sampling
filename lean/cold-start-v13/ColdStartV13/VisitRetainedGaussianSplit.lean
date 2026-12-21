import ColdStartV13.VisitActualRetainedSource
namespace ColdStartV13.VisitRetainedGaussianSplit
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
open ColdStartV13.VisitNativeRetainedAffine ColdStartV13.VisitActualRetainedSource
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical ColdStartV13.VisitGainNativeSpare
open ColdStartV13.VisitSpareRead ColdStartV13.ComparisonPhysicalDraws ColdStartV13.RelativeDeBruijn
noncomputable section
set_option maxHeartbeats 1250000
def filled {d n : ℕ} (j : Fin n) (z : State d n×Space d) : State d n := z.1+atom j z.2
theorem filled_cont {d n : ℕ} (j : Fin n) : Continuous (filled (d:=d) j) := by
  unfold filled
  fun_prop

theorem filled_split {d n : ℕ} (j : Fin n) (x : State d n) : filled j (split j x)=x := by
  unfold filled split erase
  exact sub_add_cancel _ _

theorem read_adj {d n : ℕ} (j : Fin n) (w : ArraySpace n d) :
    (lift (basis j)).adjoint w=readBlock j w := by
  ext i
  rw [basis_adjoint,readBlock_apply]

theorem erase_as_rem {d n : ℕ} (j : Fin n) (w : State d n) :
    erase j w=(w.1,remainder (lift (basis j)) w.2) := by
  apply Prod.ext (by change w.1-0=w.1; rw [sub_zero])
  change w.2-lift (basis j) (readBlock j w.2)=remainder (lift (basis j)) w.2
  rw [←read_adj,show remainder (lift (basis j)) w.2=w.2-lift (basis j) ((lift (basis j)).adjoint w.2) from rfl]

theorem gaussian_factor {d n : ℕ} (j : Fin n) :
    let γ := stdGaussian (Space d)
    let Γ := γ.prod (stdGaussian (ArraySpace n d))
    Γ.map (split j) = (Γ.map (erase j)).prod γ := by
  intro γ Γ
  let J := lift (d:=d) (basis j)
  let μ := stdGaussian (ArraySpace n d)
  let K := fun z : ArraySpace n d => (remainder J z,J.adjoint z)
  let A : (Space d×ArraySpace n d)×Space d ≃ᵐ Space d×(ArraySpace n d×Space d) := MeasurableEquiv.prodAssoc
  have hJ := lift_isometry (d:=d) (basis j) (basis_unit j)
  have hI : μ.map K=(μ.map (remainder J)).prod γ := by
    have hi := (projection_indep_remainder J hJ).symm
    have hh := (indepFun_iff_map_prod_eq_prod_map_map (remainder J).continuous.aemeasurable J.adjoint.continuous.aemeasurable).1 hi
    rw [projection_stdGaussian J hJ] at hh
    exact hh
  have hK : Measurable K := (remainder J).continuous.measurable.prodMk J.adjoint.continuous.measurable
  have hE : erase (d:=d) j=Prod.map id (remainder J) := funext (erase_as_rem j)
  have hS : split (d:=d) j=A.symm ∘ Prod.map id K := by
    funext x
    exact Prod.ext (erase_as_rem j x) ((read_adj j x.2).symm)
  change (γ.prod μ).map (split j)=((γ.prod μ).map (erase j)).prod γ
  rw [hS,hE,←Measure.map_map A.symm.measurable (measurable_id.prodMap hK),
    ←Measure.map_prod_map γ μ measurable_id hK,
    ←Measure.map_prod_map γ μ measurable_id (remainder J).continuous.measurable,
    Measure.map_id,hI]
  exact (measurePreserving_prodAssoc γ (μ.map (remainder J)) γ).symm.map_eq

theorem map_density_leftInverse {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (S : A→B) (T : B→A) (hS : Measurable S) (hT : Measurable T)
    (ht : Function.LeftInverse T S) (h : A→ℝ≥0∞) (hh : Measurable h) :
    (μ.withDensity h).map S=(μ.map S).withDensity (h ∘ T) := by
  ext U hU
  rw [Measure.map_apply hS hU,withDensity_apply _ (hS hU),withDensity_apply _ hU]
  rw [←lintegral_indicator (hS hU),←lintegral_indicator hU,
    lintegral_map ((hh.comp hT).indicator hU) hS]
  apply lintegral_congr
  intro x
  simp only [Set.indicator,Set.mem_preimage,Function.comp_apply,ht x]
  rfl

theorem split_density {d n : ℕ} (j : Fin n) (C : State d n≃State d n)
    (hC : Continuous C) (hi : Continuous C.symm)
    (hs : ∀x,peek j (C x)=peek j x)
    (ht : ∀x w,C (x+atom j w)=C x+atom j w)
    (f : State d n→ℝ) (hf : Measurable f) :
    let γ := stdGaussian (Space d)
    let Γ := γ.prod (stdGaussian (ArraySpace n d))
    let μ := (Γ.map (erase j)).map C
    ((densityLaw Γ f).map C).map (split j) =
      (μ.prod γ).withDensity (fun z=>ENNReal.ofReal (f (C.symm z.1+atom j z.2))) := by
  intro γ Γ μ
  let F := Prod.map C (id : Space d→Space d)
  let S := split (d:=d) j
  let B := filled (d:=d) j
  let I := Prod.map C.symm (id : Space d→Space d)
  have hF : Measurable F := hC.measurable.prodMap measurable_id
  have hI : Measurable I := hi.measurable.prodMap measurable_id
  have hS : Measurable S := (split_cont j).measurable
  have hB : Measurable B := (filled_cont j).measurable
  have hB' : Function.LeftInverse B S := filled_split j
  have hI' : Function.LeftInverse I F := fun x=>Prod.ext (Equiv.symm_apply_apply C x.1) rfl
  have hSC : split j ∘ C = F ∘ S := funext (split_C C j hs ht)
  change (((Γ.withDensity (ENNReal.ofReal ∘ f)).map C).map (split j)) = _
  rw [Measure.map_map hS hC.measurable,hSC,←Measure.map_map hF hS,
    map_density_leftInverse Γ S B hS hB hB' _ (ENNReal.measurable_ofReal.comp hf),
    map_density_leftInverse _ F I hF hI hI' _ ((ENNReal.measurable_ofReal.comp hf).comp hB),
    gaussian_factor,←Measure.map_prod_map _ _ hC.measurable measurable_id,Measure.map_id]
  rfl
end
end ColdStartV13.VisitRetainedGaussianSplit
#print axioms ColdStartV13.VisitRetainedGaussianSplit.split_density
