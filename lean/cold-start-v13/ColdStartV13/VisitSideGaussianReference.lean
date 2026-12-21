import ColdStartV13.VisitNativeSideFibres
namespace ColdStartV13.VisitSideGaussianReference
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.VisitNativeSideCoupling ColdStartV13.VisitNativeRetainedAffine ColdStartV13.VisitRetainedGaussianSplit
open ColdStartV13.VisitActualRetainedSource ColdStartV13.VisitNativeSideFibres ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical ColdStartV13.RelativeDeBruijn
noncomputable section
set_option maxHeartbeats 1450000

def rejoin {d n : ℕ} (j : Fin n) (z : ArraySpace n d×(Space d×Space d)) : State d n :=
  filled j ((z.2.1,z.1),z.2.2)

theorem rejoin_measurable {d n : ℕ} (j : Fin n) :
    Measurable (rejoin (d:=d) j) :=
  (filled_cont j).measurable.comp ((measurable_snd.fst.prodMk measurable_fst).prodMk measurable_snd.snd)

theorem rejoin_side_split {d n : ℕ} (j : Fin n) :
    Function.LeftInverse (rejoin (d:=d) j) (side ∘ split j) := filled_split j

def baseSide {d n : ℕ} (j : Fin n) : Measure (ArraySpace n d) :=
  (stdGaussian (ArraySpace n d)).map (remainder (lift (basis j)))

theorem gaussian_side {d n : ℕ} (j : Fin n) :
    let γ := stdGaussian (Space d)
    ((γ.prod (stdGaussian (ArraySpace n d))).map (split j)).map side =
      (baseSide (d:=d) j).prod (γ.prod γ) := by
  intro γ
  let μ := stdGaussian (ArraySpace n d)
  let U := remainder (lift (d:=d) (basis j))
  let A : (ArraySpace n d×Space d)×Space d≃ᵐ ArraySpace n d×(Space d×Space d) := MeasurableEquiv.prodAssoc
  let e : Space d×ArraySpace n d≃ᵐ ArraySpace n d×Space d := MeasurableEquiv.prodComm
  have hE : erase (d:=d) j=Prod.map id U := funext (erase_as_rem j)
  have hμ : (γ.prod μ).map (erase j)=γ.prod (μ.map U) := by
    rw [hE,←Measure.map_prod_map γ μ measurable_id U.continuous.measurable,Measure.map_id]
  rw [gaussian_factor,hμ,show side (d:=d) (n:=n)=A ∘ Prod.map e id from rfl,
    ←Measure.map_map A.measurable (e.measurable.prodMap measurable_id),
    ←Measure.map_prod_map _ γ e.measurable measurable_id,Measure.map_id]
  change ((((γ.prod (μ.map U)).map Prod.swap).prod γ).map A)=_
  rw [Measure.prod_swap]
  exact (measurePreserving_prodAssoc (μ.map U) γ γ).map_eq

theorem reference_density {d n : ℕ} (f : State d n→ℝ) (hf : Measurable f) :
    let Γ := (stdGaussian (Space d)).prod (stdGaussian (ArraySpace n d))
    (vol d n).withDensity (ENNReal.ofReal ∘ f) =
      Γ.withDensity (fun x=>ENNReal.ofReal (f x/(stdDensity x.1*stdDensity x.2))) := by
  intro Γ
  let B := fun x : State d n=>stdDensity x.1*stdDensity x.2
  have hB (x : State d n) : 0<B x := mul_pos (stdDensity_pos _) (stdDensity_pos _)
  have hBm : Measurable B :=
    (stdDensity_contDiff.continuous.measurable.comp measurable_fst).mul
      (stdDensity_contDiff.continuous.measurable.comp measurable_snd)
  have hG : Γ=(vol d n).withDensity (ENNReal.ofReal ∘ B) := by
    unfold Γ
    rw [stdGaussian_eq_densityLaw (E:=Space d)]
    exact densityLaw_prod_stdGaussian _ stdDensity_contDiff.continuous.measurable (fun x=>(stdDensity_pos x).le)
  rw [hG]
  change _=((vol d n).withDensity (ENNReal.ofReal ∘ B)).withDensity (ENNReal.ofReal ∘ (f/B))
  rw [←withDensity_mul _ (ENNReal.measurable_ofReal.comp hBm) (ENNReal.measurable_ofReal.comp (hf.div hBm))]
  congr 1
  funext x
  change ENNReal.ofReal (f x)=ENNReal.ofReal (B x)*ENNReal.ofReal (f x/B x)
  rw [←ENNReal.ofReal_mul (hB x).le,mul_div_cancel₀ _ (hB x).ne']

theorem side_density {d n : ℕ} (j : Fin n) (f : State d n→ℝ) (hf : Measurable f) :
    let γ := stdGaussian (Space d)
    let χ := fun z=>ENNReal.ofReal (f (rejoin j z)/(stdDensity (rejoin j z).1*stdDensity (rejoin j z).2))
    ((densityLaw (vol d n) f).map (split j)).map side =
      ((baseSide j).prod (γ.prod γ)).withDensity χ := by
  intro γ χ
  let Γ := γ.prod (stdGaussian (ArraySpace n d))
  let h := fun x : State d n=>ENNReal.ofReal (f x/(stdDensity x.1*stdDensity x.2))
  have hM : Measurable h := ENNReal.measurable_ofReal.comp (hf.div
    ((stdDensity_contDiff.continuous.measurable.comp measurable_fst).mul
      (stdDensity_contDiff.continuous.measurable.comp measurable_snd)))
  have hS := (split_cont (d:=d) j).measurable
  change (((vol d n).withDensity (ENNReal.ofReal ∘ f)).map (split j)).map side=_
  rw [reference_density f hf,Measure.map_map side_measurable hS,
    map_density_leftInverse Γ (side ∘ split j) (rejoin j) (side_measurable.comp hS)
      (rejoin_measurable j) (rejoin_side_split j) h hM,
    ←Measure.map_map side_measurable hS,gaussian_side]
  rfl
end
end ColdStartV13.VisitSideGaussianReference
#print axioms ColdStartV13.VisitSideGaussianReference.side_density
