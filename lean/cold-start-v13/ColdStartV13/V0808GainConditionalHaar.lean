import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainPhysicalSplit
import ColdStartV13.VisitNativeTranslatedReference
import ColdStartV13.VisitParametricRetainedMap
import ColdStartV13.RetainedWarmLikelihood
import ColdStartV13.HeatTail
import Mathlib.Probability.Kernel.Disintegration.Unique

/-! Thin exact conditional Haar geometry for the original erased
physical side. Uses the canonical normalized fibre of the actual unit
law, not a replacement kernel. Native projected-score and any
time-curvature or motion-price layers are not imported. -/

namespace ColdStartV13.V0808GainConditionalHaar.SideMap
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning
noncomputable section
variable {d : ℕ}
def side {n : ℕ} (z : State d n×Space d) : ArraySpace n d×(Space d×Space d) :=
  (z.1.2,(z.1.1,z.2))

theorem side_measurable {n : ℕ} : Measurable (side (d:=d) (n:=n)) := by unfold side; fun_prop
end
end ColdStartV13.V0808GainConditionalHaar.SideMap

namespace ColdStartV13.V0808GainConditionalHaar.SideFibres
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace MeasureTheory ProbabilityTheory
open ColdStartV13.V0808GainConditionalHaar.SideMap ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitPhysicalSourceKernels
noncomputable section
set_option maxHeartbeats 1100000

/-- Reindex the retained first coordinate by a literal measurable equivalence;
this does not add a second conditional distribution. -/
theorem map_retained {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace E]
    (ν : Measure A) [IsFiniteMeasure ν] (K : Kernel A E) [IsMarkovKernel K] (e : A≃ᵐ B) :
    (ν ⊗ₘ K).map (Prod.map e id)=ν.map e ⊗ₘ (K.comap e.symm e.symm.measurable) := by
  apply Measure.ext_of_lintegral
  intro g hg
  have h1 : Measurable (Prod.map e id : A×E→B×E) := e.measurable.prodMap measurable_id
  have h2 : Measurable (fun y : B=>∫⁻ z,g (y,z) ∂K (e.symm y)) := by
    exact hg.lintegral_kernel_prod_right' (κ:=K.comap e.symm e.symm.measurable)
  rw [lintegral_map hg h1]
  change (∫⁻ a : A×E, (g ∘ Prod.map e id) a ∂ν ⊗ₘ K)=_
  rw [Measure.lintegral_compProd (hg.comp h1),
    Measure.lintegral_compProd hg,show (fun y : B=>∫⁻ z,g (y,z) ∂(K.comap e.symm e.symm.measurable) y)=
      (fun y : B=>∫⁻ z,g (y,z) ∂K (e.symm y)) from rfl,lintegral_map h2 e.measurable]
  simp only [Prod.map_apply,id_eq,MeasurableEquiv.symm_apply_apply,Function.comp_apply]

variable {d n : ℕ}

def retainedSwap (ν : Measure (State d n)) : Measure (ArraySpace n d×Space d) :=
  ν.map MeasurableEquiv.prodComm

theorem retainedSwap_prob (ν : Measure (State d n)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (retainedSwap ν) :=
  (Measure.isProbabilityMeasure_map_iff MeasurableEquiv.prodComm.measurable.aemeasurable).2 inferInstance

def sideSpareKernel (K : Kernel (State d n) (Space d)) :
    Kernel (ArraySpace n d×Space d) (Space d) :=
  K.comap Prod.swap measurable_swap

theorem sideSpareKernel_markov (K : Kernel (State d n) (Space d)) [IsMarkovKernel K] :
    IsMarkovKernel (sideSpareKernel K) := by
  unfold sideSpareKernel
  infer_instance

theorem actual_factor (ν : Measure (State d n)) [IsProbabilityMeasure ν]
    (K : Kernel (State d n) (Space d)) [IsMarkovKernel K] :
    let R := retainedSwap ν
    letI := retainedSwap_prob ν
    (ν ⊗ₘ K).map side=R.fst ⊗ₘ (R.condKernel ⊗ₖ sideSpareKernel K) := by
  intro R
  let : IsProbabilityMeasure R := retainedSwap_prob ν
  let e : State d n ≃ᵐ ArraySpace n d×Space d := MeasurableEquiv.prodComm
  let S := sideSpareKernel K
  let : IsMarkovKernel S := sideSpareKernel_markov K
  let A : (ArraySpace n d×Space d)×Space d ≃ᵐ ArraySpace n d×(Space d×Space d) :=
    MeasurableEquiv.prodAssoc
  have hE : (ν ⊗ₘ K).map (Prod.map e id)=R ⊗ₘ S := map_retained ν K e
  have hSide : side (d:=d) (n:=n)=A ∘ Prod.map e id := rfl
  rw [hSide,←Measure.map_map A.measurable (e.measurable.prodMap measurable_id),hE]
  conv_lhs => rw [←R.disintegrate R.condKernel]
  exact Measure.compProd_assoc'
end
end ColdStartV13.V0808GainConditionalHaar.SideFibres

namespace ColdStartV13.V0808GainConditionalHaar.SideReference
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.V0808GainConditionalHaar.SideMap ColdStartV13.V0808GainPhysicalSplitMap
open ColdStartV13.V0808GainPhysicalSplitMap ColdStartV13.V0808GainConditionalHaar.SideFibres ColdStartV13.VisitNativeTraceRead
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
end ColdStartV13.V0808GainConditionalHaar.SideReference


namespace ColdStartV13.V0808GainConditionalHaar.SideReferenceExact
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.V0808GainConditionalHaar.SideReference ColdStartV13.VisitNativeTranslatedReference ColdStartV13.V0808GainPhysicalSplitMap
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitComplementDensity ColdStartV13.ComparisonPhysicalDraws ColdStartV13.HeatEquation
noncomputable section
export ColdStartV13.V0808GainPhysicalSplitReference (atom_norm_sq density_factor)
set_option maxHeartbeats 1100000
theorem side_supported {d n : ℕ} (j : Fin n) :
    ∀ᵐ a ∂baseSide (d:=d) j, readBlock j a=0 := by
  let J := lift (d:=d) (basis j)
  have hJ := lift_isometry (d:=d) (basis j) (basis_unit j)
  have h : ∀ a : ArraySpace n d, readBlock j (remainder J a)=0 := by
    intro a
    rw [←read_adj,read_remainder_zero J hJ]
  unfold baseSide
  exact (ae_map_iff (remainder J).continuous.measurable.aemeasurable
    (measurableSet_eq_fun (readBlock j).continuous.measurable measurable_const)).2 (ae_of_all _ h)

theorem actual_reference {d n : ℕ} (P : Measure (Space d)) (r : ℝ)
    (D : ArraySpace n d→L[ℝ]Space d) (j : Fin n) (hD : ∀u,D (atom j u).2=0)
    (a : ArraySpace n d) (ha : readBlock j a=0) (z : Space d×Space d) :
    ref P r D (rejoin j (a,z)) =
      (stdDensity a/stdDensity (0:Space d))*(density P r (z.1+D a)*stdDensity z.2) := by
  change density P r (z.1+0+D (a+(atom j z.2).2))*stdDensity (a+(atom j z.2).2)=_
  rw [add_zero,map_add,hD,add_zero,density_factor j a ha]
  ring
end
end ColdStartV13.V0808GainConditionalHaar.SideReferenceExact

namespace ColdStartV13.V0808GainConditionalHaar.SideReference
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitNativeAncestralDensity
noncomputable section
instance baseSide_prob {d n : ℕ} (j : Fin n) : IsProbabilityMeasure (baseSide (d:=d) j) := by
  unfold baseSide
  exact (Measure.isProbabilityMeasure_map_iff (remainder (lift (d:=d) (basis j))).continuous.measurable.aemeasurable).2 inferInstance
end
end ColdStartV13.V0808GainConditionalHaar.SideReference

namespace ColdStartV13.V0808GainConditionalHaar.CanonicalFibre
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory
open ColdStartV13.V0808GainPhysicalSplitMass ColdStartV13.V0808GainSameLawFibre
open ColdStartV13.V0808GainPhysicalSplitMap ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning
noncomputable section
def canonicalSpare {d n : ℕ} (j : Fin n) (f : State d n→ℝ) : Kernel (State d n) (Space d) :=
  fibre volume (fun z=>ENNReal.ofReal (f (filled j z)))

theorem canonicalSpare_markov {d n : ℕ} (j : Fin n) (f : State d n→ℝ)
    (hf : Measurable f) (hP : ∀x,0<f x) {C b : ℝ} (hC : 0<C) (hb : 0<b)
    (h : ∀x,f x≤C*Real.exp (-b*‖x‖^2)) :
    IsMarkovKernel (canonicalSpare j f) := by
  have hQ : Measurable (fun z : State d n×Space d=>ENNReal.ofReal (f (filled j z))) :=
    (hf.comp (filled_cont j).measurable).ennreal_ofReal
  exact fibre_markov volume _ hQ
    (fun a=>(density_masses j f hf hP hC hb h a).1) (fun a=>(density_masses j f hf hP hC hb h a).2)
end
end ColdStartV13.V0808GainConditionalHaar.CanonicalFibre

namespace ColdStartV13.V0808GainConditionalHaar.SideObservation
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.V0808GainConditionalHaar.SideFibres ColdStartV13.RetainedWarmLikelihood
noncomputable section
variable {d : ℕ}
export ColdStartV13.V0808GainSameLawObservation (observeKernel observeKernel_apply observeKernel_markov)
theorem side {n : ℕ} (ν : Measure (State d n)) [IsProbabilityMeasure ν]
    (P : Kernel (State d n) (Space d)) [IsMarkovKernel P] (β : ℝ) :
    let R := retainedSwap ν
    letI := retainedSwap_prob ν
    let Q := sideSpareKernel P
    letI := sideSpareKernel_markov P
    (ν ⊗ₘ observeKernel P β).map V0808GainConditionalHaar.SideMap.side =
      R.fst ⊗ₘ (R.condKernel ⊗ₖ observeKernel Q β) := by
  intro R Q
  let : IsProbabilityMeasure R := retainedSwap_prob ν
  let : IsMarkovKernel Q := sideSpareKernel_markov P
  let : IsMarkovKernel (observeKernel P β) := observeKernel_markov P β
  let : IsMarkovKernel (observeKernel Q β) := observeKernel_markov Q β
  have he : sideSpareKernel (observeKernel P β)=observeKernel Q β := by
    ext a s hs
    have h := observeKernel_apply P β (Prod.swap a)
    rw [show sideSpareKernel (observeKernel P β) a = observeKernel P β (Prod.swap a) from rfl,
      h,observeKernel_apply]
    rfl
  rw [actual_factor ν (observeKernel P β),he]
end
end ColdStartV13.V0808GainConditionalHaar.SideObservation

namespace ColdStartV13.V0808GainConditionalHaar.KernelSection
open Set Filter MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory
noncomputable section
theorem compProd_section {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace E]
    (F : Kernel A B) [IsMarkovKernel F] (K : Kernel (A×B) E) [IsMarkovKernel K] (a : A) :
    (F ⊗ₖ K) a=F a ⊗ₘ K.comap (Prod.mk a) measurable_prodMk_left := by
  ext s hs
  rw [Kernel.compProd_apply hs,Measure.compProd_apply hs]
  rfl

end
end ColdStartV13.V0808GainConditionalHaar.KernelSection

namespace ColdStartV13.V0808GainConditionalHaar.PositionMarginal
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.V0808GainConditionalHaar.CanonicalFibre ColdStartV13.V0808GainSameLawFibre
open ColdStartV13.V0808GainConditionalHaar.SideFibres ColdStartV13.V0808GainPhysicalSplitHaar
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning ColdStartV13.VisitComplementDensity
open ColdStartV13.V0808GainPhysicalSplitMap ColdStartV13.V0808GainConditionalHaar.SideReference
open ColdStartV13.V0808GainPhysicalSplitMap ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical
open ColdStartV13.RelativeDeBruijn
noncomputable section
set_option maxHeartbeats 1150000
variable {d n : ℕ}
def sourceRowMass (j : Fin n) (f : State d n→ℝ) (R : State d n) : ℝ≥0∞ :=
  mass volume (fun z=>ENNReal.ofReal (f (filled j z))) R

def positionLikelihood (j : Fin n) (f : State d n→ℝ) (z : ArraySpace n d×Space d) : ℝ≥0∞ :=
  ENNReal.ofReal ((stdDensity z.1/stdDensity (0:Space d))⁻¹) * sourceRowMass j f (z.2,z.1)

theorem retained_eq {d n : ℕ} (j : Fin n) :
    retainedBase (d:=d) j=(stdGaussian (Space d)).prod (baseSide (d:=d) j) := by
  let μ := stdGaussian (ArraySpace n d)
  let U := remainder (lift (d:=d) (basis j))
  change ((stdGaussian (Space d)).prod μ).map (erase j) =
    (stdGaussian (Space d)).prod (μ.map U)
  rw [show erase (d:=d) j=Prod.map id U from funext (erase_as_rem j),
    ←Measure.map_prod_map _ _ measurable_id U.continuous.measurable,Measure.map_id]

theorem marginal {d n : ℕ} (j : Fin n) (f : State d n→ℝ) (hf : Measurable f)
    (ν : Measure (State d n)) (hν : ν=(retainedBase j).withDensity (mass volume (spareDensity j f))) :
    retainedSwap ν =
      ((baseSide j).prod (volume : Measure (Space d))).withDensity (positionLikelihood j f) := by
  let S := MeasurableEquiv.prodComm (α:=Space d) (β:=ArraySpace n d)
  let G := mass (volume : Measure (Space d)) (spareDensity j f)
  have hG : Measurable G := mass_measurable volume _ (spareDensity_measurable j f hf)
  change ν.map S=_
  rw [hν,map_density_leftInverse _ S S.symm S.measurable S.symm.measurable S.left_inv G hG,retained_eq,
    show (((stdGaussian (Space d)).prod (baseSide j)).map S)=(baseSide j).prod (stdGaussian (Space d)) from
      Measure.prod_swap,
    stdGaussian_eq_densityLaw]
  change (((baseSide j).prod ((volume : Measure (Space d)).withDensity (fun s : Space d=>ENNReal.ofReal (stdDensity s)))).withDensity
    (G ∘ S.symm))=_
  rw [prod_withDensity_right (g:=fun s : Space d=>ENNReal.ofReal (stdDensity s)) (stdDensity_contDiff.continuous.measurable.ennreal_ofReal),
    ←withDensity_mul _ (f:=fun z : ArraySpace n d×Space d=>ENNReal.ofReal (stdDensity z.2))
      (stdDensity_contDiff.continuous.measurable.ennreal_ofReal.comp measurable_snd)
      (hG.comp S.symm.measurable)]
  congr 1
  funext z
  change ENNReal.ofReal (stdDensity z.2)*G (z.2,z.1)=positionLikelihood j f z
  have hM : G (z.2,z.1)=ENNReal.ofReal ((sideScale (z.2,z.1))⁻¹)*sourceRowMass j f (z.2,z.1) := by
    unfold G mass sourceRowMass spareDensity
    simp_rw [div_eq_mul_inv,mul_comm (f (filled j _)),ENNReal.ofReal_mul (inv_nonneg.2 (sideScale_pos _).le)]
    exact lintegral_const_mul _ ((hf.comp ((filled_cont j).measurable.comp measurable_prodMk_left)).ennreal_ofReal)
  rw [hM,←mul_assoc,←ENNReal.ofReal_mul (stdDensity_pos z.2).le]
  unfold sideScale positionLikelihood
  congr 2
  field_simp [(stdDensity_pos z.1).ne',(stdDensity_pos z.2).ne',(stdDensity_pos (0:Space d)).ne']
end
end ColdStartV13.V0808GainConditionalHaar.PositionMarginal

namespace ColdStartV13.V0808GainConditionalHaar.NativeHaar
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.V0808GainConditionalHaar.SideMap ColdStartV13.V0808GainConditionalHaar.SideReference ColdStartV13.V0808GainPhysicalSplitHaar ColdStartV13.V0808GainPhysicalSplitMap
open ColdStartV13.V0808GainConditionalHaar.PositionMarginal ColdStartV13.V0808GainPhysicalSplitMap
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitComplementDensity ColdStartV13.RelativeDeBruijn
noncomputable section
set_option maxHeartbeats 1300000

def unside {d n : ℕ} (z : ArraySpace n d×(Space d×Space d)) : State d n×Space d :=
  ((z.2.1,z.1),z.2.2)

theorem unside_measurable {d n : ℕ} : Measurable (unside (d:=d) (n:=n)) := by unfold unside; fun_prop

theorem side_base {d n : ℕ} (j : Fin n) :
    let γ := stdGaussian (Space d)
    let V := (volume : Measure (Space d))
    (((retainedBase j).prod V).map side) = (baseSide j).prod (γ.prod V) := by
  intro γ V
  let τ := baseSide (d:=d) j
  let U : (ArraySpace n d×Space d)×Space d≃ᵐ ArraySpace n d×(Space d×Space d) :=
    MeasurableEquiv.prodAssoc
  let e : Space d×ArraySpace n d≃ᵐ ArraySpace n d×Space d := MeasurableEquiv.prodComm
  rw [retained_eq,show side (d:=d) (n:=n)=U ∘ Prod.map e id from rfl,
    ←Measure.map_map U.measurable (e.measurable.prodMap measurable_id),
    ←Measure.map_prod_map _ V e.measurable measurable_id,Measure.map_id]
  change ((((γ.prod τ).map Prod.swap).prod V).map U) = _
  rw [Measure.prod_swap]
  exact (measurePreserving_prodAssoc τ γ V).map_eq

/-- Splitting the retained array side from (X,spare) gives its actual
positive Haar density, up to a purely side-dependent Gaussian weight.
This normalization will cancel in the true conditional law. -/
theorem actual {d n : ℕ} (j : Fin n) (f : State d n→ℝ) (hf : Measurable f) :
    let V := (volume : Measure (Space d))
    let g := fun z : ArraySpace n d×(Space d×Space d)=>
      ENNReal.ofReal (f (rejoin j z)/(stdDensity z.1/stdDensity (0:Space d)))
    (((densityLaw (vol d n) f).map (split j)).map side) =
      ((baseSide j).prod (V.prod V)).withDensity g := by
  intro V g
  let τ := baseSide (d:=d) j
  let γ := stdGaussian (Space d)
  let μ := (retainedBase (d:=d) j).prod V
  let G := spareDensity j f
  have hG : Measurable G := spareDensity_measurable j f hf
  have hW : Measurable (fun s : Space d=>ENNReal.ofReal (stdDensity s)) :=
    stdDensity_contDiff.continuous.measurable.ennreal_ofReal
  rw [V0808GainPhysicalSplitHaar.split_density j f hf,
    map_density_leftInverse μ side unside side_measurable unside_measurable (fun _=>rfl) G hG,
    side_base]
  change (τ.prod (γ.prod V)).withDensity (G ∘ unside) = _
  rw [show γ=V.withDensity (fun s=>ENNReal.ofReal (stdDensity s)) from stdGaussian_eq_densityLaw,
    prod_withDensity_left (f:=fun s : Space d=>ENNReal.ofReal (stdDensity s)) hW,
    prod_withDensity_right (g:=fun z : Space d×Space d=>ENNReal.ofReal (stdDensity z.1)) (hW.comp measurable_fst),
    ←withDensity_mul _ (f:=fun z : ArraySpace n d×(Space d×Space d)=>ENNReal.ofReal (stdDensity z.2.1))
      ((hW.comp measurable_fst).comp measurable_snd) (hG.comp unside_measurable)]
  congr 1
  funext z
  let b := stdDensity z.1/stdDensity (0:Space d)
  have hb : 0<b := div_pos (stdDensity_pos _) (stdDensity_pos _)
  change ENNReal.ofReal (stdDensity z.2.1) *
    ENNReal.ofReal (f (rejoin j z)/(stdDensity z.2.1*b)) = ENNReal.ofReal (f (rejoin j z)/b)
  rw [←ENNReal.ofReal_mul (stdDensity_pos z.2.1).le]
  congr 1
  field_simp [(stdDensity_pos z.2.1).ne',hb.ne']
end
end ColdStartV13.V0808GainConditionalHaar.NativeHaar

namespace ColdStartV13.V0808GainConditionalHaar.SideConvolution
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.V0808GainPhysicalSplitMass ColdStartV13.V0808GainConditionalHaar.SideReferenceExact ColdStartV13.V0808GainPhysicalSplitMap
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeTraceRead
open ColdStartV13.HeatEquation
noncomputable section
set_option maxHeartbeats 1000000
variable {d n : ℕ}

def heatSide (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ) (β r : ℝ)
    (xy : Space d×Space d) :=
  ∫ s,f (filled j ((xy.1,a),s))*weight r xy.2 (β • s)

/-- An everywhere continuous version of the unnormalized finite gain
spare fibre, obtained from the canonical positive unattenuated density.
No smoothness of an arbitrary conditional kernel version is assumed. -/
theorem continuous_heatSide (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ)
    (hf : Continuous f) (hp : ∀ x,0<f x)
    {C b r : ℝ} (hC : 0<C) (hb : 0<b) (hr : 0<r)
    (hG : ∀x,f x≤C*Real.exp (-b*‖x‖^2)) (β : ℝ) :
    Continuous (heatSide j a f β r) := by
  let A := C*Real.exp (b*‖a‖^2)
  have hD : Integrable (fun s : Space d=>A*Real.exp (-(b/2)*‖s‖^2)) volume :=
    (gauss_integrable (b:=b/2) (by positivity)).const_mul A
  unfold heatSide
  refine continuous_of_dominated ?_ ?_ hD ?_
  · intro xy
    apply Continuous.aestronglyMeasurable
    exact (hf.comp ((filled_cont j).comp (continuous_const.prodMk continuous_id))).mul (by unfold weight; fun_prop)
  · intro xy
    refine ae_of_all _ fun s=>?_
    let z := filled j ((xy.1,a),s)
    have hN : ‖s‖≤‖z‖+‖a‖ := by
      have h := norm_sub_le z.2 a
      have he : z.2-a=(atom j s).2 := by change a+(atom j s).2-a=_; abel
      have hNorm : ‖(atom j s).2‖=‖s‖ := by
        nlinarith [atom_norm_sq j s,norm_nonneg (atom j s).2,norm_nonneg s]
      rw [he,hNorm] at h
      exact h.trans (add_le_add (norm_snd_le z) le_rfl)
    have hN₂ : ‖s‖^2≤2*(‖z‖^2+‖a‖^2) := by
      have hh := pow_le_pow_left₀ (norm_nonneg s) hN 2
      nlinarith [sq_nonneg (‖z‖-‖a‖)]
    have hw₀ : 0≤weight r xy.2 (β • s) := Real.exp_nonneg _
    have hw₁ : weight r xy.2 (β • s)≤1 := by
      unfold weight
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    change ‖f z * weight r xy.2 (β • s)‖≤A*Real.exp (-(b/2)*‖s‖^2)
    rw [Real.norm_of_nonneg (mul_nonneg (hp z).le hw₀)]
    refine (mul_le_of_le_one_right (hp z).le hw₁).trans ((hG z).trans ?_)
    unfold A
    rw [mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hN₂ hb.le])) hC.le
  · refine ae_of_all _ fun s=>?_
    exact (hf.comp ((filled_cont j).comp ((continuous_fst.prodMk continuous_const).prodMk continuous_const))).mul
      (by unfold weight; fun_prop)
end
end ColdStartV13.V0808GainConditionalHaar.SideConvolution

namespace ColdStartV13.V0808GainConditionalHaar.RowMass
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.V0808GainPhysicalSplitMass ColdStartV13.V0808GainConditionalHaar.SideConvolution ColdStartV13.V0808GainPhysicalSplitMap
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeTraceRead
open ColdStartV13.V0808GainConditionalHaar.SideReferenceExact ColdStartV13.HeatEquation
noncomputable section
set_option maxHeartbeats 1000000
variable {d n : ℕ}

def rowMass (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ) (x : Space d) :=
  ∫ s, f (filled j ((x,a),s))

theorem rowMass_eq (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ) (x : Space d) :
    rowMass j a f x = heatSide j a f 0 1 (x,0) := by
  unfold rowMass heatSide weight
  simp

theorem rowMass_continuous (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ)
    (hf : Continuous f) (hp : ∀z,0<f z) {C b : ℝ} (hC : 0<C) (hb : 0<b)
    (h : ∀z,f z≤C*Real.exp (-b*‖z‖^2)) : Continuous (rowMass j a f) := by
  have hc := continuous_heatSide j a f hf hp hC hb (zero_lt_one) h 0
  rw [show rowMass j a f = (fun z=>heatSide j a f 0 1 z) ∘ (fun x=>(x,0)) from
    funext (rowMass_eq j a f)]
  exact hc.comp (continuous_id.prodMk continuous_const)

theorem rowMass_pos (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ)
    (hf : Continuous f) (hp : ∀z,0<f z) {C b : ℝ} (hC : 0<C) (hb : 0<b)
    (h : ∀z,f z≤C*Real.exp (-b*‖z‖^2)) (x : Space d) : 0<rowMass j a f x := by
  exact integral_pos_of_integrable_nonneg_nonzero (x:=(0:Space d))
    (hf.comp ((filled_cont j).comp (continuous_const.prodMk continuous_id)))
    (fibre_integrable j f hf.measurable hp hC hb h (x,a))
    (fun y=>(hp _).le) (hp _).ne'

theorem rowMass_integrable (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ)
    (hf : Continuous f) (hp : ∀z,0<f z) {C b : ℝ} (hC : 0<C) (hb : 0<b)
    (h : ∀z,f z≤C*Real.exp (-b*‖z‖^2)) : Integrable (rowMass j a f) volume := by
  let Q := fun s : Space d=>Real.exp (-(b/4)*‖s‖^2)
  let T := C*Real.exp ((b/2)*‖a‖^2)*(∫ s,Q s)
  have hQI : Integrable Q volume := gauss_integrable (b:=b/4) (by positivity)
  refine ((gauss_integrable (b:=b/2) (by positivity)).const_mul T).mono'
    (rowMass_continuous j a f hf hp hC hb h).stronglyMeasurable.aestronglyMeasurable (ae_of_all _ fun x=>?_ )
  rw [Real.norm_of_nonneg (rowMass_pos j a f hf hp hC hb h x).le]
  let sC := C*Real.exp ((b/2)*‖a‖^2)*Real.exp (-(b/2)*‖x‖^2)
  have hfI := fibre_integrable j f hf.measurable hp hC hb h (x,a)
  have hB (s : Space d) : f (filled j ((x,a),s))≤sC*Q s := by
    let z := filled j ((x,a),s)
    have hx : ‖x‖≤‖z‖ := by
      have e : z.1=x := by change x+0=x; rw [add_zero]
      rw [←e]
      exact norm_fst_le z
    have hN : ‖s‖≤‖z‖+‖a‖ := by
      have hN := norm_sub_le z.2 a
      have he : z.2-a=(atom j s).2 := by change a+(atom j s).2-a=_; abel
      have hNorm : ‖(atom j s).2‖=‖s‖ := by nlinarith [atom_norm_sq j s,norm_nonneg (atom j s).2,norm_nonneg s]
      rw [he,hNorm] at hN
      exact hN.trans (add_le_add (norm_snd_le z) le_rfl)
    have hN₂ : ‖s‖^2≤2*(‖z‖^2+‖a‖^2) := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg s) hN 2,sq_nonneg (‖z‖-‖a‖)]
    refine (h z).trans ?_
    unfold sC Q
    simp only [mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      nlinarith [mul_le_mul_of_nonneg_left hN₂ hb.le,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx 2) hb.le])) hC.le
  have hM := integral_mono hfI (hQI.const_mul sC) hB
  rw [integral_const_mul] at hM
  change (∫ s,f (filled j ((x,a),s)))≤_
  refine hM.trans_eq ?_
  unfold sC T
  ring
end
end ColdStartV13.V0808GainConditionalHaar.RowMass

namespace ColdStartV13.V0808GainConditionalHaar.NativeConditional
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.V0808GainConditionalHaar.NativeHaar ColdStartV13.V0808GainConditionalHaar.SideReference
open ColdStartV13.V0808GainConditionalHaar.RowMass ColdStartV13.V0808GainPhysicalSplitMass ColdStartV13.V0808GainSameLawFibre
open ColdStartV13.V0808GainSameLawFibreScale ColdStartV13.V0808GainConditionalHaar.SideMap
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeTraceRead
open ColdStartV13.V0808GainPhysicalSplitMap
open ColdStartV13.VisitComplementDensity ColdStartV13.RelativeDeBruijn
noncomputable section
set_option maxHeartbeats 1350000
variable {d n : ℕ}

def sideHaar (d : ℕ) := (volume : Measure (Space d)).prod (volume : Measure (Space d))

def sideTotal (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ) :=
  ∫ x, rowMass j a f x

theorem fibre_pair_integrable (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ)
    (hf : Continuous f) (hP : ∀x,0<f x) {C b : ℝ} (hC : 0<C) (hb : 0<b)
    (h : ∀x,f x≤C*Real.exp (-b*‖x‖^2)) :
    Integrable (fun y=>f (rejoin j (a,y))) (sideHaar d) := by
  have hR : Continuous (fun y : Space d×Space d=>rejoin j (a,y)) :=
    (filled_cont j).comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  unfold sideHaar
  apply (integrable_prod_iff (hf.comp hR).stronglyMeasurable.aestronglyMeasurable).2
  refine ⟨ae_of_all _ fun x=>fibre_integrable j f hf.measurable hP hC hb h (x,a),?_⟩
  have e : (fun x=>∫ s,‖f (rejoin j (a,(x,s)))‖) = rowMass j a f := by
    funext x
    unfold rowMass rejoin
    simp_rw [Real.norm_of_nonneg (hP _).le]
  change Integrable (fun x=>∫ s : Space d,‖f (rejoin j (a,(x,s)))‖) volume
  rw [e]
  exact rowMass_integrable j a f hf hP hC hb h

theorem sideTotal_pos (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ)
    (hf : Continuous f) (hP : ∀x,0<f x) {C b : ℝ} (hC : 0<C) (hb : 0<b)
    (h : ∀x,f x≤C*Real.exp (-b*‖x‖^2)) : 0<sideTotal j a f :=
  integral_pos_of_integrable_nonneg_nonzero (x:=(0:Space d))
    (rowMass_continuous j a f hf hP hC hb h) (rowMass_integrable j a f hf hP hC hb h)
    (fun x=>(rowMass_pos j a f hf hP hC hb h x).le) (rowMass_pos j a f hf hP hC hb h 0).ne'

/-- Genuine conditional (X,spare) density at a.e. retained side, with
only a side-dependent constant and the true everywhere-positive smooth
native representative in the numerator. -/
theorem actual (j : Fin n) (f : State d n→ℝ)
    (hf : Continuous f) (hP : ∀x,0<f x) {C b : ℝ} (hC : 0<C) (hb : 0<b)
    (h : ∀x,f x≤C*Real.exp (-b*‖x‖^2))
    (ν : Measure (ArraySpace n d)) [IsProbabilityMeasure ν]
    (K : Kernel (ArraySpace n d) (Space d×Space d)) [IsMarkovKernel K]
    (hLaw : (((densityLaw (vol d n) f).map (split j)).map side)=ν ⊗ₘ K) :
    ∀ᵐ a ∂ν, K a=densityLaw (sideHaar d) (fun z=>f (rejoin j (a,z))/sideTotal j a f) := by
  let μ := baseSide (d:=d) j
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (VisitRankOneGaussian.remainder
      (lift (d:=d) (VisitSparePhysical.basis j))).continuous.measurable.aemeasurable).2 inferInstance
  let γ := sideHaar d
  let : SFinite γ := by unfold γ sideHaar; infer_instance
  let q := fun z : ArraySpace n d×(Space d×Space d)=>ENNReal.ofReal (f (rejoin j z))
  let c := fun a : ArraySpace n d=>ENNReal.ofReal ((stdDensity a/stdDensity (0:Space d))⁻¹)
  let g := fun z : ArraySpace n d×(Space d×Space d)=>ENNReal.ofReal
    (f (rejoin j z)/(stdDensity z.1/stdDensity (0:Space d)))
  have hq : Measurable q := (hf.measurable.comp (rejoin_measurable j)).ennreal_ofReal
  have hg : Measurable g := ((hf.measurable.comp (rejoin_measurable j)).div
    ((stdDensity_contDiff.continuous.measurable.comp measurable_fst).div_const _)).ennreal_ofReal
  have hc0 (a : ArraySpace n d) : 0<(stdDensity a/stdDensity (0:Space d))⁻¹ :=
    inv_pos.2 (div_pos (stdDensity_pos _) (stdDensity_pos _))
  have hc (a : ArraySpace n d) : c a≠0 := (ENNReal.ofReal_pos.mpr (hc0 a)).ne'
  have hc' (a : ArraySpace n d) : c a≠⊤ := ENNReal.ofReal_ne_top
  have hFac (a : ArraySpace n d) (y : Space d×Space d) : g (a,y)=c a*q (a,y) := by
    unfold g c q
    rw [←ENNReal.ofReal_mul (hc0 a).le,div_eq_mul_inv,mul_comm]
  have hMass (a : ArraySpace n d) : mass γ q a=ENNReal.ofReal (sideTotal j a f) := by
    have hfI := fibre_pair_integrable j a f hf hP hC hb h
    have he : (∫ z, f (rejoin j (a,z)) ∂γ) = sideTotal j a f := integral_prod _ hfI
    calc
      mass γ q a = ENNReal.ofReal (∫ z, f (rejoin j (a,z)) ∂γ) :=
        (ofReal_integral_eq_lintegral_ofReal hfI (ae_of_all _ fun z=>(hP _).le)).symm
      _ = _ := congrArg ENNReal.ofReal he
  have hM₀ (a : ArraySpace n d) : mass γ q a≠0 := by
    rw [hMass]
    exact (ENNReal.ofReal_pos.mpr (sideTotal_pos j a f hf hP hC hb h)).ne'
  have hMFin (a : ArraySpace n d) : mass γ q a≠⊤ := by rw [hMass]; exact ENNReal.ofReal_ne_top
  have hMG (a : ArraySpace n d) : mass γ g a=c a*mass γ q a := by
    unfold mass
    simp_rw [hFac a]
    exact lintegral_const_mul _ (hq.comp measurable_prodMk_left)
  have hD : ν ⊗ₘ K=(μ.prod γ).withDensity g :=
    hLaw.symm.trans (V0808GainConditionalHaar.NativeHaar.actual j f hf.measurable)
  have hKernel := (actual_kernel μ γ g hg
    (fun a=>by rw [hMG]; exact mul_ne_zero (hc a) (hM₀ a))
    (fun a=>by rw [hMG]; exact ENNReal.mul_ne_top (hc' a) (hMFin a)) ν K hD).2
  filter_upwards [hKernel] with a ha
  rw [ha,←fibre_apply γ g hg a,factor γ q g hq hg a (c a) (hc a) (hc' a) (hM₀ a) (hMFin a) (hFac a),
    fibre_apply γ q hq a,hMass]
  unfold densityLaw
  congr 1
  funext y
  change (ENNReal.ofReal (sideTotal j a f))⁻¹*ENNReal.ofReal (f (rejoin j (a,y))) =
    ENNReal.ofReal (f (rejoin j (a,y))/sideTotal j a f)
  rw [←ENNReal.ofReal_inv_of_pos (sideTotal_pos j a f hf hP hC hb h),
    ←ENNReal.ofReal_mul (inv_nonneg.2 (sideTotal_pos j a f hf hP hC hb h).le),div_eq_mul_inv,mul_comm]
end
end ColdStartV13.V0808GainConditionalHaar.NativeConditional

namespace ColdStartV13.V0808GainConditionalHaar.SpareSlice
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.V0808GainConditionalHaar.RowMass ColdStartV13.V0808GainConditionalHaar.CanonicalFibre
open ColdStartV13.V0808GainPhysicalSplitMass ColdStartV13.V0808GainSameLawFibre
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeTraceRead
open ColdStartV13.V0808GainPhysicalSplitMap ColdStartV13.RelativeDeBruijn
noncomputable section
set_option maxHeartbeats 850000
variable {d n : ℕ}

theorem rowMass_ENNReal (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ)
    (hf : Continuous f) (hf₀ : ∀ z,0<f z) {C b : ℝ} (hC : 0<C) (hb : 0<b)
    (h : ∀z,f z≤C*Real.exp (-b*‖z‖^2)) (x : Space d) :
    ENNReal.ofReal (rowMass j a f x)= mass volume (fun z=>ENNReal.ofReal (f (filled j z))) (x,a) := by
  unfold rowMass mass
  exact ofReal_integral_eq_lintegral_ofReal
    (fibre_integrable j f hf.measurable hf₀ hC hb h (x,a))
    (Eventually.of_forall fun y=>(hf₀ _).le)

/-- The canonical prior is given pointwise, not just as an arbitrary
regular conditional version. Its real normalization is the integral of
the exact unattenuated native density on that same spare fibre. -/
theorem density (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ)
    (hf : Continuous f) (hf₀ : ∀ z,0<f z) {C b : ℝ} (hC : 0<C) (hb : 0<b)
    (h : ∀z,f z≤C*Real.exp (-b*‖z‖^2)) (x : Space d) :
    canonicalSpare j f (x,a)=
      densityLaw volume (fun s=>f (filled j ((x,a),s))/rowMass j a f x) := by
  let q := fun z : State d n×Space d=>ENNReal.ofReal (f (filled j z))
  have hq : Measurable q := (hf.measurable.comp (filled_cont j).measurable).ennreal_ofReal
  have hM := rowMass_pos j a f hf hf₀ hC hb h x
  rw [show canonicalSpare j f = fibre volume q from rfl, fibre_apply volume q hq,
    ←rowMass_ENNReal j a f hf hf₀ hC hb h x]
  unfold densityLaw
  congr 1
  funext y
  change (ENNReal.ofReal (rowMass j a f x))⁻¹*ENNReal.ofReal (f (filled j ((x,a),y))) =
    ENNReal.ofReal (f (filled j ((x,a),y))/rowMass j a f x)
  rw [←ENNReal.ofReal_inv_of_pos hM,←ENNReal.ofReal_mul (inv_nonneg.2 hM.le),div_eq_mul_inv,mul_comm]
end
end ColdStartV13.V0808GainConditionalHaar.SpareSlice

namespace ColdStartV13.V0808GainConditionalHaar.PositionKernel
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.V0808GainConditionalHaar.PositionMarginal ColdStartV13.V0808GainConditionalHaar.RowMass
open ColdStartV13.V0808GainConditionalHaar.NativeConditional ColdStartV13.V0808GainConditionalHaar.SpareSlice
open ColdStartV13.V0808GainConditionalHaar.SideFibres ColdStartV13.V0808GainPhysicalSplitHaar
open ColdStartV13.V0808GainConditionalHaar.SideReference ColdStartV13.V0808GainSameLawFibreScale ColdStartV13.V0808GainSameLawFibre
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitComplementDensity ColdStartV13.RelativeDeBruijn
noncomputable section
set_option maxHeartbeats 1200000
variable {d n : ℕ}

theorem joint_rowMass_measurable (j : Fin n) (f : State d n→ℝ)
    (hf : Measurable f) :
    Measurable (fun z : ArraySpace n d×Space d=>rowMass j z.1 f z.2) := by
  have hJ : Measurable (fun t : (ArraySpace n d×Space d)×Space d=>f (rejoin j (t.1.1,(t.1.2,t.2)))) :=
    hf.comp ((rejoin_measurable j).comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  exact hJ.stronglyMeasurable.integral_prod_right.measurable

/-- Exact conditional X marginal at a fixed observed retained array,
using the same beta=1 mass which normalizes the source spare fibres. -/
theorem actual (ν : Measure (State d n)) [IsProbabilityMeasure ν] (j : Fin n) (f : State d n→ℝ)
    (hf : Continuous f) (hp : ∀z,0<f z)
    {C b : ℝ} (hC : 0<C) (hb : 0<b) (h : ∀z,f z≤C*Real.exp (-b*‖z‖^2))
    (hν : ν=(retainedBase j).withDensity (mass volume (spareDensity j f))) :
    let R := retainedSwap ν
    letI := retainedSwap_prob ν
    ∀ᵐ a ∂R.fst,
      R.condKernel a=densityLaw volume (fun x=>rowMass j a f x/sideTotal j a f) := by
  intro R
  let : IsProbabilityMeasure R := retainedSwap_prob ν
  let μ := baseSide (d:=d) j
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (VisitRankOneGaussian.remainder
      (lift (d:=d) (VisitSparePhysical.basis j))).continuous.measurable.aemeasurable).2 inferInstance
  let V := (volume : Measure (Space d))
  let q := fun z : ArraySpace n d×Space d=>ENNReal.ofReal (rowMass j z.1 f z.2)
  let g := positionLikelihood j f
  let c := fun a : ArraySpace n d=>ENNReal.ofReal ((stdDensity a/stdDensity (0:Space d))⁻¹)
  have hq : Measurable q := (joint_rowMass_measurable j f hf.measurable).ennreal_ofReal
  have hFac (a : ArraySpace n d) (x : Space d) : g (a,x)=c a*q (a,x) := by
    unfold g positionLikelihood sourceRowMass q c
    rw [rowMass_ENNReal j a f hf hp hC hb h x]
  have hc0 (a : ArraySpace n d) : 0<(stdDensity a/stdDensity (0:Space d))⁻¹ :=
    inv_pos.2 (div_pos (stdDensity_pos _) (stdDensity_pos _))
  have hc (a : ArraySpace n d) : c a≠0 := (ENNReal.ofReal_pos.mpr (hc0 a)).ne'
  have hc' (a : ArraySpace n d) : c a≠⊤ := ENNReal.ofReal_ne_top
  have hg : Measurable g := by
    have he : g=fun z=>c z.1*q z := funext (fun z=>hFac z.1 z.2)
    rw [he]
    have hm : Measurable c :=
      ENNReal.measurable_ofReal.comp ((stdDensity_contDiff.continuous.measurable.div_const _).inv)
    exact (hm.comp measurable_fst).mul hq
  have hM (a : ArraySpace n d) : mass V q a=ENNReal.ofReal (sideTotal j a f) := by
    unfold mass sideTotal
    exact (ofReal_integral_eq_lintegral_ofReal (rowMass_integrable j a f hf hp hC hb h)
      (ae_of_all _ fun x=>(rowMass_pos j a f hf hp hC hb h x).le)).symm
  have hm₀ (a : ArraySpace n d) : mass V q a≠0 := by
    rw [hM]
    exact (ENNReal.ofReal_pos.mpr (sideTotal_pos j a f hf hp hC hb h)).ne'
  have hmFin (a : ArraySpace n d) : mass V q a≠⊤ := by rw [hM]; exact ENNReal.ofReal_ne_top
  have hMG (a : ArraySpace n d) : mass V g a=c a*mass V q a := by
    unfold mass
    simp_rw [hFac a]
    exact lintegral_const_mul _ (hq.comp measurable_prodMk_left)
  have hLaw : R.fst ⊗ₘ R.condKernel=(μ.prod V).withDensity g :=
    (R.disintegrate R.condKernel).trans (marginal j f hf.measurable ν hν)
  have hh := (actual_kernel μ V g hg
    (fun a=>by rw [hMG]; exact mul_ne_zero (hc a) (hm₀ a))
    (fun a=>by rw [hMG]; exact ENNReal.mul_ne_top (hc' a) (hmFin a)) R.fst R.condKernel hLaw).2
  filter_upwards [hh] with a ha
  rw [ha,←fibre_apply V g hg a,factor V q g hq hg a (c a) (hc a) (hc' a) (hm₀ a) (hmFin a) (hFac a),
    fibre_apply V q hq a,hM]
  unfold densityLaw
  congr 1
  funext x
  change (ENNReal.ofReal (sideTotal j a f))⁻¹*ENNReal.ofReal (rowMass j a f x) =
    ENNReal.ofReal (rowMass j a f x/sideTotal j a f)
  rw [←ENNReal.ofReal_inv_of_pos (sideTotal_pos j a f hf hp hC hb h),
    ←ENNReal.ofReal_mul (inv_nonneg.2 (sideTotal_pos j a f hf hp hC hb h).le),div_eq_mul_inv,mul_comm]
end
end ColdStartV13.V0808GainConditionalHaar.PositionKernel

namespace ColdStartV13.V0808GainConditionalHaar.ObservedSide
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.V0808GainConditionalHaar.RowMass ColdStartV13.V0808GainConditionalHaar.SideConvolution
open ColdStartV13.V0808GainConditionalHaar.SpareSlice ColdStartV13.V0808GainConditionalHaar.CanonicalFibre
open ColdStartV13.V0808GainConditionalHaar.SideObservation ColdStartV13.V0808GainPhysicalSplitMap
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeTraceRead
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.RelativeDeBruijn
noncomputable section
set_option maxHeartbeats 1300000
variable {d n : ℕ}

theorem integral_density {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (g : E→ℝ) (hg : Measurable g) (hg₀ : ∀x,0≤g x) (w : E→ℝ) :
    (∫ x,w x ∂densityLaw μ g)=∫ x,g x*w x ∂μ := by
  change (∫ x,w x ∂μ.withDensity (fun a=>(Real.toNNReal (g a):ℝ≥0∞)))=_
  rw [integral_withDensity_eq_integral_smul hg.real_toNNReal w]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change (g x).toNNReal • w x=g x*w x
    rw [NNReal.smul_def,Real.coe_toNNReal _ (hg₀ x),smul_eq_mul]

theorem retained_as_heat (μ : Measure (Space d)) [SFinite μ] (β : ℝ) :
    retainedLaw μ β = heatLaw (scaledPrior μ β) (1-β^2) := by
  unfold retainedLaw heatLaw scaledPrior
  have hB : Measurable (fun y : Space d=>β • y) := by fun_prop
  have he := Measure.map_prod_map μ (stdGaussian (Space d)) hB (measurable_id : Measurable (id : Space d→Space d))
  rw [Measure.map_id] at he
  rw [he,Measure.map_map (by fun_prop) (hB.prodMap measurable_id)]
  rfl

theorem densityValue (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ)
    (hf : Continuous f) (hP : ∀x,0<f x) {C b : ℝ} (hC : 0<C) (hb : 0<b)
    (h : ∀x,f x≤C*Real.exp (-b*‖x‖^2)) (x : Space d) {β : ℝ} (_hβ : β^2<1)
    (y : Space d) :
    ColdStartV13.HeatEquation.density (scaledPrior (canonicalSpare j f (x,a)) β) (1-β^2) y =
      prefactor (Space d) (1-β^2)*heatSide j a f β (1-β^2) (x,y)/rowMass j a f x := by
  let P := canonicalSpare j f (x,a)
  let r := 1-β^2
  let q := fun s : Space d=>f (filled j ((x,a),s))/rowMass j a f x
  have hM : 0<rowMass j a f x := rowMass_pos j a f hf hP hC hb h x
  have hq : Continuous q := (hf.comp ((filled_cont j).comp (continuous_const.prodMk continuous_id))).div_const _
  have hq₀ (s : Space d) : 0≤q s := (div_pos (hP _) hM).le
  let : IsMarkovKernel (canonicalSpare j f) := canonicalSpare_markov j f hf.measurable hP hC hb h
  let : IsProbabilityMeasure P := inferInstance
  let S := scaledPrior P β
  have hMeas : Measurable (fun s : Space d=>β • s) := by fun_prop
  let : IsProbabilityMeasure S := (Measure.isProbabilityMeasure_map_iff hMeas.aemeasurable).2 inferInstance
  change ColdStartV13.HeatEquation.density S r y = _
  unfold ColdStartV13.HeatEquation.density normalizer S scaledPrior
  have hW : Measurable (weight r y) := by unfold weight; fun_prop
  rw [integral_map hMeas.aemeasurable hW.aestronglyMeasurable,
    show P=densityLaw volume q from V0808GainConditionalHaar.SpareSlice.density j a f hf hP hC hb h x,
    integral_density volume q hq.measurable hq₀]
  let M := rowMass j a f x
  let T := fun s : Space d=>f (filled j ((x,a),s))*weight r y (β • s)
  change prefactor (Space d) r * (∫ s, (f (filled j ((x,a),s))/M)*weight r y (β • s)) =
    prefactor (Space d) r * (∫ s, T s)/M
  have hEq : (fun s : Space d=>(f (filled j ((x,a),s))/M)*weight r y (β • s)) = fun s=>T s/M := by
    funext s
    unfold T
    ring
  rw [hEq,integral_div]
  ring

/-- Exact conditional lower density, continuous by the genuine native
Gaussian envelope. The x-dependent row normalization is explicit. -/
theorem actual_slice (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ)
    (hf : Continuous f) (hP : ∀x,0<f x) {C b : ℝ} (hC : 0<C) (hb : 0<b)
    (h : ∀x,f x≤C*Real.exp (-b*‖x‖^2)) (x : Space d) {β : ℝ} (hβ : β^2<1) :
    retainedLaw (canonicalSpare j f (x,a)) β =
      densityLaw volume (fun y=>prefactor (Space d) (1-β^2)*heatSide j a f β (1-β^2) (x,y)/
        rowMass j a f x) := by
  let P := canonicalSpare j f (x,a)
  let : IsMarkovKernel (canonicalSpare j f) := canonicalSpare_markov j f hf.measurable hP hC hb h
  let : IsProbabilityMeasure P := inferInstance
  have hM : Measurable (fun s : Space d=>β • s) := by fun_prop
  let : IsProbabilityMeasure (scaledPrior P β) := (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).2 inferInstance
  rw [retained_as_heat,heatLaw_eq_densityLaw (scaledPrior P β) (sub_pos.mpr hβ)]
  congr 1
  exact funext (densityValue j a f hf hP hC hb h x hβ)

end
end ColdStartV13.V0808GainConditionalHaar.ObservedSide

namespace ColdStartV13.V0808GainConditionalHaar.ObservedJoint
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.V0808GainConditionalHaar.RowMass ColdStartV13.V0808GainConditionalHaar.SideConvolution
open ColdStartV13.V0808GainConditionalHaar.ObservedSide ColdStartV13.V0808GainConditionalHaar.SpareSlice
open ColdStartV13.V0808GainConditionalHaar.CanonicalFibre ColdStartV13.V0808GainConditionalHaar.SideObservation
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitNativeTraceRead
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.HeatEquation ColdStartV13.RelativeDeBruijn
noncomputable section
set_option maxHeartbeats 1350000
variable {d n : ℕ}

/-- The canonical fixed-side positive density after attenuating the spare
uses the same side-only normalization as the full unit-precision fibre.
This identity is exactly for the (X,spare) side measure. -/
theorem joint (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ)
    (hf : Continuous f) (hP : ∀x,0<f x) {C b : ℝ} (hC : 0<C) (hb : 0<b)
    (h : ∀x,f x≤C*Real.exp (-b*‖x‖^2)) {M : ℝ} (hM : 0<M) {β : ℝ} (hβ : β^2<1) :
    let P := (canonicalSpare j f).comap (fun x : Space d=>(x,a))
      (measurable_id.prodMk measurable_const)
    let V := (volume : Measure (Space d))
    let m := rowMass j a f
    let r := 1-β^2
    densityLaw V (fun x=>m x/M) ⊗ₘ observeKernel P β =
      densityLaw (V.prod V) (fun z=>prefactor (Space d) r*heatSide j a f β r z/M) := by
  intro P V m r
  let : IsMarkovKernel (canonicalSpare j f) := canonicalSpare_markov j f hf.measurable hP hC hb h
  let : IsMarkovKernel P := by unfold P; infer_instance
  let U := observeKernel P β
  let : IsMarkovKernel U := observeKernel_markov P β
  let g := fun z : Space d×Space d=>prefactor (Space d) r*heatSide j a f β r z/m z.1
  have hm : Continuous m := rowMass_continuous j a f hf hP hC hb h
  have hm₀ (x : Space d) : 0<m x := rowMass_pos j a f hf hP hC hb h x
  have hg : Continuous g := (continuous_const.mul
      (continuous_heatSide j a f hf hP hC hb (sub_pos.mpr hβ) h β)).div
        (hm.comp continuous_fst) (fun z=>(hm₀ z.1).ne')
  let G := (Kernel.const (Space d) V).withDensity (fun x y=>ENNReal.ofReal (g (x,y)))
  have hg' : Measurable (Function.uncurry (fun x y=>ENNReal.ofReal (g (x,y)))) := hg.measurable.ennreal_ofReal
  have hEq : U=G := by
    ext x s hs
    rw [show U x=retainedLaw (P x) β from observeKernel_apply P β x]
    have he : P x=canonicalSpare j f (x,a) := rfl
    rw [he,actual_slice j a f hf hP hC hb h x hβ,show G x=V.withDensity (fun y=>ENNReal.ofReal (g (x,y))) by
      unfold G; rw [Kernel.withDensity_apply _ hg',Kernel.const_apply]]
    rfl
  let : IsSFiniteKernel G := hEq ▸ (inferInstance : IsSFiniteKernel U)
  change (V.withDensity (fun x=>ENNReal.ofReal (m x/M))) ⊗ₘ U=_
  rw [hEq,show G=(Kernel.const (Space d) V).withDensity (fun x y=>ENNReal.ofReal (g (x,y))) from rfl,
    Measure.withDensity_compProd_withDensity ((hm.measurable.div_const M).ennreal_ofReal) hg',
    Measure.compProd_const]
  unfold densityLaw
  congr 1
  funext z
  rw [←ENNReal.ofReal_mul (div_pos (hm₀ z.1) hM).le]
  congr 1
  unfold g
  field_simp [hM.ne',(hm₀ z.1).ne']
end
end ColdStartV13.V0808GainConditionalHaar.ObservedJoint


#assert_standard_axioms ColdStartV13.V0808GainConditionalHaar.NativeConditional.actual
#assert_standard_axioms ColdStartV13.V0808GainConditionalHaar.PositionKernel.actual
#assert_standard_axioms ColdStartV13.V0808GainConditionalHaar.ObservedJoint.joint
#print axioms ColdStartV13.V0808GainConditionalHaar.ObservedJoint.joint
