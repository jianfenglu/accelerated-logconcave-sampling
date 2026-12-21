import ColdStartV13.KineticLengthHistoryLaw
import ColdStartV13.InfiniteTapeReplay

/-! Unconditional Markov recurrence for the exact retained-history
comparison law used in the kinetic terminal KL argument. -/
namespace ColdStartV13.VisitIdealDriverStep
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.PhysicalLengthReplay ColdStartV13.InfiniteTapeReplay
open ColdStartV13.RandomLengthDisintegration ColdStartV13.KineticLengthHistoryLaw
open ColdStartV13.FixedHistoryKernel
open scoped ENNReal ProbabilityTheory
noncomputable section

variable {p d : ℕ} {q L : ℝ}

def fixedStep (F : Frame p q L (Space d)) (n : ℕ) (θ s : ℝ) :
    Kernel (Phase d) (Phase d) :=
  (Kernel.id ×ₖ Kernel.const (Phase d) (innovationLaw p n d)).map
    (fun z => physicalAtLength F n θ (s,z))

def stepMap (F : Frame p q L (Space d)) (n : ℕ) (θ : ℝ)
    (z : (Phase d)×(ℝ×Innovation p n d)) : Phase d :=
  physicalAtLength F n θ (z.2.1,z.1,z.2.2)

theorem stepMap_measurable (F : Frame p q L (Space d)) (n : ℕ) (θ : ℝ) :
    Measurable (stepMap F n θ) :=
  (physicalAtLength_continuous F n θ).measurable.comp (by fun_prop)

def idealStep (F : Frame p q L (Space d)) (n : ℕ) (θ : ℝ) :
    Kernel (Phase d) (Phase d) :=
  (Kernel.id ×ₖ Kernel.const (Phase d) (lengthScalarLaw.prod (innovationLaw p n d))).map (stepMap F n θ)

instance idealStep_markov (F : Frame p q L (Space d)) (n : ℕ) (θ : ℝ) :
    IsMarkovKernel (idealStep F n θ) :=
  Kernel.IsMarkovKernel.map _ (stepMap_measurable F n θ)

theorem idealStep_apply (F : Frame p q L (Space d)) (n : ℕ) (θ : ℝ) (z : Phase d) :
    idealStep F n θ z = (lengthScalarLaw.prod (innovationLaw p n d)).map
      (fun ω => stepMap F n θ (z,ω)) := by
  rw [idealStep,Kernel.map_apply _ (stepMap_measurable F n θ),Kernel.prod_apply,Kernel.id_apply,
    Kernel.const_apply,Measure.dirac_prod,Measure.map_map (stepMap_measurable F n θ) measurable_prodMk_left]
  rfl

theorem fixedStep_mix (F : Frame p q L (Space d)) (n : ℕ) (θ s : ℝ)
    (μ : Measure (Phase d)) [SFinite μ] :
    fixedStep F n θ s ∘ₘ μ = (μ.prod (innovationLaw p n d)).map
      (fun z => physicalAtLength F n θ (s,z)) := by
  have hm : Measurable (fun z : Phase d×Innovation p n d => physicalAtLength F n θ (s,z)) :=
    (physicalAtLength_continuous F n θ).measurable.comp (measurable_const.prodMk measurable_id)
  rw [fixedStep,← Measure.map_comp _ _ hm,← Measure.compProd_eq_comp_prod,Measure.compProd_const]

theorem past_init (F : Frame p q L (Space d)) (n : ℕ) (θ : ℝ) (h : Fin 0→ℝ) :
    pastKernel F n θ 0 h = seedLaw d := by
  unfold pastKernel
  rw [frozenKernel_apply]
  change (noiseTape p n d).map Prod.fst=_
  rw [noiseTape,Measure.map_fst_prod,measure_univ,one_smul]

theorem past_snoc (F : Frame p q L (Space d)) (n : ℕ) (θ : ℝ) (j : ℕ)
    (h : Fin j→ℝ) (s : ℝ) :
    pastKernel F n θ (j+1) (appendScalar j (h,s)) =
      fixedStep F n θ s ∘ₘ pastKernel F n θ j h := by
  let c := completePast (j+1) (appendScalar j (h,s))
  have hc : c j=s := by
    unfold c completePast
    rw [dite_eq_left (Nat.lt_succ_self j)]
    change Fin.snoc (α:=fun _ : Fin (j+1) => ℝ) h s (Fin.last j)=s
    exact Fin.snoc_last (α:=fun _ : Fin (j+1) => ℝ) s h
  have hPrev : ∀ i<j, c i=completePast j h i := by
    intro i hi
    simp only [c,completePast,dite_eq_left (show i<j+1 by omega),dite_eq_left hi,appendScalar]
    exact Fin.snoc_castSucc (α:=fun _ : Fin (j+1) => ℝ) s h ⟨i,hi⟩
  have hP : replayLaw (fun _=>innovationLaw p n d) (seedLaw d) (transition F n θ) c j =
      pastKernel F n θ j h := by
    unfold pastKernel
    rw [frozenKernel_apply]
    change (noiseTape p n d).map (fun ω => phaseReplay F n θ j (c,ω)) =
      (noiseTape p n d).map (fun ω => phaseReplay F n θ j (completePast j h,ω))
    exact congrArg ((noiseTape p n d).map) (funext fun ω =>
      phaseReplay_congr_history F n θ j ω hPrev)
  have hReplay := replayLaw_succ (fun _=>innovationLaw p n d) (seedLaw d) (transition F n θ)
    (transition_measurable F n θ) c j 0
  have hLeft : pastKernel F n θ (j+1) (appendScalar j (h,s)) =
      replayLaw (fun _=>innovationLaw p n d) (seedLaw d) (transition F n θ) c (j+1) := by
    unfold pastKernel
    rw [frozenKernel_apply]
    rfl
  rw [hLeft,hReplay,hP,fixedStep_mix]
  change (Measure.map (fun z => physicalAtLength F n θ (c j,z)) _)=_
  rw [hc]

theorem idealMixedPhase_zero (F : Frame p q L (Space d)) (n : ℕ) (θ : ℝ) :
    pastKernel F n θ 0 ∘ₘ pastLaw 0=seedLaw d := by
  apply Measure.ext
  intro t ht
  rw [Measure.bind_apply ht (pastKernel F n θ 0).aemeasurable]
  simp_rw [past_init,lintegral_const,measure_univ,mul_one]

theorem idealMixedPhase_succ (F : Frame p q L (Space d)) (n : ℕ) (θ : ℝ) (j : ℕ) :
    pastKernel F n θ (j+1) ∘ₘ pastLaw (j+1)=
      idealStep F n θ ∘ₘ (pastKernel F n θ j ∘ₘ pastLaw j) := by
  apply Measure.ext
  intro b hb
  let f := fun z : ((Fin j→ℝ)×ℝ)×(Phase d×Innovation p n d) =>
    b.indicator (fun _ => (1:ℝ≥0∞)) (physicalAtLength F n θ (z.1.2,z.2))
  have hf : Measurable f := (measurable_const.indicator hb).comp
    ((physicalAtLength_continuous F n θ).measurable.comp (by fun_prop))
  have happ := appendScalar_measurePreserving j
  rw [Measure.bind_apply hb (pastKernel F n θ (j+1)).aemeasurable,← happ.map_eq,
    lintegral_map ((pastKernel F n θ (j+1)).measurable_coe hb) happ.measurable,
    lintegral_prod (fun a => pastKernel F n θ (j+1) (appendScalar j a) b)
      (((pastKernel F n θ (j+1)).measurable_coe hb).comp happ.measurable).aemeasurable,
    Measure.bind_apply hb (idealStep F n θ).aemeasurable,Measure.lintegral_bind
      (pastKernel F n θ j).aemeasurable ((idealStep F n θ).measurable_coe hb).aemeasurable]
  apply lintegral_congr
  intro h
  simp_rw [past_snoc,fixedStep_mix,idealStep_apply]
  have hF : Measurable (fun z : ℝ×(Phase d×Innovation p n d) => f ((h,z.1),z.2)) :=
    hf.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  let c := pastKernel F n θ j h
  let jLaw := innovationLaw p n d
  calc
    _ = ∫⁻ s, ∫⁻ z, ∫⁻ u, f ((h,s),z,u) ∂jLaw ∂c ∂lengthScalarLaw := by
      apply lintegral_congr
      intro s
      have hM : Measurable (fun z : Phase d×Innovation p n d =>
          physicalAtLength F n θ (s,z)) :=
        (physicalAtLength_continuous F n θ).measurable.comp (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply hM hb,← lintegral_indicator_one (hM hb)]
      have hEq : ((fun z : Phase d×Innovation p n d => physicalAtLength F n θ (s,z)) ⁻¹' b).indicator
          (1 : Phase d×Innovation p n d→ℝ≥0∞) = fun z => f ((h,s),z) := by
        funext z
        change ((fun o => physicalAtLength F n θ (s,o)) ⁻¹' b).indicator
            (1 : Phase d×Innovation p n d→ℝ≥0∞) z =
          b.indicator (fun _ => (1:ℝ≥0∞)) (physicalAtLength F n θ (s,z))
        by_cases hz : physicalAtLength F n θ (s,z) ∈ b
        · rw [Set.indicator_of_mem (show z ∈ (fun o : Phase d×Innovation p n d => physicalAtLength F n θ (s,o)) ⁻¹' b from hz),Set.indicator_of_mem hz]
          rfl
        · rw [Set.indicator_of_notMem (show z ∉ (fun o : Phase d×Innovation p n d => physicalAtLength F n θ (s,o)) ⁻¹' b from hz),Set.indicator_of_notMem hz]
      rw [hEq]
      exact lintegral_prod (fun z => f ((h,s),z))
        (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable
    _ = ∫⁻ z, ∫⁻ s, ∫⁻ u, f ((h,s),z,u) ∂jLaw ∂lengthScalarLaw ∂c := by
      apply lintegral_lintegral_swap
      exact ((hF.comp (by
        fun_prop : Measurable (fun z : (ℝ×Phase d)×Innovation p n d =>
          (z.1.1,z.1.2,z.2))))).lintegral_prod_right'.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro z
      have hM : Measurable (fun ω : ℝ×Innovation p n d => stepMap F n θ (z,ω)) :=
        (stepMap_measurable F n θ).comp (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply hM hb,← lintegral_indicator_one (hM hb)]
      have hEq : ((fun ω : ℝ×Innovation p n d => stepMap F n θ (z,ω)) ⁻¹' b).indicator
          (1 : ℝ×Innovation p n d→ℝ≥0∞) = fun ω => f ((h,ω.1),z,ω.2) := by
        funext ω
        change ((fun o => stepMap F n θ (z,o)) ⁻¹' b).indicator (1 : ℝ×Innovation p n d→ℝ≥0∞) ω =
          b.indicator (fun _ => (1:ℝ≥0∞)) (stepMap F n θ (z,ω))
        by_cases hω : stepMap F n θ (z,ω) ∈ b
        · rw [Set.indicator_of_mem (show ω ∈ (fun o : ℝ×Innovation p n d => stepMap F n θ (z,o)) ⁻¹' b from hω),Set.indicator_of_mem hω]
          rfl
        · rw [Set.indicator_of_notMem (show ω ∉ (fun o : ℝ×Innovation p n d => stepMap F n θ (z,o)) ⁻¹' b from hω),Set.indicator_of_notMem hω]
      rw [hEq]
      exact (lintegral_prod (fun ω => f ((h,ω.1),z,ω.2)) (hF.comp (by
        fun_prop : Measurable (fun ω : ℝ×Innovation p n d => (ω.1,z,ω.2)))).aemeasurable).symm

end
end ColdStartV13.VisitIdealDriverStep

#print axioms ColdStartV13.VisitIdealDriverStep.idealMixedPhase_succ
#print axioms ColdStartV13.VisitIdealDriverStep.idealMixedPhase_zero
