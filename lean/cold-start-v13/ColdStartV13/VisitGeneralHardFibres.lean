import ColdStartV13.VisitHardProjectedFubini
import ColdStartV13.VisitHardProjectedMeas
import ColdStartV13.VisitHardSourceGrowth
import ColdStartV13.VisitHardSignedPrice
namespace ColdStartV13.VisitGeneralHardFibres
open MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitMomentumSemigroup
open ColdStartV13.VisitMomentumClock ColdStartV13.OUGradientBudget
open scoped MeasureTheory ProbabilityTheory
noncomputable section
variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "S" => (X×X)
local notation "Ω" => X×(X×X)
local notation "Γ" => stdGaussian X


open ColdStartV13.VisitHardSignedPrice (sign_weight_le)
open ColdStartV13.VisitDerivativeBump ColdStartV13.VisitRetainedOUProjection ColdStartV13.VisitRetainedKernelLaw ColdStartV13.VisitHardFibreGrowth ColdStartV13.ExponentialSquareMoment
open Set
set_option maxHeartbeats 650000
theorem prices_to_observed_fibres
    (ν : Measure X) [IsProbabilityMeasure ν] (κhi : Kernel X X)
    [IsMarkovKernel κhi] {a : ℝ} (τ : ℝ→ℝ) (hτ : Measurable τ)
    (ρ : ℝ → X → Measure X)
    (hLo : ∀ p ∈ Set.Icc a (a+1), ∀ x, ρ p x = ((κhi x).prod Γ).map (observedPair (τ p)))
    (P : ℝ×S → ℝ) (hPm : Measurable P) (hP : ∀ q, 0 ≤ P q) :
    let ζ := (volume : Measure ℝ).restrict (Set.Icc a (a+1))
    let η := κhi.prod (Kernel.const X Γ)
    let μ := ν ⊗ₘ η
    let t := τ
    let H := fun (s : ℝ×Ω) => P (s.1,(s.2.1,observedPair (t s.1) s.2.2))
    let G := fun (s : ℝ×X) => ∫ o, P (s.1,(s.2,o)) ∂ρ s.1 s.2
    Integrable H (ζ.prod μ) → Integrable G (ζ.prod ν) ∧
      (∫ s, G s ∂ζ.prod ν) = ∫ s, H s ∂ζ.prod μ := by
  intro ζ η μ t H G hI
  let raw := fun (p : ℝ) (x : X) (z : X×X) => P (p,(x,observedPair (t p) z))
  let E := fun (s : ℝ×X) => ∫ z, raw s.1 s.2 z ∂η s.2
  let η' : Kernel (ℝ×X) (X×X) := η.comap (Prod.snd : ℝ×X → X) measurable_snd
  have hM : Measurable (fun q : (ℝ×X)×(X×X) => raw q.1.1 q.1.2 q.2) := by
    have ht : Measurable t := hτ
    apply hPm.comp
    refine (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk ?_)
    unfold observedPair OUIntegratedMark.clock
    fun_prop
  have hE : StronglyMeasurable E :=
    StronglyMeasurable.integral_kernel_prod_right (κ:=η') (f:=fun s z => raw s.1 s.2 z) hM.stronglyMeasurable
  have hE₀ (s : ℝ×X) : 0≤E s := integral_nonneg fun z => hP _
  have hIF : ∀ᵐ p ∂ζ, Integrable (fun x => E (p,x)) ν ∧
      (∫ x, E (p,x) ∂ν)=∫ q, H (p,q) ∂μ := by
    filter_upwards [hI.prod_right_ae] with p hp
    exact ⟨hp.integral_compProd,(Measure.integral_compProd hp).symm⟩
  have hER : Integrable E (ζ.prod ν) := by
    apply (integrable_prod_iff hE.aestronglyMeasurable).2
    refine ⟨hIF.mono fun _ hp => hp.1,?_⟩
    apply hI.integral_prod_left.congr
    filter_upwards [hIF] with p hp
    simp only [Real.norm_of_nonneg (hE₀ _)]
    exact hp.2.symm
  have heq : E =ᵐ[ζ.prod ν] G := by
    have hin : ∀ᵐ s : ℝ×X ∂ζ.prod ν, s.1∈Set.Icc a (a+1) :=
      (Measure.quasiMeasurePreserving_fst (μ:=ζ) (ν:=ν)).ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hin] with s hs
    have hm : Measurable (fun o => P (s.1,(s.2,o))) :=
      hPm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have ho : Measurable (observedPair (E:=X) (t s.1)) := by unfold observedPair; fun_prop
    dsimp only [E,G,η]
    rw [Kernel.prod_apply,Kernel.const_apply,hLo _ hs s.2,integral_map ho.aemeasurable hm.aestronglyMeasurable]
  refine ⟨hER.congr heq,?_⟩
  rw [←integral_congr_ae heq,integral_prod _ hER,integral_prod _ hI]
  exact integral_congr_ae (hIF.mono fun _ hp => hp.2)
theorem observed_absolute_meas (ν : Measure X) [IsProbabilityMeasure ν] (κ : Kernel X X)
    [IsMarkovKernel κ] (a : ℝ) (τ : ℝ→ℝ) (hτ : Measurable τ) (ρ : ℝ→X→Measure X)
    (hLo : ∀ p ∈ Icc a (a+1), ∀ x, ρ p x = ((κ x).prod Γ).map (observedPair (τ p)))
    (P : ℝ×S→ℝ) (hM : Measurable P) :
    let ζ := (volume : Measure ℝ).restrict (Icc a (a+1))
    AEStronglyMeasurable (fun s : ℝ×X => ∫ o, |P (s.1,(s.2,o))| ∂ρ s.1 s.2) (ζ.prod ν) := by
  intro ζ
  let t := τ
  let η := κ.prod (Kernel.const X Γ)
  let raw := fun (p : ℝ) (x : X) (z : X×X) => |P (p,(x,observedPair (t p) z))|
  let E := fun (s : ℝ×X) => ∫ z, raw s.1 s.2 z ∂η s.2
  let η' : Kernel (ℝ×X) (X×X) := η.comap (Prod.snd : ℝ×X → X) measurable_snd
  have hPm : Measurable (fun s => |P s|) := continuous_abs.measurable.comp hM
  have hm' : Measurable (fun q : (ℝ×X)×(X×X) => raw q.1.1 q.1.2 q.2) := by
    have ht : Measurable t := hτ
    apply hPm.comp
    refine (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk ?_)
    unfold observedPair OUIntegratedMark.clock
    fun_prop
  have hE : StronglyMeasurable E :=
    StronglyMeasurable.integral_kernel_prod_right (κ:=η') (f:=fun s z => raw s.1 s.2 z) hm'.stronglyMeasurable
  apply hE.aestronglyMeasurable.congr
  have hin : ∀ᵐ s : ℝ×X ∂ζ.prod ν, s.1∈Icc a (a+1) :=
    (Measure.quasiMeasurePreserving_fst (μ:=ζ) (ν:=ν)).ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hin] with s hs
  have hm : Measurable (fun o => |P (s.1,(s.2,o))|) :=
    hPm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have ho : Measurable (observedPair (E:=X) (t s.1)) := by unfold observedPair; fun_prop
  dsimp only [E,η]
  rw [Kernel.prod_apply,Kernel.const_apply,hLo _ hs s.2,integral_map ho.aemeasurable hm.aestronglyMeasurable]
theorem simultaneous_lower_moments (ν : Measure X) [IsProbabilityMeasure ν] (κ : Kernel X X)
    [IsMarkovKernel κ] (a : ℝ) (τ : ℝ→ℝ) (ρ : ℝ→X→Measure X) (h : HasMoment (ν ⊗ₘ κ))
    (hLo : ∀ p ∈ Icc a (a+1), ∀ x, ρ p x = ((κ x).prod Γ).map (observedPair (τ p))) :
    ∀ᵐ s : ℝ×X ∂((volume : Measure ℝ).restrict (Icc a (a+1))).prod ν, HasMoment (ρ s.1 s.2) := by
  let ζ := (volume : Measure ℝ).restrict (Icc a (a+1))
  have hh := observed_fibre_moments ν κ h
  have hh' := (Measure.quasiMeasurePreserving_snd (μ:=ζ) (ν:=ν)).ae hh
  have hp := (Measure.quasiMeasurePreserving_fst (μ:=ζ) (ν:=ν)).ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hh',hp] with s hx hs
  rw [hLo _ hs]
  exact hx _
theorem selected_actual_correction (ν : Measure X) [IsProbabilityMeasure ν] (κ : Kernel X X)
    [IsMarkovKernel κ] (a : ℝ) (τ : ℝ→ℝ) (hτ : Measurable τ) (χ : ℝ→ℝ) (hχ : ∀ p, χ p≤1) (ρ : ℝ→X→Measure X)
    (hLo : ∀ p∈Icc a (a+1), ∀ x, ρ p x = ((κ x).prod Γ).map (observedPair (τ p)))
    (P : ℝ×S→ℝ) (hM : Measurable P) :
    let ζ := (volume : Measure ℝ).restrict (Icc a (a+1))
    let π₀ := ζ.prod ν
    let low := fun p => retainedLower (ν ⊗ₘ κ) (τ p)
    let E := fun p => ∫ z, P (p,z) ∂low p
    let B := fun s : ℝ×X => ∫ o, |P (s.1,(s.2,o))| ∂ρ s.1 s.2
    (∀ᵐ p ∂ζ, ∀ᵐ x ∂ν, Integrable (fun o => P (p,(x,o))) (ρ p x)) →
    Integrable B π₀ →
    Integrable E (bumpLaw a χ) ∧ |∫ p, E p ∂bumpLaw a χ| ≤ ∫ s, B s ∂π₀ := by
  intro ζ π₀ low E B hI hB
  let b := fun p => ∫ x, B (p,x) ∂ν
  have hb : Integrable b ζ := hB.integral_prod_left
  have hnn (p : ℝ) : 0≤b p := integral_nonneg fun x => integral_nonneg fun o => abs_nonneg _
  have hM' : Measurable (fun s : ℝ×(S×X) => P (s.1,retainedRead (τ s.1) s.2)) := by
    have ht : Measurable τ := hτ
    apply hM.comp
    unfold retainedRead observedPair OUIntegratedMark.clock
    fun_prop
  have hEM : AEStronglyMeasurable E ζ := by
    have he (p : ℝ) : E p = ∫ z : S×X, P (p,retainedRead (τ p) z)
      ∂(ν ⊗ₘ κ).prod Γ :=
      integral_map (retainedRead_fixed_measurable _).aemeasurable
        ((hM.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable)
    simp_rw [show E = _ from funext he]
    exact hM'.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have he : ∀ᵐ p ∂ζ, |E p| ≤ b p := by
    filter_upwards [hI,hB.prod_right_ae,ae_restrict_mem measurableSet_Icc] with p hI hBI hp
    let K := lowerMomentumKernel κ (τ p)
    have hK (x : X) : K x = ρ p x := (lowerMomentumKernel_apply κ _ x).trans (hLo p hp x).symm
    let : IsMarkovKernel K := by
      unfold K lowerMomentumKernel
      apply Kernel.IsMarkovKernel.map
      unfold observedPair
      fun_prop
    have hP : Measurable (fun z : S => P (p,z)) := hM.comp (measurable_const.prodMk measurable_id)
    have hf : Integrable (fun z : S => P (p,z)) (ν ⊗ₘ K) := by
      apply (Measure.integrable_compProd_iff hP.aestronglyMeasurable).2
      simp_rw [hK, Real.norm_eq_abs]
      exact ⟨hI,hBI⟩
    change |∫ z, P (p,z) ∂retainedLower (ν ⊗ₘ κ) _| ≤ _
    rw [retained_lower_measure_disintegration]
    apply abs_integral_le_integral_abs.trans
    rw [Measure.integral_compProd hf.abs]
    simp_rw [hK]
    exact le_rfl
  have hζI : Integrable E ζ := hb.mono' hEM he
  have hle := sign_weight_le a χ hχ
  refine ⟨hζI.mono_measure hle,?_⟩
  calc
    _ ≤ ∫ p, |E p| ∂bumpLaw a χ := abs_integral_le_integral_abs
    _ ≤ ∫ p, |E p| ∂ζ := integral_mono_measure hle (ae_of_all _ (fun p => abs_nonneg _)) hζI.abs
    _ ≤ ∫ p, b p ∂ζ := integral_mono_ae hζI.abs hb he
    _ = _ := (integral_prod _ hB).symm
end
end ColdStartV13.VisitGeneralHardFibres
#print axioms ColdStartV13.VisitGeneralHardFibres.selected_actual_correction
