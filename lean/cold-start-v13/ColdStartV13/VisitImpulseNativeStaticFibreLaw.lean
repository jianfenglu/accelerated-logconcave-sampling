import ColdStartV13.VisitImpulseNativePhaseSource

namespace ColdStartV13.VisitImpulseNativeStaticFibreLaw
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning
open scoped ProbabilityTheory ENNReal
noncomputable section

variable {d : ℕ} {G A : Type*} [MeasurableSpace G] [MeasurableSpace A]
local notation "X" => Space d

def raw (B : X×G→A) (z : (X×X)×G) : X×A :=
  (z.1.1,B (z.1.2,z.2))

def fibre (K : Kernel X X) (τ : Measure G) (B : X×G→A) : Kernel X A :=
  (K ×ₖ Kernel.const X τ).map B

/-- Disintegrate the actual finite-precision source in the old physical
position only.  B is instantiated by the literal padded attenuation
with the original tagged Gaussian realization and its one spare;
no coordinate or auxiliary tag is resampled by disintegration. -/
theorem actual (P : Measure (X×X)) [IsProbabilityMeasure P]
    (τ : Measure G) [IsProbabilityMeasure τ] (B : X×G→A) (hB : Measurable B) :
    (P.prod τ).map (raw B) = P.fst ⊗ₘ fibre P.condKernel τ B := by
  have hraw : Measurable (raw B) :=
    (measurable_fst.comp measurable_fst).prodMk
      (hB.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  let K := fibre P.condKernel τ B
  let : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ hB
  change (P.prod τ).map (raw B) = P.fst ⊗ₘ K
  ext S hS
  rw [←lintegral_indicator_one hS,←lintegral_indicator_one hS]
  let g : X×A→ℝ≥0∞ := S.indicator 1
  have hg : Measurable g := measurable_const.indicator hS
  change (∫⁻ z,g z ∂(P.prod τ).map (raw B)) = ∫⁻ z,g z ∂P.fst ⊗ₘ K
  rw [lintegral_map hg hraw,Measure.lintegral_compProd hg]
  let pay : (X×X)×G→ℝ≥0∞ := g ∘ raw B
  let F : X×X→ℝ≥0∞ := fun z=>∫⁻ y,pay (z,y) ∂τ
  have hpay : Measurable pay := hg.comp hraw
  have hF : Measurable F := hpay.lintegral_prod_right'
  have hTonelli : (∫⁻ z,pay z ∂P.prod τ)=∫⁻ z,F z ∂P :=
    lintegral_prod pay hpay.aemeasurable
  change (∫⁻ z,pay z ∂P.prod τ) = ∫⁻ x,∫⁻ a,g (x,a) ∂K x ∂P.fst
  rw [hTonelli]
  have hd := Measure.lintegral_compProd (μ:=P.fst) (κ:=P.condKernel) hF
  rw [P.disintegrate P.condKernel] at hd
  rw [hd]
  apply lintegral_congr
  intro x
  have hgx : Measurable (fun a=>g (x,a)) :=
    hg.comp (measurable_const.prodMk measurable_id)
  dsimp only [K,fibre]
  rw [Kernel.map_apply _ hB,Kernel.prod_apply,Kernel.const_apply,lintegral_map hgx hB]
  have H : Measurable (fun z : X×G=>g (x,B z)) := hgx.comp hB
  exact (lintegral_prod _ H.aemeasurable).symm

end
end ColdStartV13.VisitImpulseNativeStaticFibreLaw
#print axioms ColdStartV13.VisitImpulseNativeStaticFibreLaw.actual
