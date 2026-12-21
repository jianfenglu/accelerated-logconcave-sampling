import ColdStartV13.V0808MixedHeldNativeOUTriple

/-! Convert the actual high/spare OU triple to Haar density. Both
coordinate orders retain the original unchanged side and both true
spares. The lower-first order is the input to Bayes normalization. -/
namespace ColdStartV13.V0808MixedHeldNativeOUHaarJoint
open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory
open ColdStartV13.V0808MixedHeldNativeOUTransition (trans trans_measurable_at)
open ColdStartV13.V0808MixedHeldNativeOUTriple (channel channel_apply triple)
noncomputable section
variable {d : ℕ} {A : Type*} [MeasurableSpace A]
local notation "X" => VisitArrayConditioning.Space d
local notation "V" => (volume : Measure X)

def factor (s : ℝ) (z : (A×X)×X) : ℝ≥0∞ := trans s z.1.2 z.2

theorem factor_measurable (s : ℝ) : Measurable (factor (A:=A) (d:=d) s) := by
  let b : (A×X)×X→X×X := fun z=>(z.1.2,z.2)
  have h : Measurable b := measurable_fst.snd.prodMk measurable_snd
  have hT : Measurable (fun z : X×X=>trans s z.1 z.2) := trans_measurable_at s
  change Measurable ((fun z : X×X=>trans s z.1 z.2) ∘ b)
  exact hT.comp h

theorem channel_density {s : ℝ} (hs : 0<s) :
    (channel s : Kernel (A×X) X) =
      (Kernel.const (A×X) V).withDensity (fun q y=>factor s (q,y)) := by
  apply Kernel.ext
  intro q
  have hF : Measurable (Function.uncurry (fun (q : A×X) (y : X)=>factor s (q,y))) := by
    change Measurable (factor (A:=A) (d:=d) s)
    exact factor_measurable s
  (rw [channel_apply hs,Kernel.withDensity_apply _ hF,Kernel.const_apply]; rfl)

abbrev hiBase (ν : Measure A) : Measure (A×X) := ν.prod V

abbrev tapeBase (ν : Measure A) : Measure ((A×X)×X) := (hiBase (d:=d) ν).prod V

def densityHi (s : ℝ) (f : A×X→ℝ≥0∞) (z : (A×X)×X) := f z.1*factor s z

theorem densityHi_measurable (s : ℝ) (f : A×X→ℝ≥0∞) (hf : Measurable f) :
    Measurable (densityHi s f) := (hf.comp measurable_fst).mul (factor_measurable s)

theorem forward (ν : Measure A) [SFinite ν] {s : ℝ} (hs : 0<s)
    (f : A×X→ℝ≥0∞) (hf : Measurable f) :
    let hi := (hiBase ν).withDensity f
    ((hi.prod (stdGaussian X)).map (triple s))=(tapeBase ν).withDensity (densityHi s f) := by
  intro hi
  let : SFinite hi := by dsimp [hi,hiBase];infer_instance
  rw [V0808MixedHeldNativeOUTriple.actual hi s]
  let K := (Kernel.const (A×X) V).withDensity (fun q y=>factor s (q,y))
  have hK : (channel s : Kernel (A×X) X)=K := channel_density hs
  let : IsMarkovKernel K := hK ▸ (inferInstance : IsMarkovKernel ((channel s : Kernel (A×X) X)))
  rw [hK]
  change ((hiBase ν).withDensity f) ⊗ₘ
    (Kernel.const (A×X) V).withDensity (fun q y=>factor s (q,y))=_
  have hF : Measurable (Function.uncurry (fun (q : A×X) (y : X)=>factor s (q,y))) :=
    factor_measurable s
  (rw [Measure.withDensity_compProd_withDensity hf hF,Measure.compProd_const]; rfl)

def swapSpares : ((A×X)×X) ≃ᵐ ((A×X)×X) where
  toFun z := ((z.1.1,z.2),z.1.2)
  invFun z := ((z.1.1,z.2),z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  measurable_invFun := (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd

theorem swapBase (ν : Measure A) [SFinite ν] :
    MeasurePreserving (swapSpares (A:=A) (d:=d)) (tapeBase ν) (tapeBase ν) := by
  have hS : MeasurePreserving (Prod.swap : X×X→X×X) ((V).prod V) ((V).prod V) :=
    Measure.measurePreserving_swap
  have hN : MeasurePreserving (id : A→A) ν ν := ⟨measurable_id,Measure.map_id⟩
  have h0 := measurePreserving_prodAssoc ν V V
  exact h0.symm.comp ((hN.prod hS).comp h0)

theorem map_density {T Y : Type*} [MeasurableSpace T] [MeasurableSpace Y]
    (μ : Measure T) (e : T≃ᵐY) (g : T→ℝ≥0∞) (hg : Measurable g) :
    (μ.withDensity g).map e=(μ.map e).withDensity (g ∘ e.symm) := by
  apply Measure.ext_of_lintegral
  intro W hW
  have hW' : Measurable (fun q : T=>W (e q)) := hW.comp e.measurable
  have hg' : Measurable (g ∘ e.symm) := hg.comp e.symm.measurable
  have hWG : Measurable (fun q : Y=>g (e.symm q)*W q) := hg'.mul hW
  rw [lintegral_map hW e.measurable,
    lintegral_withDensity_eq_lintegral_mul _ hg hW',
    lintegral_withDensity_eq_lintegral_mul _ hg' hW]
  change (∫⁻ q : T,g q*W (e q) ∂μ)=
    ∫⁻ q : Y,g (e.symm q)*W q ∂μ.map e
  rw [lintegral_map hWG e.measurable]
  exact lintegral_congr fun q=>by simp only [e.symm_apply_apply]

def densityLo (s : ℝ) (f : A×X→ℝ≥0∞) (z : (A×X)×X) : ℝ≥0∞ :=
  f (z.1.1,z.2)*trans s z.2 z.1.2

theorem densityLo_measurable (s : ℝ) (f : A×X→ℝ≥0∞) (hf : Measurable f) :
    Measurable (densityLo s f) :=
  (densityHi_measurable s f hf).comp swapSpares.symm.measurable

theorem actual (ν : Measure A) [SFinite ν] {s : ℝ} (hs : 0<s)
    (f : A×X→ℝ≥0∞) (hf : Measurable f) :
    let hi := (hiBase ν).withDensity f
    let τ := (hi.prod (stdGaussian X)).map (triple s)
    τ.map swapSpares=(tapeBase ν).withDensity (densityLo s f) := by
  intro hi τ
  have hτ : τ=(tapeBase ν).withDensity (densityHi s f) := forward ν hs f hf
  (rw [hτ,map_density (tapeBase ν) swapSpares (densityHi s f) (densityHi_measurable s f hf),
    (swapBase (d:=d) ν).map_eq]; rfl)

end
end ColdStartV13.V0808MixedHeldNativeOUHaarJoint
#assert_standard_axioms ColdStartV13.V0808MixedHeldNativeOUHaarJoint.forward
#print axioms ColdStartV13.V0808MixedHeldNativeOUHaarJoint.forward
#assert_standard_axioms ColdStartV13.V0808MixedHeldNativeOUHaarJoint.actual
#print axioms ColdStartV13.V0808MixedHeldNativeOUHaarJoint.actual
