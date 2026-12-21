import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitNativeTraceRead
import ColdStartV13.VisitComplementDensity
import ColdStartV13.RetainedWarmLikelihood
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.Kernel.Disintegration.Unique

set_option maxHeartbeats 1500000

namespace ColdStartV13.V0808InitialHeldSideAE
open Filter MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.VisitSparePhysical (basis)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "M" => (X×A)

def spare (j : Fin n) (Y : M) := readBlock j Y.2

def eraseArray (j : Fin n) (Y : M) := Y.2-lift (basis j) (spare j Y)

def split (j : Fin n) (Y : M) : M×X :=
  ((Y.1,eraseArray j Y),spare j Y)

def side (j : Fin n) (Y : M) : A×(X×X) :=
  (eraseArray j Y,(Y.1,spare j Y))

theorem actual (j : Fin n) (Γ ν : Measure (M)) [IsProbabilityMeasure ν]
    (H : Kernel (M) X) [IsMarkovKernel H] (J : A→Prop)
    (hΓ : Γ.map (split j)=ν ⊗ₘ H)
    (hSide : ∀ᵐ a ∂ν.map Prod.snd,J a) :
    ∀ᵐ Y ∂Γ,J (side j Y).1 := by
  have mZ : Measurable (spare (d:=d) j) := (readBlock j).continuous.measurable.comp measurable_snd
  have mA : Measurable (eraseArray (d:=d) j) :=
    measurable_snd.sub ((lift (d:=d) (basis j)).continuous.measurable.comp mZ)
  have mSplit : Measurable (split (d:=d) j) := (measurable_fst.prodMk mA).prodMk mZ
  have hmarg : Γ.map (eraseArray j)=ν.map Prod.snd := by
    calc
      _ = (Γ.map (split j)).map (fun q : M×X=>q.1.2) :=
        (Measure.map_map measurable_fst.snd mSplit).symm
      _ = ((ν ⊗ₘ H).fst).map Prod.snd := by
        rw [hΓ,Measure.fst,Measure.map_map measurable_snd measurable_fst]
        rfl
      _ = _ := by rw [Measure.fst_compProd]
  rw [←hmarg] at hSide
  exact ae_of_ae_map mA.aemeasurable hSide

end
end ColdStartV13.V0808InitialHeldSideAE

namespace ColdStartV13.V0808InitialHeldSideHaar
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped ENNReal RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift lift_isometry)
open ColdStartV13.VisitSparePhysical (basis basis_unit basis_adjoint)
open ColdStartV13.ComparisonPhysicalDraws (readBlock readBlock_apply)
open ColdStartV13.VisitRankOneGaussian (remainder read_remainder_zero projection_indep_remainder projection_stdGaussian)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos stdDensity_contDiff stdGaussian_eq_densityLaw densityLaw_prod_stdGaussian)
open ColdStartV13.RelativeDeBruijn (densityLaw)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "M" => (X×A)
local notation "V" => (A×(X×X))

def rootLift (j : Fin n) : X→L[ℝ]A := lift (basis j)

def face (j : Fin n) (y : M) : V :=
  let L := rootLift j
  (remainder L y.2,(y.1,L.adjoint y.2))

def restore (j : Fin n) (u : V) : M :=
  (u.2.1,u.1+rootLift j u.2.2)

def base (j : Fin n) : Measure A := (stdGaussian A).map (remainder (rootLift j))

theorem literal_face (j : Fin n) (y : M) :
    face j y=(y.2-(rootLift j) (readBlock j y.2),(y.1,readBlock j y.2)) := by
  have hr : (rootLift j).adjoint y.2=readBlock j y.2 := by
    ext k
    change (lift (basis j)).adjoint y.2 k=(readBlock j y.2) k
    rw [basis_adjoint,readBlock_apply]
  change (y.2-rootLift j ((rootLift j).adjoint y.2),(y.1,(rootLift j).adjoint y.2))=_
  rw [hr]

theorem face_meas (j : Fin n) : Measurable (face (d:=d) j) :=
  ((remainder (rootLift j)).continuous.measurable.comp measurable_snd).prodMk
    (measurable_fst.prodMk ((rootLift j).adjoint.continuous.measurable.comp measurable_snd))

theorem restore_meas (j : Fin n) : Measurable (restore (d:=d) j) :=
  measurable_snd.fst.prodMk (measurable_fst.add ((rootLift j).continuous.measurable.comp measurable_snd.snd))

theorem leftInv (j : Fin n) : Function.LeftInverse (restore (d:=d) j) (face j) := by
  intro y
  exact Prod.ext rfl (sub_add_cancel y.2 (rootLift j ((rootLift j).adjoint y.2)))

theorem base_prob (j : Fin n) : IsProbabilityMeasure (base (d:=d) j) :=
  (Measure.isProbabilityMeasure_map_iff
    (remainder (rootLift j)).continuous.measurable.aemeasurable).2 inferInstance

private theorem lift_iso (j : Fin n) :
    (rootLift (d:=d) j).adjoint.comp (rootLift j)=ContinuousLinearMap.id ℝ X :=
  lift_isometry _ (basis_unit j)

theorem gaussian (j : Fin n) :
    let γ := stdGaussian X
    (γ.prod (stdGaussian A)).map (face j)=(base j).prod (γ.prod γ) := by
  intro γ
  let : IsProbabilityMeasure (base (d:=d) j) := base_prob j
  let L := rootLift (d:=d) j
  let μ := stdGaussian A
  let K := fun y : A=>(remainder L y,L.adjoint y)
  let U : (X×A)×X≃ᵐ X×(A×X) := MeasurableEquiv.prodAssoc
  let B : (A×X)×X≃ᵐ A×(X×X) := MeasurableEquiv.prodAssoc
  let S : X×A≃ᵐ A×X := MeasurableEquiv.prodComm
  have hK : Measurable K := (remainder L).continuous.measurable.prodMk L.adjoint.continuous.measurable
  have hν : μ.map K=(base j).prod γ := by
    have hi := (projection_indep_remainder L (lift_iso j)).symm
    have h := (indepFun_iff_map_prod_eq_prod_map_map
      (remainder L).continuous.aemeasurable L.adjoint.continuous.aemeasurable).1 hi
    rw [projection_stdGaussian L (lift_iso j)] at h
    exact h
  let e₀ : X×A → A×X := S
  let Smap : (X×A)×X→(A×X)×X := Prod.map e₀ id
  let V₁ : (X×A)×X→V := B ∘ Smap
  let V₂ : X×(A×X)→V := V₁ ∘ U.symm
  let Ymap : M→X×(A×X) := Prod.map id K
  have mSmap : Measurable Smap := S.measurable.prodMap measurable_id
  have m₁ : Measurable V₁ := B.measurable.comp mSmap
  have m₂ : Measurable V₂ := m₁.comp U.symm.measurable
  have mY : Measurable Ymap := measurable_id.prodMap hK
  have hY : (γ.prod μ).map Ymap=γ.prod ((base j).prod γ) := by
    have h := Measure.map_prod_map γ μ (measurable_id : Measurable (id : X→X)) hK
    rw [Measure.map_id,hν] at h
    exact h.symm
  have hS : ((γ.prod (base j)).prod γ).map Smap=((γ.prod (base j)).map e₀).prod γ := by
    have h := Measure.map_prod_map (γ.prod (base j)) γ S.measurable (measurable_id : Measurable (id : X→X))
    rw [Measure.map_id] at h
    exact h.symm
  have hs : face j=V₂ ∘ Ymap := rfl
  calc
    (γ.prod μ).map (face j) = ((γ.prod μ).map Ymap).map V₂ := by
      rw [hs]
      exact (Measure.map_map m₂ mY).symm
    _ = (γ.prod ((base j).prod γ)).map V₂ := congrArg (fun m=>m.map V₂) hY
    _ = ((γ.prod ((base j).prod γ)).map U.symm).map V₁ :=
      (Measure.map_map m₁ U.symm.measurable).symm
    _ = ((γ.prod (base j)).prod γ).map V₁ := by
      rw [(measurePreserving_prodAssoc γ (base j) γ).symm.map_eq]
    _ = (((γ.prod (base j)).prod γ).map Smap).map B :=
      (Measure.map_map B.measurable mSmap).symm
    _ = ((((γ.prod (base j)).map e₀).prod γ)).map B := congrArg (fun m=>m.map B) hS
    _ = (base j).prod (γ.prod γ) := by
      change ((((γ.prod (base j)).map Prod.swap).prod γ).map B)=_
      rw [Measure.prod_swap]
      exact (measurePreserving_prodAssoc (base j) γ γ).map_eq

private theorem map_density_leftInverse {U W : Type*} [MeasurableSpace U] [MeasurableSpace W]
    (μ : Measure U) (s : U→W) (r : W→U) (hs : Measurable s) (hr : Measurable r)
    (hik : Function.LeftInverse r s) (g : U→ℝ≥0∞) (hg : Measurable g) :
    (μ.withDensity g).map s=(μ.map s).withDensity (g ∘ r) := by
  ext U₀ hU₀
  rw [Measure.map_apply hs hU₀,withDensity_apply _ (hs hU₀),withDensity_apply _ hU₀,
    ←lintegral_indicator (hs hU₀),←lintegral_indicator hU₀,
    lintegral_map ((hg.comp hr).indicator hU₀) hs]
  apply lintegral_congr
  intro x
  simp only [Set.indicator,Set.mem_preimage,Function.comp_apply,hik x]
  rfl

private theorem reference_density (f : M→ℝ) (hf : Measurable f) :
    let Γ := (stdGaussian X).prod (stdGaussian A)
    let Θ := (volume : Measure X).prod (volume : Measure A)
    densityLaw Θ f=Γ.withDensity (fun y=>ENNReal.ofReal (f y/(stdDensity y.1*stdDensity y.2))) := by
  intro Γ Θ
  let D := fun y : M=>stdDensity y.1*stdDensity y.2
  have hp (y : M) : 0<D y := mul_pos (stdDensity_pos _) (stdDensity_pos _)
  have hm : Measurable D :=
    (stdDensity_contDiff.continuous.measurable.comp measurable_fst).mul
      (stdDensity_contDiff.continuous.measurable.comp measurable_snd)
  have hG : Γ=densityLaw Θ D := by
    unfold Γ
    rw [stdGaussian_eq_densityLaw (E:=X)]
    exact densityLaw_prod_stdGaussian _ stdDensity_contDiff.continuous.measurable (fun y=>(stdDensity_pos y).le)
  rw [hG]
  change _=(Θ.withDensity (ENNReal.ofReal ∘ D)).withDensity (ENNReal.ofReal ∘ (f/D))
  rw [←withDensity_mul _ (ENNReal.measurable_ofReal.comp hm) (ENNReal.measurable_ofReal.comp (hf.div hm))]
  unfold densityLaw
  congr 1
  funext y
  change ENNReal.ofReal (f y)=ENNReal.ofReal (D y)*ENNReal.ofReal (f y/D y)
  rw [←ENNReal.ofReal_mul (hp y).le,mul_div_cancel₀ _ (hp y).ne']

private theorem density_factor (j : Fin n) (a : A) (h : (rootLift j).adjoint a=0) (z : X) :
    stdDensity (a+rootLift j z)=(stdDensity a/stdDensity (0:X))*stdDensity z := by
  let L := rootLift (d:=d) j
  have hz : L.adjoint (L z)=z := DFunLike.congr_fun (lift_iso j) z
  have hnorm : ‖L z‖^2=‖z‖^2 := by
    rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,←L.adjoint_inner_right,hz]
  have h1 : ⟪L z,a⟫_ℝ=0 := by
    rw [←L.adjoint_inner_right]
    change ⟪z,(rootLift j).adjoint a⟫_ℝ=0
    rw [h,inner_zero_right]
  have h0 : ⟪a,L z⟫_ℝ=0 := (real_inner_comm _ _).trans h1
  have hsq : ‖a+L z‖^2=‖a‖^2+‖z‖^2 := by
    rw [←real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_add_right,h0,h1,
      add_zero,zero_add,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hnorm]
  have he : stdDensity (a+L z)=stdDensity a*Real.exp (-‖z‖^2/2) := by
    unfold stdDensity
    rw [hsq,show -(‖a‖^2+‖z‖^2)/2=(-‖a‖^2/2)+(-‖z‖^2/2) by ring,Real.exp_add,mul_assoc]
  have hzD : stdDensity z=stdDensity (0:X)*Real.exp (-‖z‖^2/2) := by unfold stdDensity; simp
  rw [he,hzD,←mul_assoc,div_mul_cancel₀ _ (stdDensity_pos (0:X)).ne']

theorem actual (j : Fin n) (f : M→ℝ) (hf : Measurable f) :
    let Θ := (volume : Measure X).prod (volume : Measure A)
    let H := (volume : Measure X).prod (volume : Measure X)
    (densityLaw Θ f).map (face j)=
      ((base j).prod H).withDensity
        (fun y=>ENNReal.ofReal (f (restore j y)/(stdDensity y.1/stdDensity (0:X)))) := by
  intro Θ H
  let Γ := (stdGaussian X).prod (stdGaussian A)
  let D := fun y : M=>ENNReal.ofReal (f y/(stdDensity y.1*stdDensity y.2))
  let γ := stdGaussian X
  let τ := base (d:=d) j
  let : IsProbabilityMeasure τ := base_prob j
  have mD : Measurable D := (hf.div
    ((stdDensity_contDiff.continuous.measurable.comp measurable_fst).mul
      (stdDensity_contDiff.continuous.measurable.comp measurable_snd))).ennreal_ofReal
  rw [reference_density f hf,map_density_leftInverse Γ (face j) (restore j)
    (face_meas j) (restore_meas j) (leftInv j) D mD,gaussian]
  have hH : γ.prod γ=densityLaw H (fun z : X×X=>stdDensity z.1*stdDensity z.2) := by
    unfold γ
    nth_rw 1 [stdGaussian_eq_densityLaw (E:=X)]
    exact densityLaw_prod_stdGaussian _ stdDensity_contDiff.continuous.measurable (fun y=>(stdDensity_pos y).le)
  rw [hH]
  let W := fun z : X×X=>stdDensity z.1*stdDensity z.2
  have mW : Measurable W :=
    (stdDensity_contDiff.continuous.measurable.comp measurable_fst).mul
      (stdDensity_contDiff.continuous.measurable.comp measurable_snd)
  change (τ.prod (H.withDensity (ENNReal.ofReal ∘ W))).withDensity (D ∘ restore j)=_
  rw [prod_withDensity_right (μ:=τ) (ν:=H) (ENNReal.measurable_ofReal.comp mW)]
  let W₀ : V→ℝ≥0∞ := fun z=>(ENNReal.ofReal ∘ W) z.2
  have mLiftW : Measurable W₀ := (ENNReal.measurable_ofReal.comp mW).comp measurable_snd
  change ((τ.prod H).withDensity W₀).withDensity (D ∘ restore j)=_
  refine (withDensity_mul (τ.prod H) mLiftW (mD.comp (restore_meas j))).symm.trans ?_
  apply withDensity_congr_ae
  have hRead : ∀ᵐ a ∂τ,(rootLift j).adjoint a=0 :=
    (ae_map_iff (remainder (rootLift j)).continuous.measurable.aemeasurable
      (measurableSet_eq_fun (rootLift j).adjoint.continuous.measurable measurable_const)).2
        (ae_of_all _ fun a=>read_remainder_zero (rootLift j) (lift_iso j) a)
  have hSide : ∀ᵐ u ∂τ.prod H,(rootLift j).adjoint u.1=0 :=
    (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun ((rootLift j).adjoint.continuous.measurable.comp measurable_fst) measurable_const)).2
        (hRead.mono fun a ha=>ae_of_all _ fun _=>ha)
  filter_upwards [hSide] with y hy
  let b := stdDensity y.1/stdDensity (0:X)
  have hb : 0<b := div_pos (stdDensity_pos _) (stdDensity_pos _)
  have hB := density_factor j y.1 hy y.2.2
  change ENNReal.ofReal (stdDensity y.2.1*stdDensity y.2.2) *
    ENNReal.ofReal (f (restore j y)/(stdDensity y.2.1*stdDensity (y.1+rootLift j y.2.2)))=_
  rw [hB,←ENNReal.ofReal_mul (mul_pos (stdDensity_pos _) (stdDensity_pos _)).le]
  congr 1
  change _=f (restore j y)/b
  field_simp [(stdDensity_pos y.2.1).ne',(stdDensity_pos y.2.2).ne',hb.ne']
  dsimp only [b]
  field_simp [(stdDensity_pos y.1).ne',(stdDensity_pos (0:X)).ne']

end
end ColdStartV13.V0808InitialHeldSideHaar

namespace ColdStartV13.V0808InitialThinNormalizedFibre
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 950000
variable {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]

def mass (γ : Measure E) (f : A×E→ℝ≥0∞) (a : A) :=
  ∫⁻ y,f (a,y) ∂γ

def fibre (γ : Measure E) [SFinite γ] (f : A×E→ℝ≥0∞) : Kernel A E :=
  (Kernel.const A γ).withDensity (fun a y=>(mass γ f a)⁻¹*f (a,y))

theorem mass_measurable (γ : Measure E) [SFinite γ] (f : A×E→ℝ≥0∞) (hf : Measurable f) :
    Measurable (mass γ f) := hf.lintegral_prod_right'

theorem fibre_measurable (γ : Measure E) [SFinite γ] (f : A×E→ℝ≥0∞) (hf : Measurable f) :
    Measurable (Function.uncurry (fun a y=>(mass γ f a)⁻¹*f (a,y))) :=
  ((mass_measurable γ f hf).inv.comp measurable_fst).mul hf

theorem fibre_apply (γ : Measure E) [SFinite γ] (f : A×E→ℝ≥0∞) (hf : Measurable f) (a : A) :
    fibre γ f a=γ.withDensity (fun y=>(mass γ f a)⁻¹*f (a,y)) := by
  unfold fibre
  rw [Kernel.withDensity_apply _ (fibre_measurable γ f hf),Kernel.const_apply]

theorem fibre_markov (γ : Measure E) [SFinite γ] (f : A×E→ℝ≥0∞) (hf : Measurable f)
    (h0 : ∀ a,mass γ f a≠0) (hFin : ∀ a,mass γ f a≠⊤) :
    IsMarkovKernel (fibre γ f) := by
  refine ⟨fun a=>⟨?_⟩⟩
  rw [fibre_apply γ f hf,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hmA : Measurable (fun x : E=>f (a,x)) := hf.comp measurable_prodMk_left
  calc
    _ = (mass γ f a)⁻¹*mass γ f a := lintegral_const_mul _ hmA
    _ = 1 := ENNReal.inv_mul_cancel (h0 a) (hFin a)

theorem disintegration_identity (μ : Measure A) [SFinite μ] (γ : Measure E) [SFinite γ]
    (f : A×E→ℝ≥0∞) (hf : Measurable f) (h0 : ∀ a,mass γ f a≠0) (hFin : ∀ a,mass γ f a≠⊤) :
    (μ.prod γ).withDensity f=(μ.withDensity (mass γ f)) ⊗ₘ fibre γ f := by
  let : IsMarkovKernel (fibre γ f) := fibre_markov γ f hf h0 hFin
  let : IsSFiniteKernel ((Kernel.const A γ).withDensity (fun a y=>(mass γ f a)⁻¹*f (a,y))) := by
    change IsSFiniteKernel (fibre γ f)
    infer_instance
  have h := Measure.withDensity_compProd_withDensity (μ:=μ) (κ:=Kernel.const A γ)
    (mass_measurable γ f hf) (fibre_measurable γ f hf)
  rw [Measure.compProd_const] at h
  refine Eq.trans ?_ h.symm
  congr 1
  funext z
  rw [←mul_assoc,ENNReal.mul_inv_cancel (h0 z.1) (hFin z.1),one_mul]

/-- Exact fibre density of an actual disintegrated physical side law.
The conditional normalization is retained-only, hence disappears from
every X and spare derivative of the logarithmic density. -/
theorem actual_kernel [StandardBorelSpace E] [Nonempty E]
    (μ : Measure A) [SFinite μ] (γ : Measure E) [SFinite γ]
    (f : A×E→ℝ≥0∞) (hf : Measurable f) (h0 : ∀ a,mass γ f a≠0) (hFin : ∀ a,mass γ f a≠⊤)
    (ν : Measure A) [IsProbabilityMeasure ν] (K : Kernel A E) [IsMarkovKernel K]
    (h : ν ⊗ₘ K = (μ.prod γ).withDensity f) :
    ν=μ.withDensity (mass γ f) ∧ ∀ᵐ a ∂ν,
      K a=γ.withDensity (fun y=>(mass γ f a)⁻¹*f (a,y)) := by
  let J := fibre γ f
  let : IsMarkovKernel J := fibre_markov γ f hf h0 hFin
  have hE : ν ⊗ₘ K = (μ.withDensity (mass γ f)) ⊗ₘ J := h.trans (disintegration_identity μ γ f hf h0 hFin)
  let σ := μ.withDensity (mass γ f)
  have hs : σ = ν := by
    have h' := congrArg Measure.fst hE.symm
    have hsFinite : SFinite σ := by infer_instance
    simpa only [Measure.fst_compProd] using h'
  change ν=σ ∧ _
  refine ⟨hs.symm,?_⟩
  change ν ⊗ₘ K = σ ⊗ₘ J at hE
  rw [hs] at hE
  have h1 := ProbabilityTheory.condKernel_compProd ν K
  have hE2 : ν ⊗ₘ K = (ν ⊗ₘ K).fst ⊗ₘ J := by simpa only [Measure.fst_compProd] using hE
  have h2 : ∀ᵐ a ∂ν, J a = (ν ⊗ₘ K).condKernel a := by
    simpa only [Measure.fst_compProd] using (ProbabilityTheory.eq_condKernel_of_measure_eq_compProd J hE2)
  filter_upwards [h1,h2] with a hKa hJa
  exact hKa.symm.trans (hJa.symm.trans (fibre_apply γ f hf a))
end
end ColdStartV13.V0808InitialThinNormalizedFibre

namespace ColdStartV13.V0808InitialThinFibreScale
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.V0808InitialThinNormalizedFibre
noncomputable section
set_option maxHeartbeats 600000

theorem cancel_factor {a z : ℝ≥0∞} (ha : a≠0) (hA : a≠⊤) (hz : z≠0) (hZ : z≠⊤) (f : ℝ≥0∞) :
    (a*z)⁻¹*(a*f)=z⁻¹*f := by
  have he : a*f=(a*z)*(z⁻¹*f) := by
    rw [mul_assoc a z,←mul_assoc z,ENNReal.mul_inv_cancel hz hZ,one_mul]
  conv_lhs => rw [he,←mul_assoc,ENNReal.inv_mul_cancel (mul_ne_zero ha hz) (ENNReal.mul_ne_top hA hZ),one_mul]

/-- A positive finite density factor depending solely on retained data
does not alter the genuine normalized spare kernel. -/
theorem factor {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (γ : Measure E) [SFinite γ] (f g : A×E→ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (a : A) (c : ℝ≥0∞) (hc : c≠0) (hC : c≠⊤)
    (h0 : mass γ f a≠0) (hFin : mass γ f a≠⊤)
    (h : ∀ y,g (a,y)=c*f (a,y)) :
    fibre γ g a = fibre γ f a := by
  have hM : mass γ g a=c*mass γ f a := by
    unfold mass
    simp_rw [h]
    exact lintegral_const_mul _ (hf.comp measurable_prodMk_left)
  rw [fibre_apply γ g hg a,fibre_apply γ f hf a,hM]
  congr 1
  funext y
  rw [h,cancel_factor hc hC h0 hFin]
end
end ColdStartV13.V0808InitialThinFibreScale

namespace ColdStartV13.V0808InitialCanonicalUpperHaar
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos stdDensity_contDiff stdGaussian_eq_densityLaw)
open ColdStartV13.RetainedWarmLikelihood (retainedLaw ell retainedLaw_eq_tilted_reference_density)
open ColdStartV13.RelativeDeBruijn (densityLaw)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Z" => (X×X)

theorem actual (κ H : Kernel X X) [IsMarkovKernel κ] [IsMarkovKernel H]
    {β : ℝ} (hβ : β^2<1) (hH : ∀ x,H x=retainedLaw (κ x) β)
    (J A : X→ℝ) (hJ : Measurable J) (hA : Measurable A)
    (hEll : Measurable (fun z : Z=>ell (κ z.1) β z.2)) :
    let ν := densityLaw (volume : Measure X) (fun x=>Real.exp (A x-J x))
    let U := fun z : Z=>A z.1+ell (κ z.1) β z.2
    let γ := fun z : Z=>Real.exp (-J z.1)*stdDensity z.2
    ν ⊗ₘ H = densityLaw ((volume : Measure X).prod volume) (fun z=>γ z*Real.exp (U z)) := by
  intro ν U γ
  let V := (volume : Measure X)
  let p := fun x : X=>Real.exp (A x-J x)
  let w := fun z : Z=>stdDensity z.2*Real.exp (ell (κ z.1) β z.2)
  let P := (Kernel.const X V).withDensity (fun x y=>ENNReal.ofReal (w (x,y)))
  have mp : Measurable p := (hA.sub hJ).exp
  have mw : Measurable w :=
    (stdDensity_contDiff.continuous.measurable.comp measurable_snd).mul hEll.exp
  have hPx (x : X) : H x=P x := by
    rw [hH x,retainedLaw_eq_tilted_reference_density (κ x) hβ]
    rw [show P x=V.withDensity (fun y=>ENNReal.ofReal (w (x,y))) by
      unfold P
      rw [Kernel.withDensity_apply _ mw.ennreal_ofReal,Kernel.const_apply]]
    rw [stdGaussian_eq_densityLaw (E:=X)]
    let φ : X→ℝ≥0∞ := fun y=>ENNReal.ofReal (stdDensity y)
    let ψ : X→ℝ≥0∞ := fun y=>ENNReal.ofReal (Real.exp (ell (κ x) β y))
    have mφ : Measurable φ := stdDensity_contDiff.continuous.measurable.ennreal_ofReal
    have mψ : Measurable ψ := (hEll.comp measurable_prodMk_left).exp.ennreal_ofReal
    change (V.withDensity φ).withDensity ψ=_
    refine (withDensity_mul V mφ mψ).symm.trans ?_
    congr 1
    funext y
    exact (ENNReal.ofReal_mul (stdDensity_pos y).le).symm
  have eH : H=P := by
    ext x s hs
    rw [hPx x]
  let : IsSFiniteKernel P := eH ▸ (inferInstance : IsSFiniteKernel H)
  change (V.withDensity (fun x=>ENNReal.ofReal (p x))) ⊗ₘ H=_
  rw [eH,show P=(Kernel.const X V).withDensity (fun x y=>ENNReal.ofReal (w (x,y))) from rfl,
    Measure.withDensity_compProd_withDensity mp.ennreal_ofReal mw.ennreal_ofReal,Measure.compProd_const]
  unfold densityLaw
  congr 1
  funext z
  rw [←ENNReal.ofReal_mul (Real.exp_pos (A z.1-J z.1)).le]
  congr 1
  dsimp only [p,w,U,γ]
  rw [Real.exp_sub,Real.exp_neg,Real.exp_add]
  ring

end
end ColdStartV13.V0808InitialCanonicalUpperHaar

namespace ColdStartV13.V0808InitialHeldSideCore
export ColdStartV13.V0808InitialHeldSideHaar (actual)
namespace AE
export ColdStartV13.V0808InitialHeldSideAE (actual)
end AE
namespace Norm
export ColdStartV13.V0808InitialThinNormalizedFibre (actual_kernel)
end Norm
namespace Scale
export ColdStartV13.V0808InitialThinFibreScale (factor)
end Scale
namespace Tilt
export ColdStartV13.V0808InitialCanonicalUpperHaar (actual)
end Tilt
end ColdStartV13.V0808InitialHeldSideCore

#assert_standard_axioms ColdStartV13.V0808InitialHeldSideAE.actual
#print axioms ColdStartV13.V0808InitialHeldSideAE.actual
#assert_standard_axioms ColdStartV13.V0808InitialHeldSideHaar.actual
#print axioms ColdStartV13.V0808InitialHeldSideHaar.actual
#assert_standard_axioms ColdStartV13.V0808InitialThinNormalizedFibre.actual_kernel
#print axioms ColdStartV13.V0808InitialThinNormalizedFibre.actual_kernel
#assert_standard_axioms ColdStartV13.V0808InitialThinFibreScale.factor
#print axioms ColdStartV13.V0808InitialThinFibreScale.factor
#assert_standard_axioms ColdStartV13.V0808InitialCanonicalUpperHaar.actual
#print axioms ColdStartV13.V0808InitialCanonicalUpperHaar.actual
