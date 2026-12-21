import ColdStartV13.VisitTerminalExactMarkedTransport
import ColdStartV13.VisitTerminalSpareNativeRMS
import ColdStartV13.StandardAxiomAudit

namespace ColdStartV13.V0903UpperSameMark

open Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalSpareNativeLaw
open ColdStartV13.VisitTerminalSpareRotation
open scoped MeasureTheory
noncomputable section
variable {A S E V : Type*} [MeasurableSpace A] [MeasurableSpace S]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
local notation "γ" => stdGaussian E

/-- Under the literal two-slot upper draw, the old score conditional on all
upper coordinates equals the original one-spare physical mark at the inverse
orthogonal read. Unlike the RMS inequality at p+2, this is an equality of
versions at the SAME precision p, jointly with the old marks. -/
theorem actual (μ : Measure A) [IsProbabilityMeasure μ] (s : A→S) (x : A→E) (F : A→V)
    (hs : Measurable s) (hx : Measurable x) (hf : Measurable F) (iF : Integrable F μ)
    (W : S×E→V) (mW : StronglyMeasurable W) {p d : ℝ} (hp : d^2<p) :
    let B := μ.prod γ
    let P := B.prod γ
    let T := fun z : A×E=>(s z.1,spareRead p d (x z.1) z.2)
    let Q := fun z : (A×E)×E=>(s z.1.1,
      upperSpare p d (x z.1.1) z.1.2 z.2,upperLast p d (x z.1.1) z.1.2 z.2)
    let H := fun z : S×(E×E)=>(z.1,(join (u p d/r p d) (v p d/r p d) z.2).1)
    B[(F ∘ Prod.fst)|MeasurableSpace.comap T inferInstance]=ᵐ[B] W ∘ T →
    P[(fun z=>F z.1.1)|MeasurableSpace.comap Q inferInstance]=ᵐ[P] W ∘ H ∘ Q := by
  intro B P T Q H h₁
  let f := F ∘ (Prod.fst : A×E→A)
  let u₀ := u p d/r p d
  let v₀ := v p d/r p d
  let R := fun z : (S×E)×E=>(z.1.1,join u₀ v₀ (z.1.2,z.2))
  let Z := fun z : (A×E)×E=>R (T z.1,z.2)
  have mT : Measurable T := by dsimp [T,spareRead]; fun_prop
  have mR : Measurable R := by dsimp [R,join]; fun_prop
  have mH : Measurable H := by dsimp [H,join]; fun_prop
  have mZ : Measurable Z := mR.comp ((mT.comp measurable_fst).prodMk measurable_snd)
  have mQ : Measurable Q := by dsimp [Q,upperSpare,upperLast]; fun_prop
  obtain ⟨⟨_,hr,_,_⟩,huv,_,_,_,_⟩ := numeric hp
  have hUV : u₀^2+v₀^2=1 := by
    dsimp only [u₀,v₀]; rw [div_pow,div_pow,←add_div,huv,div_self (pow_ne_zero _ hr.ne')]
  have hRead (z : (A×E)×E) : H (Z z)=T z.1 :=
    Prod.ext rfl (congrArg Prod.fst (invol u₀ v₀ hUV ((T z.1).2,z.2)))
  have if₁ : Integrable f B := measurePreserving_fst.integrable_comp_of_integrable iF
  have if₂ : Integrable (fun z : (A×E)×E=>f z.1) P :=
    measurePreserving_fst.integrable_comp_of_integrable if₁
  have mF' : Measurable (fun z : (A×E)×E=>f z.1) := (hf.comp measurable_fst).comp measurable_fst
  have hT' : (fun z : (A×E)×E=> B[f|MeasurableSpace.comap T inferInstance] z.1)=ᵐ[P]
      (fun z=>W (H (Z z))) :=
    (measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp h₁).trans
      (ae_of_all P fun z=>congrArg W (hRead z).symm)
  let m := MeasurableSpace.comap Z inferInstance
  let : MeasurableSpace ((A×E)×E) := Prod.instMeasurableSpace
  have Wm : StronglyMeasurable[m] (fun z=>W (H (Z z))) :=
    (mW.comp_measurable mH).comp_measurable (measurable_iff_comap_le.mpr le_rfl)
  have iP : Integrable (fun z=>W (H (Z z))) P :=
    (measurePreserving_fst.integrable_comp_of_integrable
      (integrable_condExp (μ:=B) (m:=MeasurableSpace.comap T inferInstance) (f:=f))).congr hT'
  have hModel : P[(fun z : (A×E)×E=>f z.1)|m]=ᵐ[P] (fun z=>W (H (Z z))) :=
    (VisitTerminalConditionalRMS.projection B γ T R mT mR f if₁).trans
      ((condExp_congr_ae hT').trans (condExp_of_stronglyMeasurable mZ.comap_le Wm iP).eventuallyEq)
  let assoc := (MeasurableEquiv.prodAssoc : (A×E)×E≃ᵐA×(E×E))
  have ha := measurePreserving_prodAssoc μ γ γ
  have toAssoc (g : (A×E)×E→(S×(E×E))×V) (mg : Measurable g) :
      P.map g=(μ.prod ((γ).prod γ)).map (g ∘ assoc.symm) := by
    rw [←ha.map_eq,Measure.map_map (mg.comp assoc.symm.measurable) ha.measurable]; rfl
  let liftF := fun z : (S×V)×(E×E)=>((z.1.1,z.2),z.1.2)
  have mlF : Measurable liftF := by dsimp [liftF]; fun_prop
  have hPair : P.map (fun z=>(Q z,f z.1))=P.map (fun z=>(Z z,f z.1)) := by
    rw [toAssoc _ (mQ.prodMk mF'),toAssoc _ (mZ.prodMk mF')]
    have h := congrArg (Measure.map liftF) (law μ (fun a=>(s a,F a)) x (hs.prodMk hf) hx hp)
    rw [Measure.map_map mlF (by dsimp [upperSpare,upperLast]; fun_prop),
      Measure.map_map mlF (by dsimp [join,spareRead]; fun_prop)] at h
    exact h
  exact VisitTerminalSameMarkedObservation.same P P Q (fun z=>f z.1) Z
    (fun z=>f z.1) mQ mF' mZ mF' hPair id (W ∘ H) stronglyMeasurable_id
    (mW.comp_measurable mH) if₂ hModel

end
end ColdStartV13.V0903UpperSameMark
#assert_standard_axioms ColdStartV13.V0903UpperSameMark.actual
