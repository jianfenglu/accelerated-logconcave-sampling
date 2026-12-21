import ColdStartV13.VisitTerminalSpareNativeLaw
import ColdStartV13.VisitTerminalProjectedLaw
namespace ColdStartV13.VisitTerminalSpareNativeRMS
open Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalSpareNativeLaw ColdStartV13.VisitTerminalSpareRotation
open ColdStartV13.VisitTerminalProjectedLaw
noncomputable section
variable {A S Z E V : Type*} [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Z]
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [MeasurableSpace V] [BorelSpace V]
 [SecondCountableTopology V]
local notation "γ" => stdGaussian E
theorem actual (μ : Measure A) [IsProbabilityMeasure μ] (Y : A→S) (X : A→E) (f : A→V)
    (hY : Measurable Y) (hX : Measurable X) (hf : Measurable f) (hf₂ : MemLp f 2 μ)
    (read : S×(E×E)→Z) (hread : Measurable read) {p b : ℝ} (hp : b^2<p) :
    let T := fun z:A×E=>(Y z.1,spareRead p b (X z.1) z.2)
    let T₀ := fun z:(A×E)×E=>read (Y z.1.1,
      upperSpare p b (X z.1.1) z.1.2 z.2,upperLast p b (X z.1.1) z.1.2 z.2)
    cost ((μ.prod γ).prod γ) T₀ (fun z=>f z.1.1) ≤ cost (μ.prod γ) T (fun z=>f z.1) := by
  intro T T₀
  let raw := fun z:A×E=> f z.1
  let R := fun z : (S×E)×E=> read (z.1.1,join (u p b/r p b) (v p b/r p b) (z.1.2,z.2))
  let Q := fun z:(A×E)×E=>R (T z.1,z.2)
  have hT : Measurable T := by dsimp [T,spareRead]; fun_prop
  have hR : Measurable R := by dsimp [R,join]; fun_prop
  have hQ : Measurable Q := hR.comp ((hT.comp measurable_fst).prodMk measurable_snd)
  have h₀ : Measurable T₀ := by dsimp [T₀,upperSpare,upperLast]; fun_prop
  have hF : MemLp raw 2 (μ.prod γ) := hf₂.comp_measurePreserving (f:=Prod.fst) measurePreserving_fst
  have hF' : MemLp (fun z:(A×E)×E=>raw z.1) 2 ((μ.prod γ).prod γ) :=
    hF.comp_measurePreserving (f:=Prod.fst) measurePreserving_fst
  let assoc := (MeasurableEquiv.prodAssoc : (A×E)×E ≃ᵐ A×(E×E))
  have ha := measurePreserving_prodAssoc μ γ γ
  have eqA (G : (A×E)×E→Z×V) (hG : Measurable G) :
      ((μ.prod γ).prod γ).map G=(μ.prod ((stdGaussian E).prod γ)).map (G ∘ assoc.symm) := by
    rw [←ha.map_eq,Measure.map_map (hG.comp assoc.symm.measurable) ha.measurable]; rfl
  have hj := law μ (fun a=>(Y a,f a)) X (hY.prodMk hf) hX hp
  let combine := fun z:(S×V)×(E×E)=>(read (z.1.1,z.2),z.1.2)
  have hC : Measurable combine := by dsimp [combine]; fun_prop
  have hJ : ((μ.prod γ).prod γ).map (fun z=>(T₀ z,raw z.1))=
      ((μ.prod γ).prod γ).map (fun z=>(Q z,raw z.1)) := by
    have hf' : Measurable (fun z:(A×E)×E=>raw z.1) := (hf.comp measurable_fst).comp measurable_fst
    rw [eqA _ (h₀.prodMk hf'),eqA _ (hQ.prodMk hf')]
    have hh := congrArg (Measure.map combine) hj
    rw [Measure.map_map hC (by dsimp [upperSpare,upperLast]; fun_prop),
        Measure.map_map hC (by dsimp [join,spareRead]; fun_prop)] at hh
    exact hh
  have eq := same _ _ T₀ Q (fun z=>raw z.1) (fun z=>raw z.1) h₀ hQ
    (hF'.integrable (by norm_num)) (hF'.integrable (by norm_num)) hJ
  exact eq.le.trans (VisitTerminalConditionalRMS.rms (μ.prod γ) γ T R hT hR raw hF)
end
end ColdStartV13.VisitTerminalSpareNativeRMS
#print axioms ColdStartV13.VisitTerminalSpareNativeRMS.actual
