import ColdStartV13.VisitTerminalSpareNativeLaw
import ColdStartV13.StandardAxiomAudit

/-! Reduce the double upper read to the single noisy spare jointly with
the retained side. This is an equality in law (not an equality of draws
with the two independent Gaussian innovations silently identified). -/
namespace ColdStartV13.V0903QuantitativeJointUpper
open MeasureTheory ProbabilityTheory Real
open VisitTerminalSpareNativeLaw VisitTerminalSpareRotation
noncomputable section
variable {A S E : Type*} [MeasurableSpace A] [MeasurableSpace S]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E]
local notation "γ" => stdGaussian E

def one (s:A→S) (x:A→E) (p d:ℝ) (a:A×E) := (s a.1,spareRead p d (x a.1) a.2)

def two (s:A→S) (x:A→E) (p d:ℝ) (a:(A×E)×E) : S×E :=
  (s a.1.1,(join (u p d/r p d) (v p d/r p d)
     (upperSpare p d (x a.1.1) a.1.2 a.2,upperLast p d (x a.1.1) a.1.2 a.2)).1)

theorem preserving (μ:Measure A) [SFinite μ] (s:A→S) (x:A→E)
    (ms:Measurable s) (mx:Measurable x) {p d:ℝ} (hp:d^2<p):
    MeasurePreserving (two s x p d) ((μ.prod γ).prod γ) ((μ.prod γ).map (one s x p d)):=by
  let B:=μ.prod γ
  let P:=B.prod γ
  let a:=u p d/r p d
  let b:=v p d/r p d
  obtain ⟨⟨_,hr,_,_⟩,huv,_⟩:=numeric hp
  have hab:a^2+b^2=1:=by
    dsimp only [a,b];rw [div_pow,div_pow,←add_div,huv,div_self (pow_ne_zero _ hr.ne')]
  let f:=fun z:A×(E×E)=>(s z.1,upperSpare p d (x z.1) z.2.1 z.2.2,upperLast p d (x z.1) z.2.1 z.2.2)
  let g:=fun z:A×(E×E)=>(s z.1,join a b (spareRead p d (x z.1) z.2.1,z.2.2))
  let r':=fun z:S×(E×E)=>(z.1,(join a b z.2).1)
  let e:=(MeasurableEquiv.prodAssoc : (A×E)×E≃ᵐA×(E×E))
  have mf:Measurable f:=by dsimp [f,upperSpare,upperLast];fun_prop
  have mg:Measurable g:=by dsimp [g,join,spareRead];fun_prop
  have mr:Measurable r':=by dsimp [r',join];fun_prop
  have mw:Measurable (one s x p d):=by unfold one spareRead;fun_prop
  have h:two s x p d=r' ∘ f ∘ e:=rfl
  refine ⟨h ▸ mr.comp (mf.comp e.measurable),?_⟩
  have ee : P.map e=μ.prod ((γ).prod γ):=(measurePreserving_prodAssoc μ γ γ).map_eq
  have eLaw:(μ.prod ((γ).prod γ)).map f=(μ.prod ((γ).prod γ)).map g:=law μ s x ms mx hp
  have er:r' ∘ g ∘ e=one s x p d ∘ Prod.fst:=by
    funext z
    exact Prod.ext rfl (congrArg Prod.fst (invol a b hab (spareRead p d (x z.1.1) z.1.2,z.2)))
  change P.map _=B.map _
  rw [h,←Measure.map_map mr (mf.comp e.measurable),←Measure.map_map mf e.measurable,ee,eLaw,
    ←ee,Measure.map_map mg e.measurable,Measure.map_map mr (mg.comp e.measurable),er,
    ←Measure.map_map mw measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]

end
end ColdStartV13.V0903QuantitativeJointUpper
#assert_standard_axioms ColdStartV13.V0903QuantitativeJointUpper.preserving
