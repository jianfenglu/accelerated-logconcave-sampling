import ColdStartV13.VisitDriverReadout
import ColdStartV13.ModerateDecoderGaussian

/-! The decoder's final Gaussian is its separately addressed fresh draw.
Consequently the implemented decoder kernel is the literal Gaussian
smoothing of the implemented bare first leaf. -/
namespace ColdStartV13.VisitDriverDecoderNoise
open MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitDriverTape ColdStartV13.VisitDriverReadout
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitScheduledDriver
open ColdStartV13.VisitController ColdStartV13.VisitModerateRunBudget
open ColdStartV13.VisitArrayConditioning ColdStartV13.ModerateDecoderGaussian
open ColdStartV13.VisitProjectionCache ColdStartV13.VisitDecoderArithmeticCore
open scoped ProbabilityTheory ENNReal
noncomputable section

def isSmooth {d : ℕ} : Address d→Bool
  | .inl _ => false
  | .inr (⟨_,.decoderSmooth⟩,_) => true
  | .inr _ => false

def spliceSmooth {d : ℕ} (ω : Realization d×Realization d) (j : Address d) : ℝ :=
  if isSmooth j then ω.2 j else ω.1 j

theorem spliceSmooth_measurable (d : ℕ) : Measurable (spliceSmooth (d:=d)) := by
  apply Measurable.of_eval
  intro j
  unfold spliceSmooth
  split
  · exact (measurable_pi_apply j).comp measurable_snd
  · exact (measurable_pi_apply j).comp measurable_fst

theorem spliceSmooth_law (d : ℕ) : ((baseMeasure d).prod (baseMeasure d)).map spliceSmooth =
    baseMeasure d := by
  let μ := fun (_ : Bool) (_ : Address d) => gaussianReal 0 1
  let C := MeasurableEquiv.curry Bool (Address d) ℝ
  let X : (Bool × Address d → ℝ)→(Bool→Realization d) := C
  let F : (Bool→Realization d)→Realization d×Realization d := fun ω => (ω false,ω true)
  let tape := Measure.infinitePi (fun _ : Bool => baseMeasure d)
  have hC : (Measure.infinitePi (fun k : Bool × Address d => μ k.1 k.2)).map X = tape :=
    Measure.infinitePi_map_curry μ
  have hF : Measurable F := (measurable_pi_apply false).prodMk (measurable_pi_apply true)
  have hM : tape.map F = (baseMeasure d).prod (baseMeasure d) :=
    Measure.infinitePi_map_eval_prod (show false ≠ true by decide)
  rw [← hM,← hC,Measure.map_map hF C.measurable,
    Measure.map_map (spliceSmooth_measurable d) (hF.comp C.measurable)]
  have hEq : spliceSmooth ∘ (F ∘ X) = fun (ω : Bool × Address d → ℝ) j => ω (isSmooth j,j) := by
    funext ω j
    cases h : isSmooth j <;> simp only [F,X,C,Function.comp_apply,spliceSmooth,h,Bool.false_eq_true,ite_false,ite_true] <;> rfl
  rw [hEq]
  exact Measure.map_infinitePi_infinitePi_of_inj
    (show Function.Injective (fun j : Address d => (isSmooth j,j)) from fun _ _ h => congrArg Prod.snd h)

variable {p d : ℕ}

attribute [local irreducible] decodeTraverse cacheNoise initialDecoderPaths

theorem bareLeaf_spliceSmooth (q L : ℝ) (k : ℕ) (g : Vec d→Vec d) (x : Space d)
    (ω : Realization d×Realization d) :
    bareLeaf (p:=p) q L k g x (spliceSmooth ω) = bareLeaf (p:=p) q L k g x ω.1 := by
  have hr : ((source (spliceSmooth ω)).finish p).root = ((source ω.1).finish p).root := rfl
  have hb : ((source (spliceSmooth ω)).finish p).base = ((source ω.1).finish p).base := rfl
  have hf : ((source (spliceSmooth ω)).finish p).fresh = ((source ω.1).finish p).fresh := rfl
  simp only [bareLeaf,decoderFrame,hr,hb,hf]

theorem decoderSmooth_spliceSmooth (ω : Realization d×Realization d) :
    ((source (spliceSmooth ω)).finish p).smooth = ((source ω.2).finish p).smooth := rfl

theorem decoderMap_measurable (q L e : ℝ) (k : ℕ) (g : Vec d→Vec d)
    (hLeaf : Measurable (fun z : Space d×Realization d => bareLeaf (p:=p) q L k g z.1 z.2)) :
    Measurable (decoderMap (p:=p) q L e k g) := by
  have hG : Measurable (fun ω : Realization d =>
    (toLp 2 ((source ω).finish p).smooth : Space d)) :=
      (by fun_prop : Measurable (toLp 2 : Vec d→Space d)).comp
        (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
  unfold decoderMap
  exact (hLeaf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).add
    ((hG.comp measurable_snd).const_smul e)

/-- Actual first-leaf Gaussian blur for the production kernel, without
any fitted-leaf conclusion. Measurability involves only the exact
deterministic leaf, never any probabilistic approximation. -/
theorem actual_decoder_smooth (q L e : ℝ) (k : ℕ) (g : Vec d→Vec d)
    (hLeaf : Measurable (fun z : Space d×Realization d => bareLeaf (p:=p) q L k g z.1 z.2))
    (w : Space d×Space d) :
    blockKernel (decoderMap (p:=p) q L e k g) w =
      smooth ((baseMeasure d).map (bareLeaf (p:=p) q L k g w.1)) e := by
  let ℓ := bareLeaf (p:=p) q L k g w.1
  let G (ω : Realization d) : Space d := toLp 2 ((source ω).finish p).smooth
  have hG : Measurable G :=
    (by fun_prop : Measurable (toLp 2 : Vec d→Space d)).comp
      (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
  have hL : Measurable ℓ := hLeaf.comp (measurable_const.prodMk measurable_id)
  have hD : Measurable (decoderMap (p:=p) q L e k g) := by
    unfold decoderMap
    exact (hLeaf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).add
      ((hG.comp measurable_snd).const_smul e)
  have hD₁ : Measurable (fun ω => decoderMap (p:=p) q L e k g (w,ω)) :=
    hD.comp (measurable_const.prodMk measurable_id)
  have hGpayload : (baseMeasure d).map G=stdGaussian (Space d) :=
    (vector_standard_withLp (d:=d) (VectorTag.decoderSmooth (p:=p))).map_eq
  rw [blockKernel_apply hD]
  conv_lhs => rw [← spliceSmooth_law,Measure.map_map hD₁ (spliceSmooth_measurable d)]
  have hr : (fun z : Space d×Space d => z.1+e • z.2) ∘ Prod.map ℓ G =
      (fun ω => decoderMap (p:=p) q L e k g (w,ω)) ∘ spliceSmooth := by
    funext ω
    simp only [Function.comp_apply, decoderMap,bareLeaf_spliceSmooth,decoderSmooth_spliceSmooth]
    rfl
  have hM : Measurable (fun z : Space d×Space d => z.1+e • z.2) := by fun_prop
  rw [← hr,← Measure.map_map hM (hL.prodMap hG),← Measure.map_prod_map _ _ hL hG,hGpayload]
  rfl

end
end ColdStartV13.VisitDriverDecoderNoise

#print axioms ColdStartV13.VisitDriverDecoderNoise.spliceSmooth_law
#print axioms ColdStartV13.VisitDriverDecoderNoise.actual_decoder_smooth
