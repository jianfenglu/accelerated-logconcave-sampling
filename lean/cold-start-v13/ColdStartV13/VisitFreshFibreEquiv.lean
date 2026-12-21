import ColdStartV13.VisitFreshActualPairJets
import ColdStartV13.VisitFreshPairInverse
namespace ColdStartV13.VisitFreshFibreEquiv
open Set MeasureTheory Real
open ColdStartV13.VisitFreshPairInverse
open scoped ContDiff NNReal
noncomputable section
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
theorem fibre_measurable_equiv (c : X×E→E) (hc : Differentiable ℝ c) (h : ∀ p,‖fderiv ℝ c p‖≤1/2) :
    ∃ e : X→E≃ᵐE, (∀ x z,e x z=z+c (x,z)) ∧ ∀ x,LipschitzWith 2 (e x) ∧ LipschitzWith 2 (e x).symm := by
  have hl : LipschitzWith (1/2:NNReal) c :=
    lipschitzWith_of_nnnorm_fderiv_le hc (fun p=>by exact_mod_cast h p)
  have hy (x : X) (u v : E) : dist (c (x,u)) (c (x,v)) ≤ (1/2:ℝ)*dist u v := by
    have hb := hl.dist_le_mul (x,u) (x,v)
    rw [dist_prod_same_left] at hb
    exact_mod_cast hb
  let g (x : X) (b a : E) := b-c (x,a)
  have hh (x : X) (b : E) : ContractingWith (1/2:NNReal) (g x b) := by
    constructor
    · norm_num
    · apply LipschitzWith.of_dist_le_mul
      intro u v
      simpa only [g,dist_sub_left,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using hy x u v
  let e (x : X) : E ≃ E :=
    { toFun := fun a=>a+c (x,a)
      invFun := fun b=>ContractingWith.fixedPoint (g x b) (hh x b)
      left_inv := fun a=>((hh x (a+c (x,a))).fixedPoint_unique (by
        change a+c (x,a)-c (x,a)=a
        abel)).symm
      right_inv := fun b=>by
        have hf := (hh x b).fixedPoint_isFixedPt
        change b-c (x,_) = _ at hf
        exact (sub_eq_iff_eq_add.mp hf).symm }
  have he (x : X) (z : E) : e x z=z+c (x,z) := rfl
  have hb := uniform_fibre_lipschitz e c he hc h
  exact ⟨fun x=>⟨e x,(hb x).1.continuous.measurable,(hb x).2.continuous.measurable⟩,he,hb⟩
#print axioms fibre_measurable_equiv
end
end ColdStartV13.VisitFreshFibreEquiv