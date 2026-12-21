import ColdStartV13.VisitGaussianOffTreeCompareNode
import ColdStartV13.VisitGaussianOffTreeVarianceBlock

namespace ColdStartV13.VisitGaussianOffTreeOutputLaw
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid
open ColdStartV13.VisitController (outputWeight)
open ColdStartV13.VisitGaussianOffTreeSolve ColdStartV13.VisitGaussianOffTreeOrbit
open ColdStartV13.VisitGaussianOffTreeCompareNode ColdStartV13.VisitGaussianOffTreeVarianceBlock
open ColdStartV13.ComparisonImpulseGrowth
open Set MeasureTheory ProbabilityTheory Finset
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "Z" => E×E
local notation "γ" => stdGaussian E
local notation "Γ" => Measure.prod (stdGaussian E) (stdGaussian E)

private theorem variance_nonneg {I : Type*} [Fintype I] (w : I→ℝ) (k : ℕ) :
    0≤ForceTree.noiseVariance w k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    exact add_nonneg zero_le_one (mul_nonneg (Finset.sum_nonneg fun i _=>sq_nonneg (w i)) ih)

private theorem force_measurable (C : Data d) {r R δ : ℝ} (h : Valid C r R δ)
    (x : E) (j : Cube C.p) :
    Measurable (fun z : Z => forceFit C h x z j) := by
  obtain ⟨_,hR⟩:=rhs_lip C r R x
  have hSolve:=solve_lipschitz _ _ (force_lip C h) (budget C h).1 (contracts C h)
  exact ((force_lip C h j).continuous.comp
    ((continuous_apply j).comp (hSolve.continuous.comp hR.continuous))).measurable

set_option maxHeartbeats 300000 in
/-- After the numerical table is solved, both claims use exactly the
same actual W,G: each output child has its own disjoint cylinder, and
the retained G* is the physical end of this clock, not a fresh copy.
This is the internal-node conditional induction step, at fixed entering
history and without asserting independence of G* from W,G. -/
theorem actual (C : Data d) {r R δ : ℝ} (h : Valid C r R δ)
    (A : ℝ→ℝ→E→E→E) (φ : E→E≃E) (Ψ : E→ℝ→Z→Z)
    (HG : Genuine C r R δ A φ Ψ) (x : E) (k : ℕ)
    {T : Clock C.p → Type*} [∀ j,MeasurableSpace (T j)]
    (P : (j : Clock C.p)→Measure (T j)) [∀ j,IsProbabilityMeasure (P j)]
    (child : (j : Clock C.p)→Z×T j→E) (hChild : ∀ j,Measurable (child j))
    (hLaw : ∀ z j, (P j).map (fun a=>child j (z,a)-forceFit C h x z (outIndex j)) =
      normal (Real.sqrt (ForceTree.noiseVariance (outputWeight C.p) k)/δ)) :
    ((Measure.prod Γ (Measure.pi P)).map
      (fun p=>run C h Ψ x p.1 (fun j=>child j (p.1,p.2 j))-C.frame.force r x)) =
      normal (Real.sqrt (ForceTree.noiseVariance (outputWeight C.p) (k+1))/δ) := by
  let I := Clock C.p
  let w := outputWeight C.p
  let σ := ForceTree.noiseVariance w k
  let c : I→ℝ := fun _=>Real.sqrt σ/δ
  let U (j:I)(z:Z×T j) := child j z-forceFit C h x z.1 (outIndex j)
  let b := fun z : Z => (Ψ x 1 z).2
  let M := fun p : Z × ((i : I) → T i) => (p.1,fun j=>U j (p.1,p.2 j))
  let N := fun p : Z × (I→E) => (p.2,b p.1)
  let V := fun p : I→E => ∑ i,w i • p i
  let eval := fun p : (I→E)×E=>V p.1-δ⁻¹ • p.2
  have hU (j : I) : Measurable (U j) :=
    (hChild j).sub ((force_measurable C h x (outIndex j)).comp measurable_fst)
  have hδ : 0<δ := (by norm_num : (0:ℝ)<1/2).trans_le h.speed
  have hb : MeasurePreserving b Γ γ :=
    (measurePreserving_snd (μ:=γ) (ν:=γ)).comp (((HG.2.2.2 x).2 1 (by norm_num)).1)
  have hM₀ : Measurable M := measurable_fst.prodMk
    (measurable_pi_iff.mpr fun j=>(hU j).comp
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)))
  have hM : (Measure.prod Γ (Measure.pi P)).map M = Measure.prod Γ (Measure.pi (fun j=>normal (c j))) :=
    retain_children Γ P c U hU hLaw
  have hNm : Measurable N := measurable_snd.prodMk (hb.measurable.comp measurable_fst)
  have hN : (Measure.prod Γ (Measure.pi (fun j=>normal (c j)))).map N =
      (Measure.pi (fun j=>normal (c j))).prod γ := by
    rw [show N=Prod.swap ∘ (Prod.map b (id : (I→E)→(I→E))) from rfl,
      ←Measure.map_map measurable_swap (hb.measurable.prodMap measurable_id),
      ←Measure.map_prod_map _ _ hb.measurable measurable_id,hb.map_eq,Measure.map_id,Measure.prod_swap]
  have hEval : Measurable eval := by
    unfold eval V
    fun_prop
  have hEq (p : Z×((j:I)→T j)) :
      run C h Ψ x p.1 (fun j=>child j (p.1,p.2 j))-C.frame.force r x =
        (eval ∘ N ∘ M) p := centered C h Ψ x p.1 (fun j=>child j (p.1,p.2 j))
  rw [funext hEq,←Measure.map_map hEval (hNm.comp hM₀),
    ←Measure.map_map hNm hM₀,hM,hN]
  let τ : Option I→ℝ := fun j=>match j with | some _=>Real.sqrt σ/δ | none=>1
  let a : Option I→ℝ := fun j=>match j with | some j=>w j | none=> -δ⁻¹
  let pack := (MeasurableEquiv.piOptionEquivProd (fun _ : Option I=>E)).symm
  have hPi :
      ((Measure.pi (fun j=>normal (c j))).prod γ).map pack =
        Measure.pi (fun j=>normal (τ j)) := by
    have H := Measure.pi_map_piOptionEquivProd (fun j=>normal (d:=d) (τ j))
    simpa only [pack,τ,c,normal_one] using H
  have hEvalEq : eval=(fun y : Option I→E=>∑ j,a j • y j) ∘ pack := by
    funext z
    have h₀ : pack z none=z.2 := rfl
    have h₁ (j : I) : pack z (some j)=z.1 j := rfl
    simp only [eval,V,Function.comp_apply,Fintype.sum_option,a,h₀,h₁,neg_smul,sub_eq_add_neg,add_comm]
    rfl
  rw [hEvalEq,←Measure.map_map (by fun_prop) pack.measurable,hPi,sum_law a τ]
  congr 1
  have he : (∑ j : Option I,(a j*τ j)^2)=ForceTree.noiseVariance w (k+1)/δ^2 :=
    end_coefficients w k hδ (variance_nonneg w k)
  rw [he,Real.sqrt_div (variance_nonneg w (k+1)),Real.sqrt_sq hδ.le]
end
end ColdStartV13.VisitGaussianOffTreeOutputLaw
#print axioms ColdStartV13.VisitGaussianOffTreeOutputLaw.actual
