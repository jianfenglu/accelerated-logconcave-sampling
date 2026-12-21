import ColdStartV13.ImplicitRowVolterraJet
import ColdStartV13.ImplicitRowIntegralTensor
import ColdStartV13.ImplicitRowStarCML
open Set Filter Finset MeasureTheory
open scoped Topology ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowVolterraJet
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowIntegralTensor
namespace ColdStartV13.SignedAngularPathSplitPrice
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "W"=>V ι
local notation "Path"=>C(UnitInterval,W)

/-- Integrating the actual varying signed force jet across a prefix
costs only its absolute time mass, both in every split and in each
chosen tested slot. -/
theorem actual_prefix_jet_price (A:ℝ→ℝ) (hA:IntegrableOn A (Set.Icc 0 1) volume)
    (Q:W→Path) (hQ:ContDiff ℝ ω Q) (x:W) (t:UnitInterval) (n:ℕ)
    {c M:ℝ} (hc:0≤c) (hM:0≤M)
    (hL:(∫u in Set.Icc (0:ℝ) (t:ℝ),|A u|)≤M)
    (hForce:∀u:UnitInterval,allSplits (coeffTensor (jet (fun y=>Q y u) x n)) c ∧
      allTests (coeffTensor (jet (fun y=>Q y u) x n)) (fun _ v=>Real.sqrt (energy v)) c):
    let R:=fun y=>prefixCLM A hA (Q y) t
    allSplits (coeffTensor (jet R x n)) (c*M) ∧
      allTests (coeffTensor (jet R x n)) (fun _ v=>Real.sqrt (energy v)) (c*M):=by
  intro R
  let μ:=volume.restrict (Set.Icc (0:ℝ) (t:ℝ))
  let T:=fun u:ℝ=>coeffTensor (jet (fun y=>Q y (projIcc (0:ℝ) 1 zero_le_one u)) x n)
  have h₀:Integrable A μ:=hA.mono_set (Set.Icc_subset_Icc_right t.2.2)
  have hEq(w:PUnit.{1}⊕Fin n→ι)(u:ℝ):T u w=
      (extend (jet Q x n (fun i=>basisDir (w (.inr i)))) u) (w (.inl PUnit.unit)):=by
    unfold T coeffTensor
    rw [jet_path_eval Q hQ]
    rfl
  have hI(w:PUnit.{1}⊕Fin n→ι):(Integrable (fun u=>A u*T u w) μ):=by
    let q:=jet Q x n (fun i=>basisDir (w (.inr i)))
    let P:W→L[ℝ]ℝ:=EuclideanSpace.proj (w (.inl PUnit.unit))
    have hm: AEStronglyMeasurable (fun u=>P (extend q u)) μ:=
      (P.continuous.comp (extend q).continuous).aestronglyMeasurable
    have hb:∀ᵐ u∂μ,‖P (extend q u)‖≤‖P‖*‖q‖:=
      ae_of_all _ fun u=>(P.le_opNorm (extend q u)).trans
        (mul_le_mul_of_nonneg_left (extend_bound q u) (norm_nonneg _))
    simp_rw [hEq]
    exact h₀.smul_bdd (‖P‖*‖q‖) hm hb
  have he:coeffTensor (jet R x n)=integratedTensor μ A T:=by
    funext w
    rw [integratedTensor_eval A T hI]
    simp_rw [hEq]
    let q:=jet Q x n (fun i=>basisDir (w (.inr i)))
    let P:W→L[ℝ]ℝ:=EuclideanSpace.proj (w (.inl PUnit.unit))
    have hR := actual_volterra_row_jet A hA Q (fun y=>prefixCLM A hA (Q y))
      (fun _=>0) hQ (fun y=>by simp) x n (fun i=>basisDir (w (.inr i))) t
    simp only [ContinuousMap.zero_apply,sub_zero] at hR
    have hVec : Integrable (fun u=>A u • extend q u) μ:=
      h₀.smul_bdd ‖q‖ (extend q).continuous.aestronglyMeasurable (ae_of_all _ (extend_bound q))
    change P (jet R x n (fun i=>basisDir (w (.inr i))))=_
    rw [hR,←P.integral_comp_comm hVec]
    (simp only [map_smul,smul_eq_mul]; rfl)
  have hT(u:ℝ):allSplits (T u) c ∧ allTests (T u) (fun _ v=>Real.sqrt (energy v)) c:=
    hForce (projIcc (0:ℝ) 1 zero_le_one u)
  rw [he]
  refine ⟨integratedTensor_allSplits A T hI hc h₀.abs hL (ae_of_all _ fun u=>(hT u).1),?_⟩
  refine integratedTensor_allTests A T hI (fun _ _ v=>energy v) (fun _ v=>energy v) hM hc
    (fun _ v=>energy_nonneg v) h₀.abs hL (fun _ v=>ae_of_all _ fun _=>energy_nonneg v)
    (fun _ _=>aemeasurable_const) (fun _ v=>h₀.abs.mul_const (energy v)) (fun _ v=>?_)
    (fun i v=>ae_of_all _ fun u=>(hT u).2 i v)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hL (energy_nonneg v)
end
end ColdStartV13.SignedAngularPathSplitPrice
#print axioms ColdStartV13.SignedAngularPathSplitPrice.actual_prefix_jet_price

