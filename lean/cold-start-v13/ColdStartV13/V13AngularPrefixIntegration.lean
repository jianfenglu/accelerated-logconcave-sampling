import ColdStartV13.V13AngularGainSlope
namespace ColdStartV13.V13AngularPrefixJets
open Set Filter Finset MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ImplicitRowVolterra ColdStartV13.V13GainCOrderedPhysical
open ColdStartV13.V13GainPhysicalC ColdStartV13.V13GainBoundedInverse
open ColdStartV13.VisitGrid ColdStartV13.VisitShift
open private ColdStartV13.V13GainCOrderedPhysical.ordered_dg_meas from ColdStartV13.V13GainCOrderedPhysical
open private ColdStartV13.V13GainCOrderedPhysical.ordered_slope_scalar from ColdStartV13.V13GainCOrderedPhysical
open private ColdStartV13.V13GainCOrderedPhysical.includeBlock_norm_le from ColdStartV13.V13GainCOrderedPhysical
open scoped ContDiff Topology

noncomputable section
variable {ι : Type} [Fintype ι]
local notation "Dg" => V ι →L[ℝ] Joint (ι:=ι)
local notation "Bop" => Joint (ι:=ι) →L[ℝ] V ι
local notation "Jop" => Joint (ι:=ι) →L[ℝ] Joint (ι:=ι)

private local instance : NormedAddCommGroup Dg := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ Dg := ContinuousLinearMap.toNormedSpace

private local instance : NormedAddCommGroup Jop := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ Jop := ContinuousLinearMap.toNormedSpace

theorem path_comp_integrable {μ : Measure ℝ} (dg : ℝ→Dg)
    (hm : StronglyMeasurable dg) (hi : Integrable (norm ∘ dg) μ) (B : C(UnitInterval,Bop)) :
    Integrable (fun s=>(dg s).comp (extend B s)) μ := by
  have hm' : StronglyMeasurable (fun s=>(dg s).comp (extend B s)) :=
    (compL ℝ (Joint (ι:=ι)) (V ι) (Joint (ι:=ι))).continuous₂.comp_stronglyMeasurable
      (hm.prodMk (extend B).continuous.stronglyMeasurable)
  exact (hi.mul_const _).mono' hm'.aestronglyMeasurable (Eventually.of_forall fun s=>
    (opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (extend_bound B s) (norm_nonneg _)))

/-- Bounded linear reading of a continuous force-Jacobian path
through a fixed signed prefix. -/
def fixedPrefix {μ : Measure ℝ} (r : ℝ) (dg : ℝ→Dg)
    (hm : StronglyMeasurable dg) (hi : Integrable (norm ∘ dg) μ) (s : ℝ) :
    C(UnitInterval,Bop)→L[ℝ]Jop :=
  let ν := μ.restrict (Iic s)
  let hj : Integrable (norm ∘ dg) ν := hi.restrict
  LinearMap.mkContinuous
    { toFun := fun B=>prefixOperator μ r dg (extend B) s
      map_add' := fun B B'=>by
        have hb (u : ℝ) : (dg u).comp (extend (B+B') u) =
            (dg u).comp (extend B u)+(dg u).comp (extend B' u) := by
          rw [show extend (B+B') u=extend B u+extend B' u from rfl,comp_add]
        unfold prefixOperator
        simp_rw [hb]
        rw [integral_add (path_comp_integrable dg hm hj B)
          (path_comp_integrable dg hm hj B'),smul_add]
      map_smul' := fun c B=>by
        have hb (u : ℝ) : (dg u).comp (extend (c • B) u) = c • (dg u).comp (extend B u) := by
          rw [show extend (c • B) u=c • extend B u from rfl,comp_smulₛₗ,RingHom.id_apply]
        simp only [prefixOperator,hb,integral_smul,RingHom.id_apply,smul_comm r c] }
    (|r| * ∫ u,‖dg u‖ ∂μ) (fun B=>by
      have h := prefixOperator_norm_le (μ:=μ) (r:=|r|) (A:=‖B‖)
        (abs_nonneg _) (norm_nonneg _) dg (extend B) s hi le_rfl (extend_bound B)
        (path_comp_integrable dg hm hj B).aestronglyMeasurable
      change ‖prefixOperator μ r dg (extend B) s‖≤_
      rw [prefixOperator,norm_smul,Real.norm_eq_abs]
      rw [prefixOperator,norm_smul,Real.norm_eq_abs,abs_abs] at h
      exact h.trans_eq (mul_right_comm _ _ _))

theorem angle_comp_eq {μ : Measure ℝ} (r R L t z w s : ℝ)
    (B : C(UnitInterval,Bop))
    (h₀ : Integrable (norm ∘ orderedDg (ι:=ι) t (tilt R L z)) μ)
    (h₁ : Integrable (norm ∘ orderedDg (ι:=ι) 0 (-(R^2/L))) μ) :
    prefixOperator μ r (orderedDg t (tilt R L w)) (extend B) s =
       fixedPrefix r (orderedDg t (tilt R L z)) (ColdStartV13.V13GainCOrderedPhysical.ordered_dg_meas _ _) h₀ s B +
       (w-z) • fixedPrefix r (orderedDg 0 (-(R^2/L))) (ColdStartV13.V13GainCOrderedPhysical.ordered_dg_meas _ _) h₁ s B := by
  have he (u : ℝ) : (orderedDg t (tilt R L w) u).comp (extend B u) =
    (orderedDg t (tilt R L z) u).comp (extend B u) +
      (w-z) • (orderedDg 0 (-(R^2/L)) u).comp (extend B u) := by
    rw [signed_slope_affine (ι:=ι) u R L t z w,add_comp,smul_comp]
  change _ = prefixOperator μ r (orderedDg t (tilt R L z)) (extend B) s +
    (w-z) • prefixOperator μ r (orderedDg 0 (-(R^2/L))) (extend B) s
  let ν := μ.restrict (Iic s)
  have ha := path_comp_integrable (μ:=ν) _ (ColdStartV13.V13GainCOrderedPhysical.ordered_dg_meas _ _) h₀.restrict B
  have hb := path_comp_integrable (μ:=ν) _ (ColdStartV13.V13GainCOrderedPhysical.ordered_dg_meas _ _) h₁.restrict B
  let a₀ : ℝ→Jop := fun u=>(orderedDg t (tilt R L z) u).comp (extend B u)
  let a₁ : ℝ→Jop := fun u=>(orderedDg 0 (-(R^2/L)) u).comp (extend B u)
  have hS : Integrable (fun u=>(w-z) • a₁ u) ν := hb.fun_smul (w-z)
  have hI : (∫ u,a₀ u+(w-z) • a₁ u ∂ν) =
      (∫ u,a₀ u ∂ν)+(∫ u,(w-z) • a₁ u ∂ν) := integral_add ha hS
  unfold prefixOperator
  simp_rw [he]
  change r • (∫ u,a₀ u+(w-z) • a₁ u ∂ν) =
    r • (∫ u,a₀ u ∂ν)+(w-z) • r • (∫ u,a₁ u ∂ν)
  rw [hI,integral_smul,smul_add,smul_comm r (w-z)]


#print axioms fixedPrefix
#print axioms angle_comp_eq
end
end ColdStartV13.V13AngularPrefixJets

