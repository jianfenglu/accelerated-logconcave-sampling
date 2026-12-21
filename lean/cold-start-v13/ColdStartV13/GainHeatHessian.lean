import ColdStartV13.GainHeatCommutation
import ColdStartV13.FisherHeatPointwise
import ColdStartV13.HeatMomentJoint

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace Finset
open scoped Topology Laplacian ENNReal
open ColdStartV13.HeatMomentJoint ColdStartV13.HeatEquation
open ColdStartV13.FisherHeatPointwise ColdStartV13.FisherSpatialCalculus
open ColdStartV13.RelativeDeBruijn ColdStartV13.HeatCommutation
open ColdStartV13.GaussianConvolution ColdStartV13.GainHeatCommutation
open ColdStartV13.FisherHeatReaction

namespace ColdStartV13.GainHeatHessian

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} [Fintype ι]

/-- Tested Hessian entry, with the two center covector directions retained. -/
def hessEntry (V : E→ℝ) (u v : E) : E→ℝ := directional (directional V u) v

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem directional_neg_eq (V : E→ℝ) (v : E) :
    directional (-V) v = -directional V v := by
  funext y
  simp only [directional,fderiv_neg,neg_apply,Pi.neg_apply]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem laplacian_neg_of_smooth (basis : OrthonormalBasis ι ℝ E)
    (V : E→ℝ) (hV : ContDiff ℝ 2 V) :
    Δ (-V) = -(Δ V) := by
  have hV' : ContDiff ℝ 2 (-V) := hV.neg
  rw [laplacian_as_sum basis hV',laplacian_as_sum basis hV]
  simp only [directional_neg_eq,Pi.neg_apply,sum_neg_distrib]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem squaredScore_neg (basis : OrthonormalBasis ι ℝ E) (V : E→ℝ) :
    squaredScore basis (-V) = squaredScore basis V := by
  funext y
  simp [squaredScore,dot,gradComponents,directional_neg_eq]

set_option maxHeartbeats 800000 in
theorem smoothedPotential_radius_heat (basis : OrthonormalBasis ι ℝ E)
    (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r) (y : E) :
    let V := smoothedPotential μ r
    HasDerivAt (fun s => smoothedPotential μ s y)
      (r*((Δ V) y-squaredScore basis V y)) r := by
  intro V
  have hrr : 0 < r^2 := sq_pos_of_pos hr
  have hd := gaussian_density_heat_PDE μ hrr y
  have hp := (gaussian_density_contDiff_pos μ hrr).2 y
  have hSq : HasDerivAt (fun s : ℝ => s^2) (2*r) r := by
    simpa using hasDerivAt_pow 2 r
  have h := (hd.log hp.ne').neg.comp (h:=fun s : ℝ => s^2) r hSq
  have hVeq (s : ℝ) : smoothedPotential μ s y = -logDensity μ (s^2) y := by
    unfold smoothedPotential logDensity density prefactor normalizer weight
    simp only [norm_sub_rev y]
  have he : (fun s => smoothedPotential μ s y) = fun s => -Real.log (density μ (s^2) y) :=
    funext hVeq
  rw [he]
  refine h.congr_deriv ?_
  have hV : ContDiff ℝ 2 V := smoothedPotential_contDiff μ hr
  have hEq : logDensity μ (r^2) = -V := by
    funext z
    unfold V smoothedPotential logDensity density prefactor normalizer weight
    simp only [Pi.neg_apply,neg_neg,norm_sub_rev z]
  have hRate := congrFun (logHeatRate_eq_spatial basis μ hrr) y
  rw [hEq,laplacian_neg_of_smooth basis V hV,squaredScore_neg basis V,Pi.neg_apply] at hRate
  change (-((Δ (density μ (r^2))) y/2/density μ (r^2) y))*(2*r) = _
  change (Δ (density μ (r^2))) y/(2*density μ (r^2) y) = _ at hRate
  have hAlgebra :
      -((Δ (density μ (r^2))) y/2/density μ (r^2) y)*(2*r) =
        -2*r*((Δ (density μ (r^2))) y/(2*density μ (r^2) y)) := by ring
  rw [hAlgebra,hRate]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
set_option maxHeartbeats 1000000 in
private theorem hessEntry_squaredScore (basis : OrthonormalBasis ι ℝ E)
    (V : E→ℝ) (hV : ContDiff ℝ 3 V) (x u v : E) :
    hessEntry (squaredScore basis V) u v x =
      2*∑ i, (directional V (basis i) x * directional (hessEntry V u v) (basis i) x +
        hessEntry V u (basis i) x * hessEntry V v (basis i) x) := by
  let G := fun i : ι => directional V (basis i)
  have hG (i : ι) : ContDiff ℝ 2 (G i) :=
    directional_contDiff (n:=2) (by convert hV using 1; norm_num) _
  have hGD (i : ι) : Differentiable ℝ (G i) := (hG i).differentiable (by norm_num)
  have hGDu (i : ι) : Differentiable ℝ (directional (G i) u) :=
    (directional_contDiff (n:=1) (by convert hG i using 1; norm_num) u).differentiable_one
  have hC : squaredScore basis V = fun y => ∑ i, (G i y)^2 := by
    funext y
    simp [squaredScore,dot,gradComponents,G,pow_two]
  have hStep : directional (squaredScore basis V) u =
      fun y => ∑ i, 2*(G i y*directional (G i) u y) := by
    have hf (i : ι) : Differentiable ℝ (fun x => G i x^2) := (hGD i).pow 2
    rw [hC,directional_sum hf]
    have h (i : ι) := directional_sq (hGD i) u
    simp_rw [h,mul_assoc]
  have hD (i : ι) : Differentiable ℝ (fun y => 2*(G i y*directional (G i) u y)) :=
    ((hGD i).mul (hGDu i)).const_mul (2:ℝ)
  rw [hessEntry,hStep,directional_sum hD,mul_sum]
  apply sum_congr rfl
  intro i _
  have hProd : Differentiable ℝ (fun y => G i y*directional (G i) u y) := (hGD i).mul (hGDu i)
  rw [directional_const_mul hProd (2:ℝ) v,directional_mul (hGD i) (hGDu i) v]
  have hV₂ : ContDiff ℝ 2 V := hV.of_le (by norm_num)
  have hSwap₁ := directional_directional_symm hV₂ (basis i) u
  have hSwap₂ := directional_directional_symm hV₂ (basis i) v
  have hSwap₃ := directional_directional_symm
    (directional_contDiff (n:=2) (by convert hV using 1; norm_num) u) (basis i) v
  change 2*(G i x*directional (directional (G i) u) v x+
     directional (G i) u x*directional (G i) v x) = _
  unfold G hessEntry
  rw [hSwap₁,hSwap₃,hSwap₂]

set_option maxHeartbeats 1400000 in
/-- Exact radius PDE for the true smoothed potential's tested Hessian.
The heat Laplacian and the force/hessian products are spatial quantities;
no commuting mixed derivatives or matrix PDE is taken as an assumption. -/
theorem smoothedHessian_radius_heat (basis : OrthonormalBasis ι ℝ E)
    (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r) (y u v : E) :
    let V := smoothedPotential μ r
    let H := hessEntry V u v
    HasDerivAt (fun b => hessEntry (smoothedPotential μ b) u v y)
      (r*((Δ H) y-2*∑ i, (directional V (basis i) y*directional H (basis i) y+
        hessEntry V u (basis i) y*hessEntry V v (basis i) y))) r := by
  intro V H
  let F := fun p : ℝ×E => smoothedPotential μ p.1 p.2
  have hDom : positiveVariance E = Set.Ioi 0 ×ˢ (univ : Set E) := by
    ext q
    simp [positiveVariance]
  have hF : ContDiffOn ℝ 3 F (Set.Ioi 0 ×ˢ (univ : Set E)) := by
    rw [← hDom]
    exact smoothed_potential_joint_contDiffOn μ 3
  have hV (n : ℕ) : ContDiff ℝ (n:WithTop ℕ∞) V := by
    have hFₙ := smoothed_potential_joint_contDiffOn μ n
    have hC : ContDiff ℝ (n:WithTop ℕ∞) (fun x : E => (r,x)) := contDiff_const.prodMk contDiff_id
    have hmap : MapsTo (fun x : E => (r,x)) univ (positiveVariance E) := fun _ _ => hr
    exact contDiffOn_univ.mp (hFₙ.comp hC.contDiffOn hmap)
  have hD := Hessian_radius_commute hF hr y u v
  have hSpec (z : E) :
      dir F (1,0) (r,z) = r*((Δ V) z-squaredScore basis V z) := by
    have hz : (r,z) ∈ Set.Ioi (0:ℝ) ×ˢ (univ : Set E) := ⟨hr,mem_univ _⟩
    have hO : IsOpen (Set.Ioi (0:ℝ) ×ˢ (univ : Set E)) := isOpen_Ioi.prod isOpen_univ
    have h := ((hF _ hz).contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)
    have hh := h.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r z))
    exact hh.unique (smoothedPotential_radius_heat basis μ hr z)
  refine hD.congr_deriv ?_
  change hessEntry (fun z => dir F (1,0) (r,z)) u v y = _
  rw [funext hSpec]
  have hV₃ : ContDiff ℝ 3 V := hV 3
  have hV₄ : ContDiff ℝ 4 V := hV 4
  have hLap : ContDiff ℝ 2 (Δ V) := by
    rw [laplacian_as_sum basis (hV 2)]
    exact ContDiff.sum fun i _ => directional_contDiff (n:=2)
      (directional_contDiff (n:=3) (by convert hV₄ using 1; norm_num) _) _
  have hSq : ContDiff ℝ 2 (squaredScore basis V) :=
    squaredScore_contDiff (n:=2) basis (by convert hV₃ using 1; norm_num)
  have hSub : ContDiff ℝ 2 (fun z => (Δ V) z-squaredScore basis V z) := hLap.sub hSq
  unfold hessEntry
  rw [directional_const_mul (hSub.differentiable (by norm_num)),
    directional_const_mul (directional_contDiff (n:=1) (by convert hSub using 1; norm_num) u).differentiable_one]
  rw [directional_sub (hLap.differentiable (by norm_num)) (hSq.differentiable (by norm_num)),
    directional_sub
      (directional_contDiff (n:=1) (by convert hLap using 1; norm_num) u).differentiable_one
      (directional_contDiff (n:=1) (by convert hSq using 1; norm_num) u).differentiable_one]
  have hL : directional (directional (Δ V) u) v = Δ H := by
    rw [← laplacian_directional basis hV₃ u,
      ← laplacian_directional basis (directional_contDiff (n:=3) (by convert hV₄ using 1; norm_num) u) v]
    rfl
  rw [hL]
  exact congrArg (fun k : ℝ => r*((Δ H) y-k)) (hessEntry_squaredScore basis V hV₃ y u v)

end
end ColdStartV13.GainHeatHessian
